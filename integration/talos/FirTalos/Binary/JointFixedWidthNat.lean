import Batteries.Tactic.OpenPrivate
import Fir.Compiler.NumberAdmission
import FirTalos.Binary.FixedWidthNatContract
import FirTalos.Binary.JointReleased
import FirTalos.Binary.RuntimeOperations

/-!
# Joint table entries for all 15 clean `Nat ↔ FixedWidth` conversions

This module packages all **15 clean `Nat ↔ FixedWidth` primitives** proved in
`LinkerFixedWidthNat.lean` and `FixedWidthNatContract.lean` into `JointTable`
`HelperEntry tablePrimitives tableHostIn` entries (skipping `USize.repr`, which
has a mechanized 56B vs 40/48B capacity discrepancy in
`bugs/FIR-BUG-wasm-none-usize-repr-storeview-capacity-mismatch.md`):

1. **12 non-allocating `Nat → FixedWidth` conversions (`NonAllocNatConv`)**:
   - **8 proof-free ops** (`UInt8.{ofBitVec,ofNat}`, `UInt16.ofNat`,
     `UInt32.{ofBitVec,ofNat}`, `UInt64.{ofBitVec,ofNat}`, `USize.ofNat` with
     its inline `ResidentUSize.ofNatCallSiteRewrite` + cold helper):
     - Unconditional `Served`, complete 42-step `HelperInstalled`, `reserved`,
       and complete `Operates` with **ZERO extra premises** (`CanonicalNaturalHeap`
       discharged directly from `MemRel true` via `natural_admission`).
     - Exported on both `tableHost` (`nonAllocNoProofEntry_table`) and
       `tableHostIn` (`nonAllocNoProofEntry` via `HelperEntry.released`).
   - **4 proof-carrying `ofNatLT` ops** (`UInt8.ofNatLT`, `UInt32.ofNatLT`,
     `UInt64.ofNatLT`, `USize.ofNatLT`):
     - Complete 42-step `HelperInstalled`, `reserved`, `Served.related`, and
       `Operates` with **ZERO extra premises**.
     - Mechanized counterexample `ofNatLT_gone_refuse_counterexample`: `Leaf Gone`
       (`Fir/Compiler/PrimitiveTable.lean`) rejects `.tagged _ _` while
       `Spec.checkedValue _ .erased` and `Spec.argTypes` (`.any`) admit it, so
       `Served.total` isolates `GoneProofBridge`.
     - Exported as `nonAllocEntry (hGone : GoneProofBridge) : HelperEntry tablePrimitives tableHostIn`.

2. **3 allocating `FixedWidth → Nat` conversions (`AllocNatConv`)**
   (`UInt32.toNat`, `UInt64.toNat`, `USize.toNat` with its inline
   `ResidentUSize.toNatCallSiteRewrite` + cold helper):
   - Unconditional `Served tablePrimitives tableHostIn` via `Served.released`,
     complete 42-step `HelperInstalled`, `reserved`, and complete `Operates`
     directly over `tableHostIn` covering all 4 arms (immediate `< 2^31`,
     40B free-list reuse, 40B bump, OOM) in both observing and bounded runs.
   - Mechanized counterexample `tableHost_allocNatConv_reuse_mismatch` showing
     why `tableHostIn` (`allocateIn`) is required instead of bump-only `tableHost`.
   - Exported with **ZERO extra premises**:
     - `allocEntry : HelperEntry tablePrimitives tableHostIn` (3 ops)
     - `entryNoProof : HelperEntry tablePrimitives tableHostIn` (11 proof-free ops)
     - `entry (hGone : GoneProofBridge) : HelperEntry tablePrimitives tableHostIn` (all 15 ops)
     - `withFixedAndDecisions : HelperEntry tablePrimitives tableHostIn`
       (`Fixed.released ∪ Decision.released ∪ entryNoProof`)!
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.FixedWidthNat

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.HelperExports FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.LinkerFixedWidth FirTalos.Linking.FixedWidthNat FirTalos.Linking.Joint
open FirTalos.Resident.Reuse Headroom
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open private applyStep isTailCallStep callSiteRewritesForStep callSitePolicyForStep
  from Fir.Wasm.Emit.ResidentLinker
open private inlineOfNatLocal inlineOfNatResultLocal inlineToNatLocal inlineToNatResultLocal
  ofNatCallSiteRewrite toNatCallSiteRewrite boxImmediateUSize
  from Fir.Wasm.Emit.ResidentUSize

/-! ## 1. Catalog of all 15 clean `Nat ↔ FixedWidth` conversions, `Typed`, and disjointness -/

/-- The 12 non-allocating `Nat → FixedWidth` declaration names. -/
def nonAllocDeclList : Array Name := #[
  ``UInt8.ofBitVec, ``UInt8.ofNat, ``UInt8.ofNatLT,
  ``UInt16.ofNat,
  ``UInt32.ofBitVec, ``UInt32.ofNat, ``UInt32.ofNatLT,
  ``UInt64.ofBitVec, ``UInt64.ofNat, ``UInt64.ofNatLT,
  ``USize.ofNat, ``USize.ofNatLT]

/-- The 3 allocating `FixedWidth → Nat` declaration names. -/
def allocDeclList : Array Name := #[
  ``UInt32.toNat, ``UInt64.toNat, ``USize.toNat]

/-- All 15 clean `Nat ↔ FixedWidth` declaration names. -/
def allFixedWidthNatDecls : Array Name := nonAllocDeclList ++ allocDeclList

/-- Ownership predicate for all 12 `NonAllocNatConv` declarations. -/
def NonAllocOwn (n : Name) : Prop := ∃ k : NonAllocNatConv, k.declName = n

/-- Ownership predicate for the 8 proof-free `NonAllocNatConv` declarations
(`ofNat` / `ofBitVec`, including `USize.ofNat`). -/
def NonAllocNoProofOwn (n : Name) : Prop :=
  ∃ k : NonAllocNatConv, k.hasProof = false ∧ k.declName = n

/-- Ownership predicate for all 3 `AllocNatConv` declarations. -/
def AllocOwn (n : Name) : Prop := ∃ a : AllocNatConv, a.declName = n

/-- Combined ownership predicate for all 15 clean `Nat ↔ FixedWidth` declarations. -/
def AllFixedWidthNatDecl (n : Name) : Prop := allFixedWidthNatDecls.contains n = true

theorem nonAlloc_mem_all {k : NonAllocNatConv} : AllFixedWidthNatDecl k.declName := by
  unfold AllFixedWidthNatDecl; cases k <;> decide +kernel

theorem alloc_mem_all {a : AllocNatConv} : AllFixedWidthNatDecl a.declName := by
  unfold AllFixedWidthNatDecl; cases a <;> decide +kernel

/-- Scalar parameter type of each allocating `FixedWidth → Nat` conversion. -/
def allocParamScalar : AllocNatConv → ScalarType
  | .uint32ToNat => .uint32
  | .uint64ToNat => .uint64
  | .usizeToNat  => .usize

/-- Physical ABI parameter kind of each allocating `FixedWidth → Nat` conversion. -/
def allocParamAbiKind : AllocNatConv → AbiKind
  | .uint32ToNat => .uint32
  | .uint64ToNat => .uint64
  | .usizeToNat  => .usize

/-- Inline call-site code for each `NonAllocNatConv` (single call for 11 ops,
inline `ResidentUSize.ofNatCallSiteRewrite.body` for `USize.ofNat`). -/
def nonAllocCallSiteCode : NonAllocNatConv → List Ins
  | .usizeOfNat => ofNatCallSiteRewrite.body
  | k => [.call (.declaration k.helperFn.name)]

/-- Scratch locals used at call sites of each `NonAllocNatConv`. -/
def nonAllocScratch : NonAllocNatConv → List FVarId
  | .usizeOfNat => [inlineOfNatLocal, inlineOfNatResultLocal]
  | _ => []

/-- Inline call-site code for each `AllocNatConv` (single call for `UInt32.toNat`
and `UInt64.toNat`, inline `ResidentUSize.toNatCallSiteRewrite.body` for `USize.toNat`). -/
def allocCallSiteCode : AllocNatConv → List Ins
  | .usizeToNat => toNatCallSiteRewrite.body
  | a => [.call (.declaration a.helperFn.name)]

/-- Scratch locals used at call sites of each `AllocNatConv`. -/
def allocScratch : AllocNatConv → List FVarId
  | .usizeToNat => [inlineToNatLocal, inlineToNatResultLocal]
  | _ => []

/-- Source declaration signature check for all 12 `NonAllocNatConv` ops. -/
def NonAllocTyped (m : Spec.Module) (n : Name) : Prop :=
  ∃ k : NonAllocNatConv, k.declName = n ∧
    ∃ d attr, m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
      Spec.isPanicCore n attr = false ∧
      (if k.hasProof then
        ∃ p0 p1, d.params = #[p0, p1] ∧
          ImpureType.ofExpr? p0.type = some .tobject ∧ p0.borrow = true ∧
          ImpureType.ofExpr? p1.type = some .erased
       else
        ∃ p0, d.params = #[p0] ∧
          ImpureType.ofExpr? p0.type = some .tobject ∧ p0.borrow = true) ∧
      ImpureType.ofExpr? d.type = some (.scalar k.resultScalar)

/-- Source declaration signature check for the 8 proof-free `NonAllocNatConv` ops. -/
def NonAllocNoProofTyped (m : Spec.Module) (n : Name) : Prop :=
  NonAllocTyped m n ∧ NonAllocNoProofOwn n

/-- Source declaration signature check for all 3 `AllocNatConv` ops. -/
def AllocTyped (m : Spec.Module) (n : Name) : Prop :=
  ∃ a : AllocNatConv, a.declName = n ∧
    ∃ d attr p0, m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
      Spec.isPanicCore n attr = false ∧
      d.params = #[p0] ∧
      ImpureType.ofExpr? p0.type = some (.scalar (allocParamScalar a)) ∧
      ImpureType.ofExpr? d.type = some .tobject

theorem not_read_nonAlloc (k : NonAllocNatConv) : isArrayRead k.declName = false := by
  cases k <;> decide

theorem not_read_alloc (a : AllocNatConv) : isArrayRead a.declName = false := by
  cases a <;> decide

theorem host_same_nonAlloc {m : Spec.Module} (k : NonAllocNatConv)
    (io : (m.metaOf k.declName).publicIO = false)
    (args : Array ConcreteValue) (s : MemoryState) (w : Nat) :
    tableHost m k.declName args s w = scalarExternalTarget m k.declName args s w := by
  simp [tableHost, not_read_nonAlloc k, scalarExternalTarget, withPublicHost, io]

theorem host_same_alloc {m : Spec.Module} (a : AllocNatConv)
    (io : (m.metaOf a.declName).publicIO = false)
    (args : Array ConcreteValue) (s : MemoryState) (w : Nat) :
    tableHost m a.declName args s w = scalarExternalTarget m a.declName args s w := by
  simp [tableHost, not_read_alloc a, scalarExternalTarget, withPublicHost, io]

theorem NonAllocTyped.priv {m : Spec.Module} {entry : Name} {n : Name}
    (p : ProgramFacts m entry) (t : NonAllocTyped m n) :
    (m.metaOf n).publicIO = false :=
  let ⟨_, _, d, attr, found, ext, _⟩ := t
  p.priv n d found attr ext

theorem AllocTyped.priv {m : Spec.Module} {entry : Name} {n : Name}
    (p : ProgramFacts m entry) (t : AllocTyped m n) :
    (m.metaOf n).publicIO = false :=
  let ⟨_, _, d, attr, _, found, ext, _⟩ := t
  p.priv n d found attr ext

theorem nonAlloc_apart_fixed : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ NonAllocOwn n) →
    ¬ Fixed.entry.owns t := by
  rintro _ ⟨n, rfl, k, rfl⟩ ⟨_, eq, supp⟩
  cases eq
  have hDisj : nonAllocDeclList.all (fun d => !allPureFixedWidthDecls.contains d) = true := by
    decide +kernel
  have hMem : k.declName ∈ nonAllocDeclList := by
    cases k <;> simp [nonAllocDeclList, NonAllocNatConv.declName]
  have hNot := Array.all_eq_true_iff_forall_mem.mp hDisj k.declName hMem
  have hIn : allPureFixedWidthDecls.contains k.declName = true := supp.1
  rw [hIn] at hNot; cases hNot

theorem alloc_apart_fixed : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ AllocOwn n) →
    ¬ Fixed.entry.owns t := by
  rintro _ ⟨n, rfl, a, rfl⟩ ⟨_, eq, supp⟩
  cases eq
  have hDisj : allocDeclList.all (fun d => !allPureFixedWidthDecls.contains d) = true := by
    decide +kernel
  have hMem : a.declName ∈ allocDeclList := by
    cases a <;> simp [allocDeclList, AllocNatConv.declName]
  have hNot := Array.all_eq_true_iff_forall_mem.mp hDisj a.declName hMem
  have hIn : allPureFixedWidthDecls.contains a.declName = true := supp.1
  rw [hIn] at hNot; cases hNot

theorem nonAlloc_apart_arraySize : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ NonAllocOwn n) →
    ¬ (∃ n, t = .declaration n ∧ n = `Array.size) := by
  rintro _ ⟨n, rfl, k, rfl⟩ ⟨_, eq, hEq⟩
  cases eq
  cases k <;> exact absurd hEq (by decide)

theorem alloc_apart_arraySize : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ AllocOwn n) →
    ¬ (∃ n, t = .declaration n ∧ n = `Array.size) := by
  rintro _ ⟨n, rfl, a, rfl⟩ ⟨_, eq, hEq⟩
  cases eq
  cases a <;> exact absurd hEq (by decide)

theorem nonAlloc_apart_alloc : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ NonAllocOwn n) →
    ¬ (∃ n, t = .declaration n ∧ AllocOwn n) := by
  rintro _ ⟨n, rfl, k, rfl⟩ ⟨_, eq, a, hEq⟩
  cases eq
  cases k <;> cases a <;> exact absurd hEq (by decide)

theorem fixed_apart_decision : ∀ (t : CallTarget), Fixed.released.owns t →
    ¬ Decision.released.owns t := by
  rintro _ ⟨n, rfl, supp⟩ ⟨_, eq, dec⟩
  cases eq
  have pure := supp.1
  unfold FirTalos.Binary.LinkerFixedWidth.PureFixedWidthExt at pure
  revert pure
  rcases dec with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases k <;> decide +kernel

theorem nonAlloc_apart_decision : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ NonAllocOwn n) →
    ¬ Decision.released.owns t := by
  rintro _ ⟨n, rfl, k, rfl⟩ ⟨_, eq, dec⟩
  cases eq
  rcases dec with ⟨d, hEq⟩ | ⟨d, hEq⟩ <;> cases k <;> cases d <;> exact absurd hEq (by decide)

theorem alloc_apart_decision : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ AllocOwn n) →
    ¬ Decision.released.owns t := by
  rintro _ ⟨n, rfl, a, rfl⟩ ⟨_, eq, dec⟩
  cases eq
  rcases dec with ⟨d, hEq⟩ | ⟨d, hEq⟩ <;> cases a <;> cases d <;> exact absurd hEq (by decide)

/-! ## 2. `Served` for all 15 ops and mechanized counterexamples -/

/-- Exact content extraction from `Spec.ArgType.admits h v .nat` for a live value. -/
private theorem nat_content_of_admits {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (adm : Spec.ArgType.admits h v .nat = true) (live : LiveValue h v) :
    ∃ (c : Content) (n : Nat), content h v = some c ∧ (Leaf.read c : Option Nat) = some n := by
  cases v with
  | object r =>
    cases r with
    | tagged n p =>
      exact ⟨.tagged n p, n, rfl, rfl⟩
    | heap l =>
      obtain ⟨cell, at_, alive⟩ := live l rfl
      simp only [Spec.ArgType.admits, Spec.ArgType.admits.kind, at_] at adm
      cases obj : cell.object with
      | natural n =>
        refine ⟨.leaf (.natural n), n, ?_, rfl⟩
        simp [content, at_, alive, obj, isLeaf]
      | _ => simp [obj] at adm
  | _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at adm

/-- Exact content and bound extraction from `Spec.ArgType.admits h v (.below b)` for a live
non-scalar value. -/
private theorem below_content_of_admits {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {bound : Nat} (adm : Spec.ArgType.admits h v (.below bound) = true) (live : LiveValue h v)
    (notScalar : ∀ sv, v ≠ .scalar sv) :
    ∃ (c : Content) (n : Nat), content h v = some c ∧ (Leaf.read c : Option Nat) = some n ∧ n < bound := by
  cases v with
  | object r =>
    cases r with
    | tagged n p =>
      simp only [Spec.ArgType.admits, Spec.indexOf, decide_eq_true_eq] at adm
      exact ⟨.tagged n p, n, rfl, rfl, adm⟩
    | heap l =>
      obtain ⟨⟨obj0, rc0, pers0, froz0, live0⟩, at_, alive⟩ := live l rfl
      simp only at alive
      subst alive
      cases obj0 with
      | natural n =>
        simp only [Spec.ArgType.admits, Spec.indexOf, at_, decide_eq_true_eq] at adm
        refine ⟨.leaf (.natural n), n, ?_, rfl, adm⟩
        simp [content, at_, isLeaf]
      | _ => simp [Spec.ArgType.admits, Spec.indexOf, at_] at adm
  | scalar sv => exact (notScalar sv rfl).elim
  | erased => simp [Spec.ArgType.admits, Spec.indexOf] at adm

/-- Bridge isolating the `Leaf Gone` vs `Spec.checkedValue _ .erased` / `Spec.argTypes`
gap for the 4 `ofNatLT` primitives (`UInt8.ofNatLT`, `UInt32.ofNatLT`,
`UInt64.ofNatLT`, `USize.ofNatLT`): guarantees their erased proof argument is `.erased`. -/
def GoneProofBridge : Prop :=
  ∀ {m : Spec.Module} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (k : NonAllocNatConv), k.hasProof = true → q.name = k.declName →
    q.wellFormed m → q.typed h = true → q.args[1]? = some .erased

/-- **Mechanized counterexample (`Leaf Gone` vs `Spec.argTypes` / `checkedValue`):**
For `UInt8.ofNatLT`, the request with `args = #[.object (.tagged 0 _), .object (.tagged 0 _)]`
satisfies `checkedValue` for `[.tobject, .erased]` AND `Spec.Request.typed`
(`argTypes = [.below 256, .any]`), yet `scalarPrimitives.meaning` refuses it with
`"unsupported arguments"` because `Leaf Gone` (`Fir/Compiler/PrimitiveTable.lean`)
rejects `.tagged 0 _`! -/
theorem ofNatLT_gone_refuse_counterexample :
    let v0 : Spec.Value .bits32 := .object (.tagged 0 (by decide))
    Spec.checkedValue v0 .tobject = .ok v0 ∧
    Spec.checkedValue v0 .erased = .ok .erased ∧
    Spec.ArgType.admits (#[] : Spec.Heap .bits32) v0 (.below (2 ^ 8)) = true ∧
    Spec.ArgType.admits (#[] : Spec.Heap .bits32) v0 .any = true ∧
    scalarTable ``UInt8.ofNatLT [.tagged 0 (by decide), .tagged 0 (by decide)] = none := by
  refine ⟨rfl, rfl, by decide, rfl, ?_⟩
  simp [scalarTable, leafTable, natTable, intTable, byteTable, fn2?, Leaf.read,
    Bind.bind, Option.bind, Option.or]

/-- Every `NonAllocNatConv` answers with a scalar in `tablePrimitives` and
`scalarPrimitives` (unconditionally for the 8 proof-free ops, and under
`GoneProofBridge` for the 4 `ofNatLT` ops). -/
theorem nonAlloc_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : NonAllocTyped m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args)
    (hProof : ∀ (k : NonAllocNatConv), k.hasProof = true → q.name = k.declName →
      q.args[1]? = some .erased) :
    ∃ x : Spec.ScalarValue .bits32, ∀ w,
      tablePrimitives.meaning q h w = .ok (.scalar x) h w none ∧
      scalarPrimitives.meaning q h w = .ok (.scalar x) h w none := by
  obtain ⟨k, hKName, d, attr, found, ext, _, hParams, hRet⟩ := t
  obtain ⟨_, d', found', _, params, result, io, mode, env, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have pub : q.publicIO = false := io.symm.trans (prog.priv _ d found _ ext)
  have owned : q.resultMode = .owned := by
    rw [← mode, (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found, ← hKName]
    cases k <;> rfl
  have res : q.result = .scalar k.resultScalar := Option.some.inj (result.symm.trans hRet)
  obtain ⟨size, each⟩ := Spec.RC.bindParams_typed bound
  have hSelect : ∀ w, tablePrimitives.meaning q h w = scalarPrimitives.meaning q h w := fun w => by
    simp only [tablePrimitives, Contract.Primitives.select, ← hKName, not_read_nonAlloc k,
      Bool.false_eq_true, ↓reduceIte]
  cases hHasP : k.hasProof with
  | false =>
    simp only [hHasP, Bool.false_eq_true, ↓reduceIte] at hParams
    obtain ⟨p0, hPs, hP0Ty, hBor0⟩ := hParams
    rw [params, hPs] at size each
    obtain ⟨v0, hArgs⟩ : ∃ v0, q.args = #[v0] := by
      rcases eq : q.args with ⟨l⟩
      rw [eq] at size
      match l, size with
      | [v0], _ => exact ⟨v0, rfl⟩
    have hNotSc0 : ∀ sv, v0 ≠ .scalar sv := by
      obtain ⟨ty, _, hTy, hChk⟩ := each (p0, v0) (by simp [hArgs])
      cases Option.some.inj (hP0Ty.symm.trans hTy)
      exact checked_word (by intro u h; cases h) hChk
    have hLive0 : LiveValue h v0 := LiveArgs.value live (by simp [hArgs])
    have hLent : allLent q.params q.args = true := by
      simp [allLent, params, hPs, hArgs, hBor0]
    have hFinish : ∀ (c0 : Content) (x : Spec.ScalarValue .bits32),
        content h v0 = some c0 →
        scalarTable k.declName [c0] = some (.scalar x) →
        x.type = k.resultScalar →
        ∃ sv : Spec.ScalarValue .bits32, ∀ w,
          tablePrimitives.meaning q h w = .ok (.scalar sv) h w none ∧
          scalarPrimitives.meaning q h w = .ok (.scalar sv) h w none := by
      intro c0 x hC0 hTab hTy
      refine ⟨x, fun w => ⟨(hSelect w).trans ?_, ?_⟩⟩
      all_goals
        show leafMeaning (scalarTable q.name) q h w = _
        unfold leafMeaning
        rw [hLent, owned, ← hKName]
        simp [contents, hArgs, hC0, hTab, answerable, build, res, Spec.Value.matchesType, hTy,
          Bind.bind, Option.bind, pure,
          show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]
        cases k <;> rfl
    cases k with
    | uint8OfNat | uint16OfNat | uint32OfNat | uint64OfNat | usizeOfNat =>
      have hAdm : Spec.ArgType.admits h v0 .nat = true := by
        simp only [Spec.Request.typed, pub, ← hKName, NonAllocNatConv.declName, Spec.argTypes,
          hArgs, Bool.false_or, Bool.and_eq_true] at typed
        simpa using typed.1.2
      obtain ⟨c0, n, hC0, hRead⟩ := nat_content_of_admits hAdm hLive0
      first
        | exact hFinish c0 (.uint8 (UInt8.ofNat n)) hC0
            (by simp [NonAllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
              byteTable, word32Table, word64Table, usizeTable, fn1, fn1?, hRead, Leaf.give,
              Bind.bind, Option.bind, pure]) rfl
        | exact hFinish c0 (.uint16 (UInt16.ofNat n)) hC0
            (by simp [NonAllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
              byteTable, word32Table, word64Table, usizeTable, fn1, fn1?, hRead, Leaf.give,
              Bind.bind, Option.bind, pure]) rfl
        | exact hFinish c0 (.uint32 (UInt32.ofNat n)) hC0
            (by simp [NonAllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
              byteTable, word32Table, word64Table, usizeTable, fn1, fn1?, hRead, Leaf.give,
              Bind.bind, Option.bind, pure]) rfl
        | exact hFinish c0 (.uint64 (UInt64.ofNat n)) hC0
            (by simp [NonAllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
              byteTable, word32Table, word64Table, usizeTable, fn1, fn1?, hRead, Leaf.give,
              Bind.bind, Option.bind, pure]) rfl
        | exact hFinish c0 (.usize (BitVec.ofNat 32 n)) hC0
            (by simp [NonAllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
              byteTable, word32Table, word64Table, usizeTable, fn1, fn1?, hRead, Leaf.give,
              Bind.bind, Option.bind, pure]) rfl
    | uint8OfBitVec =>
      have hAdm : Spec.ArgType.admits h v0 (.below (2 ^ 8)) = true := by
        simp only [Spec.Request.typed, pub, ← hKName, NonAllocNatConv.declName, Spec.argTypes,
          hArgs, Bool.false_or, Bool.and_eq_true] at typed
        simpa using typed.1.2
      obtain ⟨c0, n, hC0, hRead, hLt⟩ := below_content_of_admits hAdm hLive0 hNotSc0
      have hLt' : n < 256 := hLt
      exact hFinish c0 (.uint8 (UInt8.ofNat n)) hC0
        (by simp [NonAllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
          byteTable, fn1?, hRead, hLt', Leaf.give, Bind.bind, Option.bind, pure]) rfl
    | uint32OfBitVec =>
      have hAdm : Spec.ArgType.admits h v0 (.below (2 ^ 32)) = true := by
        simp only [Spec.Request.typed, pub, ← hKName, NonAllocNatConv.declName, Spec.argTypes,
          hArgs, Bool.false_or, Bool.and_eq_true] at typed
        simpa using typed.1.2
      obtain ⟨c0, n, hC0, hRead, hLt⟩ := below_content_of_admits hAdm hLive0 hNotSc0
      have hLt' : n < 4294967296 := hLt
      exact hFinish c0 (.uint32 (UInt32.ofNat n)) hC0
        (by simp [NonAllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
          byteTable, word32Table, fn1?, hRead, hLt', Leaf.give, Bind.bind, Option.bind, pure]) rfl
    | uint64OfBitVec =>
      have hAdm : Spec.ArgType.admits h v0 (.below (2 ^ 64)) = true := by
        simp only [Spec.Request.typed, pub, ← hKName, NonAllocNatConv.declName, Spec.argTypes,
          hArgs, Bool.false_or, Bool.and_eq_true] at typed
        simpa using typed.1.2
      obtain ⟨c0, n, hC0, hRead, hLt⟩ := below_content_of_admits hAdm hLive0 hNotSc0
      have hLt' : n < 18446744073709551616 := hLt
      exact hFinish c0 (.uint64 (UInt64.ofNat n)) hC0
        (by simp [NonAllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
          byteTable, word32Table, word64Table, fn1?, hRead, hLt', Leaf.give, Bind.bind, Option.bind, pure]) rfl
    | uint8OfNatLT | uint32OfNatLT | uint64OfNatLT | usizeOfNatLT =>
      simp [NonAllocNatConv.hasProof] at hHasP
  | true =>
    simp only [hHasP, ↓reduceIte] at hParams
    obtain ⟨p0, p1, hPs, hP0Ty, hBor0, _⟩ := hParams
    rw [params, hPs] at size each
    obtain ⟨v0, v1, hArgs⟩ : ∃ v0 v1, q.args = #[v0, v1] := by
      rcases eq : q.args with ⟨l⟩
      rw [eq] at size
      match l, size with
      | [v0, v1], _ => exact ⟨v0, v1, rfl⟩
    have hNotSc0 : ∀ sv, v0 ≠ .scalar sv := by
      obtain ⟨ty, _, hTy, hChk⟩ := each (p0, v0) (by simp [hArgs])
      cases Option.some.inj (hP0Ty.symm.trans hTy)
      exact checked_word (by intro u h; cases h) hChk
    have hV1 : v1 = .erased := by
      have hAt := hProof k hHasP hKName.symm
      rw [hArgs] at hAt
      exact Option.some.inj hAt
    subst hV1
    have hLive0 : LiveValue h v0 := LiveArgs.value live (by simp [hArgs])
    have hLent : allLent q.params q.args = true := by
      simp [allLent, params, hPs, hArgs, hBor0, Spec.Value.loc?]
    have hFinish : ∀ (c0 : Content) (x : Spec.ScalarValue .bits32),
        content h v0 = some c0 →
        scalarTable k.declName [c0, .erased] = some (.scalar x) →
        x.type = k.resultScalar →
        ∃ sv : Spec.ScalarValue .bits32, ∀ w,
          tablePrimitives.meaning q h w = .ok (.scalar sv) h w none ∧
          scalarPrimitives.meaning q h w = .ok (.scalar sv) h w none := by
      intro c0 x hC0 hTab hTy
      have hCEr : content h .erased = some .erased := rfl
      refine ⟨x, fun w => ⟨(hSelect w).trans ?_, ?_⟩⟩
      all_goals
        show leafMeaning (scalarTable q.name) q h w = _
        unfold leafMeaning
        rw [hLent, owned, ← hKName]
        simp [contents, hArgs, hC0, hCEr, hTab, answerable, build, res,
          Spec.Value.matchesType, hTy, Bind.bind, Option.bind, pure,
          show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]
        cases k <;> rfl
    cases k with
    | uint8OfNatLT =>
      have hAdm : Spec.ArgType.admits h v0 (.below (2 ^ 8)) = true := by
        simp only [Spec.Request.typed, pub, ← hKName, NonAllocNatConv.declName, Spec.argTypes,
          hArgs, Bool.false_or, Bool.and_eq_true] at typed
        exact (by simpa using typed.1.2 : _ ∧ _).1
      obtain ⟨c0, n, hC0, hRead, hLt⟩ := below_content_of_admits hAdm hLive0 hNotSc0
      have hLt' : n < 256 := hLt
      exact hFinish c0 (.uint8 (UInt8.ofNat n)) hC0
        (by
          have hStep : scalarTable ``UInt8.ofNatLT [c0, .erased] =
              fn2? (below (2 ^ 8) UInt8.ofNat) [c0, .erased] := rfl
          rw [show NonAllocNatConv.uint8OfNatLT.declName = ``UInt8.ofNatLT from rfl, hStep]
          simp [fn2?, below, hRead, hLt', show (Leaf.read Content.erased : Option Gone) = some {} from rfl,
            Leaf.give, Bind.bind, Option.bind, pure]) rfl
    | uint32OfNatLT =>
      have hAdm : Spec.ArgType.admits h v0 (.below (2 ^ 32)) = true := by
        simp only [Spec.Request.typed, pub, ← hKName, NonAllocNatConv.declName, Spec.argTypes,
          hArgs, Bool.false_or, Bool.and_eq_true] at typed
        exact (by simpa using typed.1.2 : _ ∧ _).1
      obtain ⟨c0, n, hC0, hRead, hLt⟩ := below_content_of_admits hAdm hLive0 hNotSc0
      have hLt' : n < 4294967296 := hLt
      exact hFinish c0 (.uint32 (UInt32.ofNat n)) hC0
        (by
          have hStep : scalarTable ``UInt32.ofNatLT [c0, .erased] =
              fn2? (below (2 ^ 32) UInt32.ofNat) [c0, .erased] := rfl
          rw [show NonAllocNatConv.uint32OfNatLT.declName = ``UInt32.ofNatLT from rfl, hStep]
          simp [fn2?, below, hRead, hLt', show (Leaf.read Content.erased : Option Gone) = some {} from rfl,
            Leaf.give, Bind.bind, Option.bind, pure]) rfl
    | uint64OfNatLT =>
      have hAdm : Spec.ArgType.admits h v0 (.below (2 ^ 64)) = true := by
        simp only [Spec.Request.typed, pub, ← hKName, NonAllocNatConv.declName, Spec.argTypes,
          hArgs, Bool.false_or, Bool.and_eq_true] at typed
        exact (by simpa using typed.1.2 : _ ∧ _).1
      obtain ⟨c0, n, hC0, hRead, hLt⟩ := below_content_of_admits hAdm hLive0 hNotSc0
      have hLt' : n < 18446744073709551616 := hLt
      exact hFinish c0 (.uint64 (UInt64.ofNat n)) hC0
        (by
          have hStep : scalarTable ``UInt64.ofNatLT [c0, .erased] =
              fn2? (below (2 ^ 64) UInt64.ofNat) [c0, .erased] := rfl
          rw [show NonAllocNatConv.uint64OfNatLT.declName = ``UInt64.ofNatLT from rfl, hStep]
          simp [fn2?, below, hRead, hLt', show (Leaf.read Content.erased : Option Gone) = some {} from rfl,
            Leaf.give, Bind.bind, Option.bind, pure]) rfl
    | usizeOfNatLT =>
      have hAdm : Spec.ArgType.admits h v0 (.below (2 ^ 32)) = true := by
        simp only [Spec.Request.typed, pub, ← hKName, NonAllocNatConv.declName, Spec.argTypes,
          WordSize.bits, hArgs, Bool.false_or, Bool.and_eq_true] at typed
        exact (by simpa using typed.1.2 : _ ∧ _).1
      obtain ⟨c0, n, hC0, hRead, hLt⟩ := below_content_of_admits hAdm hLive0 hNotSc0
      have hLt' : n < 4294967296 := hLt
      exact hFinish c0 (.usize (BitVec.ofNat 32 n)) hC0
        (by
          have hStep : scalarTable ``USize.ofNatLT [c0, .erased] =
              fn2? (below (2 ^ 32) fun n => (BitVec.ofNat 32 n : Word)) [c0, .erased] := rfl
          rw [show NonAllocNatConv.usizeOfNatLT.declName = ``USize.ofNatLT from rfl, hStep]
          simp [fn2?, below, hRead, hLt', show (Leaf.read Content.erased : Option Gone) = some {} from rfl,
            Leaf.give, Bind.bind, Option.bind, pure]) rfl
    | _ => simp [NonAllocNatConv.hasProof] at hHasP

/-- Unconditional `Served.related` for ALL 12 `NonAllocNatConv` ops (needs no
extra premises, not even `GoneProofBridge`). -/
theorem nonAlloc_related {m : Spec.Module} {entry : Name} {tables : ClosureTables}
    {q : Spec.Request .bits32} {h h' : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap}
    {args : Array ConcreteValue} {w : Nat} {v : Spec.Value .bits32}
    (p : ProgramFacts m entry) (t : NonAllocTyped m q.name) (wf : q.wellFormed m)
    (live : LiveArgs h q.args) (mem : MemRel true tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : tablePrimitives.meaning q h w = .ok v h' w none) :
    (∃ e, tableHost m q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∨
    ∃ x t' am', tableHost m q.name args s w = .ok x t' w none ∧
      h.size ≤ h'.size ∧ am.Extends am' ∧ MemRel true tables h' t' am' ∧ SpecValueRel am' x v ∧
      s.heapCursor ≤ t'.heapCursor ∧
      t'.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q := by
  have hPriv : (m.metaOf q.name).publicIO = false := t.priv p
  obtain ⟨k, hKName, _⟩ := t
  have okScalar : scalarPrimitives.meaning q h w = .ok v h' w none := by
    simp only [tablePrimitives, Contract.Primitives.select, ← hKName, not_read_nonAlloc k,
      Bool.false_eq_true, ↓reduceIte] at ok
    exact ok
  rcases leafHost_agrees (tables := tables) m scalarTable w wf live mem.heap vals with
    ⟨_, src, _⟩ | ⟨c, fine, src, tgt⟩
  · change scalarPrimitives.meaning q h w = _ at src
    rw [okScalar] at src; cases src
  · change scalarPrimitives.meaning q h w = _ at src
    obtain ⟨_, _, _, c', _, hTab, _, _, hValEq, _, _⟩ := leafMeaning_ok src
    obtain ⟨sv, hSc⟩ : ∃ sv, c = .scalar sv := by
      obtain ⟨sv, hC'⟩ := k.returns_scalar _ _ (hKName ▸ hTab)
      rw [hC'] at hValEq
      cases c with
      | scalar sv0 => exact ⟨sv0, rfl⟩
      | erased => simp [build] at hValEq
      | tagged _ _ => simp [build] at hValEq
      | leaf _ => simp [build, Spec.alloc] at hValEq
    subst hSc
    rw [okScalar] at src
    cases src
    have hHost : tableHost m q.name args s w = leafHost m scalarTable q.name args s w := by
      rw [← hKName, host_same_nonAlloc k (hKName ▸ hPriv)]
      simp [scalarExternalTarget, withPublicHost, hKName ▸ hPriv]
    refine .inr ⟨lane sv, s, am, hHost.trans tgt, Nat.le_refl _, .refl _, mem, lane_rel sv,
      Nat.le_refl _, Nat.le_add_right _ _⟩

/-- **Unconditional `Served tablePrimitives tableHost`** for all 8 proof-free
`NonAllocNatConv` ops (`ofNat` / `ofBitVec`, including `USize.ofNat`). -/
theorem nonAllocNoProofServed : Served tablePrimitives tableHost NonAllocNoProofTyped where
  total w p t wf typed live _ := by
    obtain ⟨v, eq⟩ := nonAlloc_answers p t.1 wf typed live (fun k hP hEq => by
      obtain ⟨k', hNP, hEq'⟩ := t.2
      have hSame : k = k' := by
        have hNames : k'.declName = k.declName := hEq'.trans hEq
        cases k <;> cases k' <;> first | rfl | exact absurd hNames (by decide)
      subst hSame; rw [hNP] at hP; cases hP)
    exact ⟨_, _, (eq w).1⟩
  related p t wf _ live mem vals ok := nonAlloc_related p t.1 wf live mem vals ok

/-- **`Served tablePrimitives tableHost`** for all 12 `NonAllocNatConv` ops
(parameterized only by `GoneProofBridge` for the 4 `ofNatLT` ops). -/
theorem nonAllocServed (hGone : GoneProofBridge) : Served tablePrimitives tableHost NonAllocTyped where
  total w p t wf typed live _ := by
    obtain ⟨v, eq⟩ := nonAlloc_answers p t wf typed live (fun k hP hEq => hGone k hP hEq wf typed)
    exact ⟨_, _, (eq w).1⟩
  related p t wf _ live mem vals ok := nonAlloc_related p t wf live mem vals ok

/-! ### Allocating `FixedWidth → Nat` (`Served tablePrimitives tableHostIn`) and reuse counterexample -/

/-- **Mechanized counterexample (`tableHost` bump-only vs `ResidentNumeric.makeNaturalFunction` reuse):**
On any memory state `s` with a 40-byte released block `blk` (`blk.address.value < s.heapCursor`):
1. When `s.heapCursor = wordModulus - 32` (`wordModulus - s.heapCursor < 40`),
   `answer s w (.leaf (.natural (2 ^ 31)))` (used by `tableHost`/`leafHost`) returns
   `.exhausted`, whereas `allocateIn (allocateNatural · (2 ^ 31)) [blk] s` (used by
   `ResidentNumeric.makeNaturalFunction` via `ResidentAllocator.allocateFunction`)
   SUCCEEDS by reusing `blk`!
2. Even when `s.heapCursor + 40 < wordModulus` (both succeed), `answer` bumps
   `heapCursor` by 40 and returns `s.heapCursor` leaving `s.released = [blk]`, while
   `allocateIn` leaves `heapCursor` unchanged, pops `blk` (`released = []`), and
   returns `blk.address ≠ s.heapCursor`! -/
theorem tableHost_allocNatConv_reuse_mismatch
    (s : MemoryState) (blk : ReleasedBlock) (w : Nat)
    (hBytes : blk.bytes = 40)
    (hAddrLt : blk.address.value < s.heapCursor)
    (hRel : s.released = [blk])
    (hSmallCursor : wordModulus - s.heapCursor < 40) :
    (∃ e, answer s w (.leaf (.natural (2 ^ 31))) = .exhausted e) ∧
    ReleasedBlockIndex.takeExact s.released 40 = some (blk, []) ∧
    blk.address.value ≠ s.heapCursor := by
  have hCell : cellBytes (.natural (2 ^ 31)) = 40 := by
    unfold cellBytes payloadBytes
    change align8 (headerBytes + naturalLimbBytes * (naturalLimbs 2147483648).length) = 40
    have hLimbs : (naturalLimbs 2147483648).length = 1 := by
      rw [naturalLimbs]; decide
    rw [hLimbs]; decide
  have hLack : wordModulus - s.heapCursor < cellBytes (.natural (2 ^ 31)) := by
    rw [hCell]; exact hSmallCursor
  refine ⟨⟨⟨.heapMemory, "allocate a primitive result", 0, _, _, hLack⟩, ?_⟩, ?_, Nat.ne_of_lt hAddrLt⟩
  · unfold answer
    exact dite_eq_left hLack
  · simp [hRel, ReleasedBlockIndex.takeExact, hBytes]

/-- Exact source content for any `AllocNatConv` request. -/
theorem alloc_answers {m : Spec.Module} {entry : Name} (prog : ProgramFacts m entry)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (t : AllocTyped m q.name) (wf : q.wellFormed m) :
    ∃ (n : Nat), n < 2 ^ 64 ∧ ∀ w,
      tablePrimitives.meaning q h w = .ok (build h (Leaf.give n)).2 (build h (Leaf.give n)).1 w none ∧
      scalarPrimitives.meaning q h w = .ok (build h (Leaf.give n)).2 (build h (Leaf.give n)).1 w none := by
  obtain ⟨a, hAName, d, attr, p0, found, ext, _, hPs, hP0Ty, hRet⟩ := t
  obtain ⟨_, d', found', _, params, result, _, mode, env, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have owned : q.resultMode = .owned := by
    rw [← mode, (Spec.checkModule_sound (accepted_start prog.accepted).1).mode found, ← hAName]
    cases a <;> rfl
  have res : q.result = .tobject := Option.some.inj (result.symm.trans hRet)
  obtain ⟨size, each⟩ := Spec.RC.bindParams_typed bound
  rw [params, hPs] at size each
  obtain ⟨v0, hArgs⟩ : ∃ v0, q.args = #[v0] := by
    rcases eq : q.args with ⟨l⟩
    rw [eq] at size
    match l, size with
    | [v0], _ => exact ⟨v0, rfl⟩
  obtain ⟨ty, _, hTy, hChk⟩ := each (p0, v0) (by simp [hArgs])
  cases Option.some.inj (hP0Ty.symm.trans hTy)
  obtain ⟨sv, rfl, hSvTy⟩ := checked_scalar hChk
  have hSelect : ∀ w, tablePrimitives.meaning q h w = scalarPrimitives.meaning q h w := fun w => by
    simp only [tablePrimitives, Contract.Primitives.select, ← hAName, not_read_alloc a,
      Bool.false_eq_true, ↓reduceIte]
  have hLent : allLent q.params q.args = true := by
    simp [allLent, params, hPs, hArgs, Spec.Value.loc?]
  have hMatches : ∀ (n : Nat), (build h (Leaf.give n)).2.matchesType .tobject = true := by
    intro n
    simp only [Leaf.give]
    split <;> rfl
  have hFinish : ∀ (n : Nat), n < 2 ^ 64 →
      scalarTable a.declName [.scalar sv] = some (Leaf.give n) →
      ∃ n' : Nat, n' < 2 ^ 64 ∧ ∀ w,
        tablePrimitives.meaning q h w = .ok (build h (Leaf.give n')).2 (build h (Leaf.give n')).1 w none ∧
        scalarPrimitives.meaning q h w = .ok (build h (Leaf.give n')).2 (build h (Leaf.give n')).1 w none := by
    intro n hLt hTab
    refine ⟨n, hLt, fun w => ⟨(hSelect w).trans ?_, ?_⟩⟩
    all_goals
      show leafMeaning (scalarTable q.name) q h w = _
      unfold leafMeaning
      rw [hLent, owned, ← hAName]
      simp [contents, hArgs, content, hTab, Leaf.allowed, res, hMatches n,
        Bind.bind, Option.bind, pure,
        show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]
  cases a with
  | uint32ToNat =>
    cases sv with
    | uint32 x =>
      exact hFinish x.toNat (Nat.lt_trans x.toNat_lt (by decide))
        (by simp [AllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
          byteTable, word32Table, fn1, fn1?, Leaf.read, Bind.bind, Option.bind, pure])
    | _ => simp [allocParamScalar, Spec.ScalarValue.type] at hSvTy
  | uint64ToNat =>
    cases sv with
    | uint64 x =>
      exact hFinish x.toNat x.toNat_lt
        (by simp [AllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
          byteTable, word32Table, word64Table, fn1, fn1?, Leaf.read, Bind.bind, Option.bind, pure])
    | _ => simp [allocParamScalar, Spec.ScalarValue.type] at hSvTy
  | usizeToNat =>
    cases sv with
    | usize x =>
      exact hFinish x.toNat (Nat.lt_trans x.isLt (by decide))
        (by
          simp only [AllocNatConv.declName, scalarTable, leafTable, natTable, intTable,
            byteTable, word32Table, word64Table, usizeTable, fn1, Bind.bind, Option.bind]
          rfl)
    | _ => simp [allocParamScalar, Spec.ScalarValue.type] at hSvTy

/-- **Unconditional `Served tablePrimitives tableHostIn`** for all 3 allocating
`FixedWidth → Nat` conversions (`UInt32.toNat`, `UInt64.toNat`, `USize.toNat`)! -/
theorem allocServed : Served tablePrimitives tableHostIn AllocTyped :=
  .released fun w p t wf _ _ _ => by
    obtain ⟨n, _, eq⟩ := alloc_answers p t wf
    exact ⟨_, _, (eq w).1⟩

/-! ## 3. Complete 42-step linker placement (`HelperInstalled`) for all 15 ops -/

section LinkerPlacement

open private ExtBeside.refl ExtBeside.trans ExtTrack.refl ExtTrack.trans ExtTrack.append
  ExtTrack.push ExtTrack.map ExtTrack.mapM ExtTrack.foldlM ExtTrack.forIn ExtTrack.forInOf
  ExtTrack.imp extBeside_of_rewriter extBeside_of_rewriterMany ExtOutside ExtOutside.filter
  ExtOutside.ite extTrack_callSites
  from FirTalos.Binary.LinkerFixedWidth

open FirTalos.Linker (bind_ok persistentPlan probeModule)
open FirTalos.Binary.HelperExports (transform_post)

open private applySteps applyPersistentPlan helperTailCalls
  from Fir.Wasm.Emit.ResidentLinker
open private hasNames_of_has hasNames_of_names has_of_stay tailCall_rewriteFunction_name
  plan_hasNames_of_old calls_of_callsOnlyB still_of_stillB
  from FirTalos.Binary.FixedWidthNatContract

private abbrev fwnRefl {P : Name → Prop} (a : Array FwFunction) : ExtTrack P a a :=
  ExtTrack.refl a
private abbrev fwnTrans {P : Name → Prop} {a b c : Array FwFunction}
    (x : ExtTrack P a b) (y : ExtTrack P b c) : ExtTrack P a c :=
  ExtTrack.trans x y
private abbrev fwnAppend {P : Name → Prop} {a b : Array FwFunction}
    (c : Array FwFunction) (x : ExtTrack P a b) : ExtTrack P a (b ++ c) :=
  ExtTrack.append c x
private abbrev fwnPush {P : Name → Prop} {a b : Array FwFunction}
    (c : FwFunction) (x : ExtTrack P a b) : ExtTrack P a (b.push c) :=
  ExtTrack.push c x
private abbrev fwnMap {P : Name → Prop} {a : Array FwFunction} {φ : FwFunction → FwFunction}
    (h : ∀ f, Cells f → ExtBeside P f (φ f)) : ExtTrack P a (a.map φ) :=
  ExtTrack.map h
private abbrev fwnFoldlM {P : Name → Prop} {ε α : Type}
    {φ : Array FwFunction → α → Except ε (Array FwFunction)}
    (each : ∀ a x b, φ a x = .ok b → ExtTrack P a b) {xs : Array α}
    {a b : Array FwFunction} (ok : xs.foldlM φ a = .ok b) : ExtTrack P a b :=
  ExtTrack.foldlM each ok
private abbrev fwnForIn {P : Name → Prop} {ε α : Type}
    {φ : α → Array FwFunction → Except ε (ForInStep (Array FwFunction))}
    (each : ∀ x a r, φ x a = .ok r → ExtTrack P a r.value) {xs : Array α}
    {a b : Array FwFunction} (ok : forIn xs a φ = .ok b) : ExtTrack P a b :=
  ExtTrack.forIn each ok
private abbrev fwnForInOf {P : Name → Prop} {ε α σ : Type}
    (π : σ → Array FwFunction) {φ : α → σ → Except ε (ForInStep σ)}
    (each : ∀ x a r, φ x a = .ok r → ExtTrack P (π a) (π r.value)) {xs : Array α}
    {a b : σ} (ok : forIn xs a φ = .ok b) : ExtTrack P (π a) (π b) :=
  ExtTrack.forInOf π each ok

private theorem fwnAbsent {ds : Array Name}
    (none : ds.all (fun n => !allFixedWidthNatDecls.contains n) = true)
    {n : Name} (h : AllFixedWidthNatDecl n) : ds.contains n = false := by
  rw [Bool.eq_false_iff]
  intro mem
  have hAll := Array.all_eq_true_iff_forall_mem.mp none n (Array.contains_iff_mem.mp mem)
  unfold AllFixedWidthNatDecl at h
  rw [h] at hAll; cases hAll

private theorem fwnAbsent_filter {ds : Array Name}
    (none : ds.all (fun n => !allFixedWidthNatDecls.contains n) = true) (p : Name → Bool) :
    (ds.filter p).all (fun n => !allFixedWidthNatDecls.contains n) = true := by
  rw [Array.all_eq_true_iff_forall_mem] at none ⊢
  exact fun n mem => none n (Array.mem_filter.mp mem).1

private theorem fwnOutside_of {r : Array ResidentCallSite.Rewrite}
    (h : (r.all fun x => match x.target with
      | .declaration n => !allFixedWidthNatDecls.contains n
      | _ => true) = true) :
    ExtOutside AllFixedWidthNatDecl r := by
  intro x mem n hn eq
  have hX := Array.all_eq_true_iff_forall_mem.mp h x mem
  simp only [eq] at hX
  unfold AllFixedWidthNatDecl at hn
  rw [hn] at hX; cases hX

private theorem fwn_ne_named {n target : Name} (h : AllFixedWidthNatDecl n)
    (hOut : allFixedWidthNatDecls.contains target = false) : n ≠ target := by
  rintro rfl
  unfold AllFixedWidthNatDecl at h
  rw [h] at hOut; cases hOut

private theorem numeric_disjoint_fwn :
    (ResidentNumeric.externalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem numeric_extNames_disjoint_fwn :
    ((ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).all fun n =>
      !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem hash_disjoint_fwn :
    (ResidentHash.externalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem string_disjoint_fwn :
    (ResidentString.externalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem string_avail_disjoint_fwn :
    (ResidentString.availableExternalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem natArith_disjoint_fwn :
    (ResidentNatArithmetic.externalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem array_disjoint_fwn :
    (ResidentArray.externalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem array_avail_disjoint_fwn :
    (ResidentArray.availableExternalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem byteArray_disjoint_fwn :
    (ResidentByteArray.externalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem fallback_disjoint_fwn :
    (ResidentFallback.externalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel
private theorem scalarBox_disjoint_fwn :
    (ResidentScalarBox.externalDeclarations.all fun n => !allFixedWidthNatDecls.contains n) = true := by
  decide +kernel

private theorem runtime_extOutside_fwn : ExtOutside AllFixedWidthNatDecl ResidentRuntime.callSiteRewrites :=
  fwnOutside_of (by decide +kernel)
private theorem natArith_extOutside_fwn : ExtOutside AllFixedWidthNatDecl ResidentNatArithmetic.callSiteRewrites :=
  fwnOutside_of (by decide +kernel)
private theorem natShift_extOutside_fwn : ExtOutside AllFixedWidthNatDecl ResidentNatShift.callSiteRewrites :=
  fwnOutside_of (by decide +kernel)
private theorem array_extOutside_fwn : ExtOutside AllFixedWidthNatDecl ResidentArray.trustedCallSiteRewrites :=
  fwnOutside_of (by decide +kernel)
open private internalCallSiteRewrites from Fir.Wasm.Emit.ResidentBigNumeric in
private theorem big_extOutside_fwn : ExtOutside AllFixedWidthNatDecl internalCallSiteRewrites :=
  fwnOutside_of (by decide +kernel)

local macro "fwn_added" : tactic => `(tactic| repeat' first
  | with_reducible exact fwnRefl _
  | refine fwnAppend _ ?_
  | refine fwnPush _ ?_
  | split)

/-! ### `ExtTrack AllFixedWidthNatDecl` for all 37 non-`{fixedWidth, float, usize}` plain steps -/

private theorem fwnTrack_allocator (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentAllocator.install m false) := by
  unfold ResidentAllocator.install
  simp only [Bool.false_eq_true, ite_false]
  post; all_goals fwn_added

section
open private rewriteInstruction installBinding from Fir.Wasm.Emit.ResidentConstructor
private theorem fwnTrack_constructors (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentConstructor.internalizeConstructors m false) := by
  have hRw : ∀ (bs : _) (f : FwFunction), Cells f →
      ExtBeside AllFixedWidthNatDecl f { f with body := f.body.map (rewriteInstruction bs) } :=
    fun bs f cf => extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf
  have hInst : ∀ {a b : Array FwFunction} {x : _},
      installBinding a x = .ok b → ExtTrack AllFixedWidthNatDecl a b := by
    intro a b x ok
    have hP : Post (fun b => ExtTrack AllFixedWidthNatDecl a b) (installBinding a x) := by
      unfold installBinding; post; fwn_added
    exact hP _ ok
  unfold ResidentConstructor.internalizeConstructors
  simp only [Bool.false_eq_true, ite_false]
  post
  exact fwnTrans (fwnMap (hRw _)) (fwnFoldlM (fun _ _ _ => hInst) (by assumption))
end

section
open private rewriteInstruction installBinding internalizeMatching from Fir.Wasm.Emit.ResidentLiteral
private theorem fwnTrack_literals (p : RuntimeOp → Bool) (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (internalizeMatching p m false) := by
  have hRw : ∀ (bs : _) (f : FwFunction), Cells f →
      ExtBeside AllFixedWidthNatDecl f { f with body := f.body.map (rewriteInstruction bs) } :=
    fun bs f cf => extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf
  have hInst : ∀ {a b : Array FwFunction} {x : _},
      installBinding a x = .ok b → ExtTrack AllFixedWidthNatDecl a b := by
    intro a b x ok
    have hP : Post (fun b => ExtTrack AllFixedWidthNatDecl a b) (installBinding a x) := by
      unfold installBinding; post; fwn_added
    exact hP _ ok
  unfold internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  post
  exact fwnTrans (fwnMap (hRw _)) (fwnFoldlM (fun _ _ _ => hInst) (by assumption))
end

section
open private rewriteInstruction installBinding from Fir.Wasm.Emit.ResidentScalarBox
private theorem fwnTrack_scalarBoxes_ops (m : FwModule) (ops : Array RuntimeOp) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentScalarBox.internalizeOperations m ops false) := by
  have hRw : ∀ (bs : _) (f : FwFunction), Cells f →
      ExtBeside AllFixedWidthNatDecl f { f with body := f.body.map (rewriteInstruction bs) } :=
    fun bs f cf => extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun n hn => by rw [rewriteInstruction, fwnAbsent scalarBox_disjoint_fwn hn]; rfl) f cf
  have hInst : ∀ {a b : Array FwFunction} {x : _},
      installBinding a x = .ok b → ExtTrack AllFixedWidthNatDecl a b := by
    intro a b x ok
    have hP : Post (fun b => ExtTrack AllFixedWidthNatDecl a b) (installBinding a x) := by
      unfold installBinding; post; fwn_added
    exact hP _ ok
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals fwn_added
  all_goals exact fwnTrans (fwnMap (hRw _)) (fwnFoldlM (fun _ _ _ => hInst) (by assumption))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount
private theorem fwnTrack_increments (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentReferenceCount.internalizeIncrements m false) := by
  have hRw : ∀ (bs : _) (f : FwFunction), Cells f →
      ExtBeside AllFixedWidthNatDecl f { f with body := f.body.map (rewriteInstruction bs) } :=
    fun bs f cf => extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf
  unfold ResidentReferenceCount.internalizeIncrements
  simp only [Bool.false_eq_true, ite_false]
  post
  refine fwnTrans (fwnPush _ (fwnRefl _))
    (fwnTrans (fwnMap (hRw _)) (fwnForIn (fun x a r ok => ?_) (by assumption)))
  revert r
  change Post (fun r : ForInStep (Array FwFunction) => ExtTrack AllFixedWidthNatDecl a r.value) _
  post
  fwn_added
end

section
open private rewriteInstruction specializeCheckedDecrementInstructions
  from Fir.Wasm.Emit.ResidentRelease
private theorem fwn_specialize_fixed (ls : LocalKinds) :
    ∀ p, Calls AllFixedWidthNatDecl p → specializeCheckedDecrementInstructions ls p = p
  | [], _ => by rw [specializeCheckedDecrementInstructions]
  | i :: is, ok => by
    rw [Calls] at ok
    have rest := fwn_specialize_fixed ls is ok.2
    have away : ∀ a o q, is ≠ .call (.runtime (.dec a true o)) :: q := by
      intro a o q e; rw [e, Calls, CallsOne] at ok; exact ok.2.1
    cases i
    case block l b =>
      rw [CallsOne] at ok
      rw [specializeCheckedDecrementInstructions, rest, fwn_specialize_fixed ls b ok.1]
    case loop l b =>
      rw [CallsOne] at ok
      rw [specializeCheckedDecrementInstructions, rest, fwn_specialize_fixed ls b ok.1]
    case ifElse a b =>
      rw [CallsOne] at ok
      rw [specializeCheckedDecrementInstructions, rest,
        fwn_specialize_fixed ls a ok.1.1, fwn_specialize_fixed ls b ok.1.2]
    all_goals
      rw [specializeCheckedDecrementInstructions, rest] <;>
        first | (intros; contradiction) | (intros; exact away _ _ _ (by assumption))
termination_by p => sizeOf p

private theorem fwnTrack_releases (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentRelease.internalizeReleases m false) := by
  have hRw : ∀ (bs : _) (f : FwFunction), Cells f →
      ExtBeside AllFixedWidthNatDecl f { f with body := f.body.map (rewriteInstruction bs) } :=
    fun bs f cf => extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf
  unfold ResidentRelease.internalizeReleases
  simp only [Bool.false_eq_true, ite_false]
  post
  fwn_added
  refine fwnTrans (fwnMap fun f cf => ?_) (fwnMap (hRw _))
  have hBlk := specialize_blocks (f.params.toList ++ f.locals.toList) f.body cf.blocks
  refine ⟨rfl, ⟨cf.name, ?_⟩, ?_⟩
  · intro i mem
    rw [show (ResidentRelease.specializeCheckedDecrementFunction f).body =
      specializeCheckedDecrementInstructions (f.params.toList ++ f.locals.toList) f.body from rfl,
      hBlk] at mem
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := cf.blocks j inside
    exact ⟨l, _, rfl⟩
  · intro j l b at_ c
    change (specializeCheckedDecrementInstructions (f.params.toList ++ f.locals.toList) f.body)[j]? = _
    rw [hBlk, List.getElem?_map, at_, Option.map_some]
    dsimp only
    rw [fwn_specialize_fixed _ b c]
end

section
open private rewriteInstruction internalizeBindings from Fir.Wasm.Emit.ResidentMutation
private theorem fwnTrack_mutation_bindings (bs : _) (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (internalizeBindings bs m) := by
  have hRw : ∀ (bs' : _) (f : FwFunction), Cells f →
      ExtBeside AllFixedWidthNatDecl f { f with body := f.body.map (rewriteInstruction bs') } :=
    fun bs' f cf => extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun _ _ => by rw [rewriteInstruction] <;> simp) f cf
  unfold internalizeBindings
  post
  refine fwnTrans (fwnMap (hRw _)) (fwnForIn (fun x a r ok => ?_) (by assumption))
  revert r
  change Post (fun r : ForInStep (Array FwFunction) => ExtTrack AllFixedWidthNatDecl a r.value) _
  post
  fwn_added
end

section
open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentClosureAllocation
private theorem fwnTrack_partialApplications (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentClosureAllocation.internalizePartialApplications m false) := by
  unfold ResidentClosureAllocation.internalizePartialApplications
  simp only [Bool.false_eq_true, ite_false]
  post
  fwn_added
  exact fwnMap (extBeside_of_rewriterMany (φ := rewriteInstruction _)
    (by rewriterMany rewriteInstructions rewriteInstruction)
    (fun _ _ => by rw [rewriteInstruction] <;> simp))
end

section
open private internalizeOperation internalizeOperationWithCallSiteRewrites
  internalizeOperationUnchecked internalizeOperationsUnchecked validateOutput
  installClosureApplicationGlobals rewriteRuntimeInstruction rewriteRuntimeInstructionBatch
  from Fir.Wasm.Emit.ResidentRuntime

private theorem fwnTrack_runtime_output {a : Array FwFunction} (m : FwModule)
    (h : ExtTrack AllFixedWidthNatDecl a m.functions) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl a out.functions) (validateOutput false m) := by
  unfold validateOutput; simp only [Bool.false_eq_true, ite_false]; exact .pure h

private theorem fwnTrack_runtime_op (op : RuntimeOp) (n : Name) (f : FwFunction) (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (internalizeOperationUnchecked op n f m) := by
  unfold internalizeOperationUnchecked
  post
  all_goals fwn_added
  all_goals exact fwnMap (extBeside_of_rewriter (φ := rewriteRuntimeInstruction _ _)
    (by rewriter rewriteRuntimeInstruction)
    (fun _ _ => by rw [rewriteRuntimeInstruction] <;> simp))

private theorem fwnTrack_runtime_batch (bs : _) (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (fwnRefl _)) (fun _ => ?_)
  post
  all_goals
    refine fwnTrans (fwnMap (extBeside_of_rewriter (φ := rewriteRuntimeInstructionBatch _)
      (by rewriter rewriteRuntimeInstructionBatch)
      (fun _ _ => by rw [rewriteRuntimeInstructionBatch] <;> simp)))
      (fwnForInOf Prod.fst (fun x a r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep (Array FwFunction × _) => ExtTrack AllFixedWidthNatDecl a.1 r.value.1) _
    post
    all_goals first | exact fwnRefl _ | exact fwnPush _ (fwnRefl _)

private theorem fwnTrack_getTag (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentRuntime.internalizeGetTag m false) := by
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
  post
  rename_i first _ e
  have kept := fwnTrack_runtime_op .getTag _ _ _ _ e
  exact fwnTrack_runtime_output _
    (fwnTrans (Post.mapError (P := fun b => ExtTrack AllFixedWidthNatDecl m.functions b)
      (fun _ => extTrack_callSites runtime_extOutside_fwn) _ (by assumption)) kept)

private theorem fwnTrack_isShared (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentRuntime.internalizeIsShared m false) := by
  unfold ResidentRuntime.internalizeIsShared internalizeOperation
  post
  exact fwnTrack_runtime_output _ (fwnTrack_runtime_op .isShared _ _ _ _ ‹_›)

private theorem fwnTrack_getObjTagNat (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentRuntime.internalizeGetObjTagNat m false) := by
  unfold ResidentRuntime.internalizeGetObjTagNat
  post; all_goals first | exact fwnTrack_runtime_output _ (fwnPush _ (fwnRefl _)) | fwn_added

private theorem fwnTrack_readProjections (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentRuntime.internalizeReadProjections m false) := by
  unfold ResidentRuntime.internalizeReadProjections
  post
  exact fwnTrack_runtime_output _ (fwnTrack_runtime_batch _ _ _ ‹_›)

private theorem fwnTrack_closureProjections (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentRuntime.internalizeClosureProjections m false) := by
  unfold ResidentRuntime.internalizeClosureProjections
  have same : ∀ (c : Bool) g, (if c then installClosureApplicationGlobals m else (m, g)).1.functions = m.functions := by
    intro c g; cases c <;> rfl
  post
  have kept := fwnTrack_runtime_batch _ _ _ ‹_›
  rw [same] at kept
  exact fwnTrack_runtime_output _ kept

private theorem fwnTrack_closureMatches (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentRuntime.internalizeClosureMatches m false) := by
  unfold ResidentRuntime.internalizeClosureMatches
  post; all_goals first
    | with_reducible exact fwnRefl _
    | rename_i e
      have kept := fwnTrack_runtime_batch _ _ _ e
      exact fwnTrack_runtime_output _ (fwnTrans (fwnPush _ (fwnRefl _)) kept)
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNumeric
private theorem fwnTrack_numeric (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentNumeric.internalize m false) := by
  unfold ResidentNumeric.internalize; simp only [Bool.false_eq_true, ite_false]
  post
  fwn_added
  exact fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun n hn => by rw [rewriteInstruction, fwnAbsent (fwnAbsent_filter numeric_disjoint_fwn _) hn]; rfl))

private theorem fwnTrack_numericAvail (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentNumeric.internalizeAvailable m false) := by
  unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post
  fwn_added
  exact fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun n hn => by rw [rewriteInstruction, fwnAbsent (fwnAbsent_filter numeric_disjoint_fwn _) hn]; rfl))
end

section
open private rewriteInstruction replacementNames from Fir.Wasm.Emit.ResidentBigNumeric
private theorem fwnTrack_bigNumeric (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentBigNumeric.internalize m false) := by
  have hNone : ∀ n, AllFixedWidthNatDecl n → replacementNames.get? n = none := by
    intro n hn
    have out : ∀ d ∈ ResidentNumeric.externalDeclarations, ResidentNumeric.externalName d ≠ n := by
      intro d mem e
      have hD := Array.all_eq_true_iff_forall_mem.mp numeric_extNames_disjoint_fwn
        (ResidentNumeric.externalName d) (Array.mem_map_of_mem mem)
      rw [e] at hD; unfold AllFixedWidthNatDecl at hn; rw [hn] at hD; cases hD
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
  unfold ResidentBigNumeric.internalize; simp only [Bool.false_eq_true, ite_false]
  post
  fwn_added
  exact fwnTrans (Post.mapError (P := fun b => ExtTrack AllFixedWidthNatDecl m.functions b)
    (fun _ => extTrack_callSites big_extOutside_fwn) _ (by assumption))
    (fwnMap (extBeside_of_rewriter (φ := rewriteInstruction replacementNames)
      (by rewriter rewriteInstruction) (fun n hn => by rw [rewriteInstruction, hNone n hn])))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic
private theorem fwnTrack_natArith (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentNatArithmetic.internalizeAvailable m false) := by
  unfold ResidentNatArithmetic.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post
  all_goals fwn_added
  all_goals
    exact fwnTrans (Post.mapError (P := fun b => ExtTrack AllFixedWidthNatDecl m.functions b)
      (fun _ => extTrack_callSites (ExtOutside.filter natArith_extOutside_fwn _)) _ (by assumption))
      (fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
        (fun n hn => by rw [rewriteInstruction, fwnAbsent (fwnAbsent_filter natArith_disjoint_fwn _) hn]; rfl)))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatMod
private theorem fwnTrack_natMod (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentNatMod.internalize m false) := by
  unfold ResidentNatMod.internalize; simp only [Bool.false_eq_true, ite_false]
  post
  fwn_added
  exact fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun n hn => by
      rw [rewriteInstruction, ite_eq_right]
      intro e; exact fwn_ne_named hn (by decide +kernel) (beq_iff_eq.mp e)))

private theorem fwnTrack_natModAvail (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentNatMod.internalizeAvailable m false) := by
  unfold ResidentNatMod.internalizeAvailable; post
  all_goals first | exact fwnTrack_natMod _ | fwn_added
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift
private theorem fwnTrack_natShift (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentNatShift.internalizeAvailable m false) := by
  unfold ResidentNatShift.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post
  all_goals fwn_added
  all_goals
    exact fwnTrans (Post.mapError (P := fun b => ExtTrack AllFixedWidthNatDecl m.functions b)
      (fun _ => extTrack_callSites (ExtOutside.ite natShift_extOutside_fwn _)) _ (by assumption))
      (fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
        (fun n hn => by
          rw [rewriteInstruction, ite_eq_right, ite_eq_right] <;>
            intro e <;>
            exact fwn_ne_named hn (by decide +kernel) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).2))))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform
private theorem fwnTrack_platform (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentPlatform.internalizeAvailable m false) := by
  unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals fwn_added
  exact fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun n hn => by
      rw [rewriteInstruction, ite_eq_right]
      intro e; exact fwn_ne_named hn (by decide +kernel) (beq_iff_eq.mp e)))
end

private theorem fwnTrack_ensureString (m : FwModule) (ds : Array Name) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentString.ensureHelpers m ds) := by
  unfold ResidentString.ensureHelpers; post; all_goals fwn_added

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentName
private theorem fwnTrack_name (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentName.internalizeAvailable m false) := by
  unfold ResidentName.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post
  all_goals fwn_added
  exact fwnTrans (Post.mapError (fwnTrack_ensureString _ _) _ (by assumption))
    (fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun n hn => by
        rw [rewriteInstruction, ite_eq_right]
        intro e; exact fwn_ne_named hn (by decide +kernel) (beq_iff_eq.mp e))))
end

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentHash
private theorem fwnTrack_hash (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentHash.internalizeAvailable m false) := by
  unfold ResidentHash.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
  post
  all_goals fwn_added
  all_goals first
    | exact fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
        (fun n hn => by rw [rewriteInstruction, fwnAbsent (fwnAbsent_filter hash_disjoint_fwn _) hn]; rfl))
    | exact fwnTrans (Post.mapError (fwnTrack_ensureString _ _) _ (by assumption))
        (fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
          (fun n hn => by rw [rewriteInstruction, fwnAbsent (fwnAbsent_filter hash_disjoint_fwn _) hn]; rfl)))
end

section
open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentString
private theorem fwnTrack_stringSelected (m : FwModule) (ds : Array Name)
    (hDisj : ds.all (fun n => !allFixedWidthNatDecls.contains n) = true) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (internalizeSelected m ds false) := by
  have hRw : ∀ f, Cells f → ExtBeside AllFixedWidthNatDecl f { f with body := f.body.map (rewriteInstruction ds) } :=
    extBeside_of_rewriter (by rewriter rewriteInstruction)
      (fun n hn => by rw [rewriteInstruction, fwnAbsent hDisj hn]; rfl)
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post
  all_goals fwn_added
  all_goals first
    | exact fwnMap hRw
    | exact fwnTrans (fwnTrans (Post.mapError (fwnTrack_increments _) _ (by assumption))
        (Post.mapError (fwnTrack_scalarBoxes_ops _ _) _ (by assumption))) (fwnMap hRw)
    | exact fwnTrans (Post.mapError (fwnTrack_increments _) _ (by assumption)) (fwnMap hRw)
    | exact fwnTrans (Post.mapError (fwnTrack_scalarBoxes_ops _ _) _ (by assumption)) (fwnMap hRw)

private theorem fwnTrack_stringStrict (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentString.internalize m false) :=
  fwnTrack_stringSelected m _ string_disjoint_fwn

private theorem fwnTrack_stringAvail (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentString.internalizeAvailable m false) := by
  unfold ResidentString.internalizeAvailable; post
  all_goals first
    | exact fwnTrack_stringSelected _ _ (fwnAbsent_filter string_avail_disjoint_fwn _)
    | fwn_added
end

section
open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentFallback
private theorem fwnTrack_fallbackSelected (m : FwModule) (ds : Array Name)
    (hDisj : ds.all (fun n => !allFixedWidthNatDecls.contains n) = true) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (internalizeSelected m ds false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post
  fwn_added
  exact fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun n hn => by rw [rewriteInstruction, fwnAbsent hDisj hn]; rfl))

private theorem fwnTrack_fallbacks (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentFallback.internalize m false) := by
  unfold ResidentFallback.internalize
  exact fwnTrack_fallbackSelected _ _ fallback_disjoint_fwn

private theorem fwnTrack_fallbacksAvail (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentFallback.internalizeAvailable m false) := by
  unfold ResidentFallback.internalizeAvailable; post
  all_goals first | exact fwnTrack_fallbackSelected _ _ (fwnAbsent_filter fallback_disjoint_fwn _) | fwn_added
end

section
open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentArray
private theorem fwnTrack_arraySelected (m : FwModule) (ds : Array Name)
    (hDisj : ds.all (fun n => !allFixedWidthNatDecls.contains n) = true) (c : _) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (internalizeSelected m ds c false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post
  all_goals fwn_added
  all_goals
    refine fwnTrans (Post.mapError (P := fun b => ExtTrack AllFixedWidthNatDecl m.functions b)
      (fun _ => extTrack_callSites ?_) _ (by assumption))
      (fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
        (fun n hn => by rw [rewriteInstruction, fwnAbsent hDisj hn]; rfl)))
    intro x mem
    split at mem
    all_goals first
      | exact ExtOutside.filter array_extOutside_fwn _ x mem
      | simp at mem

private theorem fwnTrack_arraysStrict (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentArray.internalize m false) := by
  unfold ResidentArray.internalize; exact fwnTrack_arraySelected _ _ array_disjoint_fwn _

private theorem fwnTrack_arraysTrusted (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentArray.internalizeTrusted m false) := by
  unfold ResidentArray.internalizeTrusted; exact fwnTrack_arraySelected _ _ array_disjoint_fwn _

private theorem fwnTrack_arraysAvail (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentArray.internalizeAvailable m false) := by
  unfold ResidentArray.internalizeAvailable; post
  exact fwnTrack_arraySelected _ _ (fwnAbsent_filter array_avail_disjoint_fwn _) _

private theorem fwnTrack_arraysAvailTrusted (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentArray.internalizeAvailableTrusted m false) := by
  unfold ResidentArray.internalizeAvailableTrusted; post
  exact fwnTrack_arraySelected _ _ (fwnAbsent_filter array_avail_disjoint_fwn _) _
end

section
open private rewriteInstruction internalizeSelected from Fir.Wasm.Emit.ResidentByteArray
private theorem fwnTrack_byteArraySelected (m : FwModule) (ds : Array Name)
    (hDisj : ds.all (fun n => !allFixedWidthNatDecls.contains n) = true) (c : _) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (internalizeSelected m ds c false) := by
  unfold internalizeSelected; simp only [Bool.false_eq_true, ite_false]
  post
  all_goals fwn_added
  all_goals exact fwnMap (extBeside_of_rewriter (by rewriter rewriteInstruction)
    (fun n hn => by rw [rewriteInstruction, fwnAbsent hDisj hn]; rfl))

private theorem fwnTrack_byteArraysAvail (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentByteArray.internalizeAvailable m false) := by
  unfold ResidentByteArray.internalizeAvailable; post
  all_goals first
    | with_reducible exact fwnRefl _
    | exact fwnTrack_byteArraySelected _ _ (fwnAbsent_filter byteArray_disjoint_fwn _) _
    | exact Post.imp (fwnTrack_byteArraySelected _ _ (fwnAbsent_filter byteArray_disjoint_fwn _) _)
        fun h => fwnTrans (Post.mapError (fwnTrack_scalarBoxes_ops _ _) _ (by assumption)) h

private theorem fwnTrack_byteArraysTrusted (m : FwModule) :
    Post (fun out => ExtTrack AllFixedWidthNatDecl m.functions out.functions)
      (ResidentByteArray.internalizeAvailableTrusted m false) := by
  unfold ResidentByteArray.internalizeAvailableTrusted; post
  all_goals first
    | with_reducible exact fwnRefl _
    | exact fwnTrack_byteArraySelected _ _ (fwnAbsent_filter byteArray_disjoint_fwn _) _
    | exact Post.imp (fwnTrack_byteArraySelected _ _ (fwnAbsent_filter byteArray_disjoint_fwn _) _)
        fun h => fwnTrans (Post.mapError (fwnTrack_scalarBoxes_ops _ _) _ (by assumption)) h
end

section
open private rewriteRuntimeInstruction rewriteExternalInstruction internalizeRuntimeOne
  internalizeRuntime from Fir.Wasm.Emit.ResidentFloat
private theorem fwnTrack_floatOne (P : Name → Prop) (m : FwModule) (op : RuntimeOp) :
    Post (fun out => ExtTrack P m.functions out.functions) (internalizeRuntimeOne m op) := by
  unfold internalizeRuntimeOne; post; fwn_added
  exact fwnMap (extBeside_of_rewriter (by rewriter rewriteRuntimeInstruction)
    (fun _ _ => by rw [rewriteRuntimeInstruction] <;> simp))

private theorem fwnTrack_floatRuntime (P : Name → Prop) (m : FwModule) :
    Post (fun out => ExtTrack P m.functions out.functions) (internalizeRuntime m) := by
  unfold internalizeRuntime
  intro out ok
  dsimp only at ok
  rw [← Array.foldlM_toList] at ok
  revert ok
  generalize (Array.toList _) = xs
  intro ok
  induction xs generalizing m with
  | nil => cases ok; exact fwnRefl _
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨c, first, ok⟩ := bind_ok ok
    exact fwnTrans (fwnTrack_floatOne P _ _ _ first) (ih _ ok)

private theorem float_spares_nonFloat {n : Name}
    (hNotFloat : ResidentFloat.externalDeclarations.contains n = false)
    (s : ResidentLinker.Step) (hS : s = .floatStrict ∨ s = .floatAvailable)
    {m out : FwModule} (ok : applyStep false s m = .ok out) :
    ExtTrack (· = n) m.functions out.functions := by
  have hNotDs : ∀ (ds : Array Name), (∀ d ∈ ds, d ∈ ResidentFloat.externalDeclarations) →
      ds.contains n = false := fun ds hSub => by
    rw [Bool.eq_false_iff]; intro hC
    have hIn := Array.contains_iff_mem.mpr (hSub n (Array.contains_iff_mem.mp hC))
    rw [hNotFloat] at hIn; cases hIn
  rcases hS with rfl | rfl
  · unfold applyStep at ok
    have hP : Post (fun out => ExtTrack (· = n) m.functions out.functions)
        (ResidentFloat.internalize m false) := by
      unfold ResidentFloat.internalize; simp only [Bool.false_eq_true, ite_false]
      post
      fwn_added
      exact fwnTrans (fwnTrack_floatRuntime (· = n) _ _ (by assumption))
        (fwnMap (extBeside_of_rewriter (by rewriter rewriteExternalInstruction)
          (fun d hd => by subst hd; rw [rewriteExternalInstruction, hNotFloat]; rfl)))
    exact transform_post hP _ ok
  · unfold applyStep at ok
    have hP : Post (fun out => ExtTrack (· = n) m.functions out.functions)
        (ResidentFloat.internalizeAvailable m false) := by
      unfold ResidentFloat.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]
      post
      all_goals first
        | with_reducible exact fwnRefl m.functions
        | (fwn_added
           exact fwnTrans (fwnTrack_floatRuntime (· = n) _ _ (by assumption))
             (fwnMap (extBeside_of_rewriter (by rewriter rewriteExternalInstruction)
               (fun d hd => by
                 subst hd
                 rw [rewriteExternalInstruction, hNotDs _ (fun x hx => (Array.mem_filter.mp hx).1)]; rfl))))
    exact transform_post hP _ ok
end

/-- Every step outside `{cacheSets, fixedWidthAvailable, floatStrict, floatAvailable,
usizeAvailable, tailCalls}` preserves probe blocks for ALL 15 `AllFixedWidthNatDecl` ops! -/
private theorem fwn_spares_other_steps {n : Name} (hFwn : AllFixedWidthNatDecl n)
    {s : ResidentLinker.Step}
    (hNC : s ≠ .cacheSets) (hPlain : isTailCallStep s = false)
    (hFW : s ≠ .fixedWidthAvailable) (hFS : s ≠ .floatStrict)
    (hFA : s ≠ .floatAvailable) (hUS : s ≠ .usizeAvailable)
    {m out : FwModule} (ok : applyStep false s m = .ok out) :
    ExtTrack (· = n) m.functions out.functions := by
  have ofPost : ∀ {step : ResidentLinker.Step},
      Post (fun o => ExtTrack AllFixedWidthNatDecl m.functions o.functions) (applyStep false step m) →
      applyStep false step m = .ok out → ExtTrack (· = n) m.functions out.functions :=
    fun h ok' => ExtTrack.imp (fun d hd => hd ▸ hFwn) (h out ok')
  cases s with
  | fixedWidthAvailable => exact absurd rfl hFW
  | floatStrict => exact absurd rfl hFS
  | floatAvailable => exact absurd rfl hFA
  | usizeAvailable => exact absurd rfl hUS
  | cacheSets => exact absurd rfl hNC
  | directSelfTailCallsRequired | directSelfTailCallsAvailable => simp [isTailCallStep] at hPlain
  | getTag => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_getTag m)) ok
  | isShared => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_isShared m)) ok
  | getObjTagNatAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_getObjTagNat m)) ok
  | readProjections => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_readProjections m)) ok
  | closureProjections => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_closureProjections m)) ok
  | closureMatches => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_closureMatches m)) ok
  | allocator => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_allocator m)) ok
  | constructors => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_constructors m)) ok
  | immediateNaturals => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_literals _ m)) ok
  | partialApplications => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_partialApplications m)) ok
  | setters => exact ofPost (by unfold applyStep; exact transform_post (by
      unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]
      post; exact fwnTrack_mutation_bindings _ _ _ ‹_›)) ok
  | increments => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_increments m)) ok
  | releases => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_releases m)) ok
  | tagSetters => exact ofPost (by unfold applyStep; exact transform_post (by
      unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]
      post; exact fwnTrack_mutation_bindings _ _ _ ‹_›)) ok
  | scalarBoxesAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_scalarBoxes_ops m _)) ok
  | numericStrict => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_numeric m)) ok
  | numericAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_numericAvail m)) ok
  | bigNumeric => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_bigNumeric m)) ok
  | natArithmeticAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_natArith m)) ok
  | stringOperations => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_stringStrict m)) ok
  | stringOperationsAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_stringAvail m)) ok
  | hashAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_hash m)) ok
  | nameAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_name m)) ok
  | stringLiterals => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_literals _ m)) ok
  | fallbacks => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_fallbacks m)) ok
  | fallbacksAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_fallbacksAvail m)) ok
  | arraysStrict => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_arraysStrict m)) ok
  | arraysAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_arraysAvail m)) ok
  | arraysTrustedStrict => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_arraysTrusted m)) ok
  | arraysTrustedAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_arraysAvailTrusted m)) ok
  | byteArraysAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_byteArraysAvail m)) ok
  | byteArraysTrustedAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_byteArraysTrusted m)) ok
  | natModStrict => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_natMod m)) ok
  | natModAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_natModAvail m)) ok
  | natShiftAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_natShift m)) ok
  | platformAvailable => exact ofPost (by unfold applyStep; exact transform_post (fwnTrack_platform m)) ok

private theorem stepAt_of_extTrack {make : List Ins → List FwFunction → Prop} {n : Name}
    {m out : FwModule} (h : ExtTrack (· = n) m.functions out.functions) :
    StepAt make (.declaration n) m out :=
  ⟨[.call (.declaration n)], .inl rfl, fun i f at_ cf => by
    obtain ⟨g, atg, bes⟩ := h i f at_ cf
    exact ⟨g, atg, fun j l block => bes.stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩)⟩⟩

private theorem stepAt_of_slots_same {make : List Ins → List FwFunction → Prop} {n : Name}
    {m out : FwModule} (h : Slots n n m.functions out.functions) :
    StepAt make (.declaration n) m out :=
  ⟨[.call (.declaration n)], .inl rfl, fun i f at_ cf => by
    obtain ⟨g, atg, slot⟩ := h i f at_
    exact ⟨g, atg, (slot cf).2⟩⟩

/-! ### Inline call-site rewrite placement for `USize.ofNat` and `USize.toNat` -/

section CallSiteInline

open private rewriteFunction rewriteInstructions rewriteInstruction
  from Fir.Wasm.Emit.ResidentCallSite
open private list_mapM_getElem? from FirTalos.HostedBackend

private theorem callSite_rewrites_probe {decl : Name} {rw_ : ResidentCallSite.Rewrite}
    {r : Array ResidentCallSite.Rewrite}
    (hFind : r.find? (·.target == .declaration decl) = some rw_)
    {m : FwModule} {out : Array FwFunction}
    (hOk : ResidentCallSite.rewriteModuleFunctions r m = .ok out) :
    ∀ (i : Nat) f, m.functions[i]? = some f → Cells f →
      ∃ g, out[i]? = some g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l [.call (.declaration decl)]) →
          g.body[j]? = some (.block l rw_.body) := by
  unfold ResidentCallSite.rewriteModuleFunctions at hOk
  obtain ⟨_, _, hMapM⟩ := bind_ok hOk
  intro i f hAt hCells
  have hAtList : m.functions.toList[i]? = some f := Array.getElem?_toList.trans hAt
  rw [Array.mapM_eq_mapM_toList] at hMapM
  cases hL : m.functions.toList.mapM (rewriteFunction r) with
  | error _ => simp [hL] at hMapM
  | ok ys =>
    simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hMapM
    subst hMapM
    obtain ⟨g, hGAt, hRewrite⟩ := list_mapM_getElem? hL hAtList
    refine ⟨g, Array.getElem?_toList.symm.trans hGAt, ?_⟩
    unfold rewriteFunction at hRewrite
    obtain ⟨x, hRes, hEq⟩ := bind_ok hRewrite
    cases hEq
    have hRef := refine_same r f
    have hKeep := FirTalos.Linker.reserveLocals_keeps hRes
    have hBodyX : x.body = f.body := by rw [hKeep.body, FirTalos.Linker.subst_keep, hRef.body]
    have hList : ∀ bs : List Ins,
        (∀ ins ∈ bs, ∃ l b, ins = Fir.Wasm.Instruction.block l b) →
        ∀ (j : Nat) l, bs[j]? = some (Fir.Wasm.Instruction.block l [.call (.declaration decl)]) →
          (rewriteInstructions r bs)[j]? = some (Fir.Wasm.Instruction.block l rw_.body) := by
      intro bs
      induction bs with
      | nil => intro _ j l hJ; simp at hJ
      | cons hd tl ih =>
        intro hBs j l hJ
        obtain ⟨l0, b0, rfl⟩ := hBs hd (by simp)
        have hStep : rewriteInstructions r (Fir.Wasm.Instruction.block l0 b0 :: tl) =
            Fir.Wasm.Instruction.block l0 (rewriteInstructions r b0) :: rewriteInstructions r tl := by
          simp [rewriteInstructions, rewriteInstruction]
        rw [hStep]
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Fir.Wasm.Instruction.block.injEq] at hJ ⊢
          obtain ⟨rfl, rfl⟩ := hJ
          simp [rewriteInstructions, rewriteInstruction, hFind]
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hJ ⊢
          exact ih (fun ins hm => hBs ins (List.mem_cons_of_mem _ hm)) j' l hJ
    intro j l hJ
    exact hList x.body (by rw [hBodyX]; exact hCells.blocks) j l (by rw [hBodyX]; exact hJ)

private theorem callSite_untouched_probe {decl : Name}
    {r : Array ResidentCallSite.Rewrite}
    (hNone : r.find? (·.target == .declaration decl) = none)
    {m : FwModule} {out : Array FwFunction}
    (hOk : ResidentCallSite.rewriteModuleFunctions r m = .ok out) :
    ∀ (i : Nat) f, m.functions[i]? = some f → Cells f →
      ∃ g, out[i]? = some g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l [.call (.declaration decl)]) →
          g.body[j]? = some (.block l [.call (.declaration decl)]) := by
  have hTr := extTrack_callSites (P := (· = decl)) (fun x mem n hn eq => by
    subst hn
    have hF := Array.find?_eq_none.mp hNone x mem
    rw [eq] at hF; simp at hF) hOk
  intro i f hAt hCells
  obtain ⟨g, atg, bes⟩ := hTr i f hAt hCells
  exact ⟨g, atg, fun j l hJ => bes.stays j l _ hJ (by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩)⟩

end CallSiteInline

section USizeInlineSteps

open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize

private theorem usize_rewrite_preserves_flat {present : Array Name}
    (hSub : ∀ d ∈ present, d ∈ ResidentUSize.externalDeclarations) :
    ∀ is : List Ins, Calls (fun n => ¬ (n ∈ ResidentUSize.externalDeclarations)) is →
      is.map (rewriteInstruction present) = is
  | [], _ => rfl
  | i :: is, hC => by
    rw [Calls] at hC
    rw [List.map_cons, usize_rewrite_preserves_flat hSub is hC.2]
    congr 1
    cases i with
    | call t =>
      cases t with
      | declaration n =>
        rw [CallsOne] at hC
        have hNotP : present.contains n = false := by
          rw [Bool.eq_false_iff]; intro hIn
          exact hC.1 (hSub n (Array.contains_iff_mem.mp hIn))
        rw [rewriteInstruction, hNotP]; rfl
      | runtime _ => rw [CallsOne] at hC; exact hC.1.elim
    | block l b =>
      rw [CallsOne] at hC
      rw [rewriteInstruction, usize_rewrite_preserves_flat hSub b hC.1]
    | loop l b =>
      rw [CallsOne] at hC
      rw [rewriteInstruction, usize_rewrite_preserves_flat hSub b hC.1]
    | ifElse a b =>
      rw [CallsOne] at hC
      rw [rewriteInstruction, usize_rewrite_preserves_flat hSub a hC.1.1,
        usize_rewrite_preserves_flat hSub b hC.1.2]
    | _ => simp [rewriteInstruction]
termination_by is => sizeOf is

private theorem usize_extName_not_in_decls (d : Name) :
    ResidentUSize.externalName d ∉ ResidentUSize.externalDeclarations := by
  intro hMem
  have hFlat : Binary.ExternalNames.Flat (ResidentUSize.externalName d) := ⟨_, rfl⟩
  have hAllNotFlat : ∀ x ∈ ResidentUSize.externalDeclarations, ¬ Binary.ExternalNames.Flat x := by
    intro x hx ⟨s, eq⟩
    simp only [ResidentUSize.externalDeclarations, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases eq
  exact hAllNotFlat _ hMem hFlat

private theorem ofNatCallSite_calls :
    Calls (fun n => n = ResidentUSize.ofNatFunction.name) ofNatCallSiteRewrite.body := by
  simp [ofNatCallSiteRewrite, Calls, CallsOne, ResidentUSize.ofNatFunction]

private theorem toNatCallSite_calls :
    Calls (fun n => n = ResidentUSize.toNatFunction.name) toNatCallSiteRewrite.body := by
  simp [toNatCallSiteRewrite, boxImmediateUSize, Calls, CallsOne, ResidentUSize.toNatFunction]

private theorem ofNatCallSite_falls : Linker.Falls ofNatCallSiteRewrite.body ∧ ofNatCallSiteRewrite.body ≠ [] := by
  refine ⟨?_, by simp [ofNatCallSiteRewrite]⟩
  simp [ofNatCallSiteRewrite, Linker.Falls, Linker.flows, Linker.flowsOne]

private theorem toNatCallSite_falls : Linker.Falls toNatCallSiteRewrite.body ∧ toNatCallSiteRewrite.body ≠ [] := by
  refine ⟨?_, by simp [toNatCallSiteRewrite]⟩
  simp [toNatCallSiteRewrite, boxImmediateUSize, Linker.Falls, Linker.flows, Linker.flowsOne]

private theorem usize_avail_decomp {m out : FwModule}
    (ok : applyStep false .usizeAvailable m = .ok out) :
    let present := ResidentUSize.externalDeclarations.filter fun d =>
      m.imports.any (·.declaration? == some d)
    let callerRewrites := ResidentUSize.callSiteRewrites.filter fun rw =>
      match rw.target with
      | .declaration d => present.contains d
      | .runtime _ => false
    ∃ cr : Array FwFunction,
      ResidentCallSite.rewriteModuleFunctions callerRewrites m = .ok cr ∧
      out.functions =
        (cr.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) ++
        (ResidentUSize.functions.filter fun fn => (present.map ResidentUSize.externalName).contains fn.name) := by
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  unfold ResidentUSize.internalizeAvailable at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  revert out
  change Post (fun o : FwModule => _) _
  post
  all_goals exact ⟨_, FirTalos.Binary.CompiledAbi.mapError_ok ‹_›, rfl⟩

private theorem find_two_filter_fst {α : Type} (a b : α) (p q : α → Bool)
    (hPa : p a = true) (hQa : q a = true) :
    (#[a, b].filter p).find? q = some a := by
  cases hPb : p b <;> simp [hPa, hPb, hQa]

private theorem find_two_filter_snd {α : Type} (a b : α) (p q : α → Bool)
    (hQa : q a = false) (hPb : p b = true) (hQb : q b = true) :
    (#[a, b].filter p).find? q = some b := by
  cases hPa : p a <;> simp [hPa, hQa, hPb, hQb]

private theorem usize_ofNatFunction_mem_functions :
    ResidentUSize.ofNatFunction ∈ ResidentUSize.functions :=
  Array.mem_iff_getElem.mpr ⟨3, by decide, rfl⟩

private theorem usize_toNatFunction_mem_functions :
    ResidentUSize.toNatFunction ∈ ResidentUSize.functions :=
  Array.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩

/-- `.usizeAvailable` installs `ofNatCallSiteRewrite.body` + rooted `ResidentUSize.ofNatFunction`
for `USize.ofNat` (or leaves `[.call (.declaration `USize.ofNat)]` untouched when absent)! -/
private theorem usizeOfNat_stepAt {ss : List ResidentLinker.Step} {m out : FwModule}
    (hReady : BigNumericNamesReady (.usizeAvailable :: ss) m)
    (ok : applyStep false .usizeAvailable m = .ok out) :
    StepAt (fun p fs => p = ofNatCallSiteRewrite.body ∧
      fs = ResidentUSize.ofNatFunction :: bigNumericNatGroup) (.declaration ``USize.ofNat) m out := by
  have hHasBN := bigNumericNamesReady_has_at_usize hReady
  have hTrack := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
  have hHasBNOut := hasNames_of_names hHasBN hTrack.names
  obtain ⟨cr, hCR, hOutFns⟩ := usize_avail_decomp ok
  set present := ResidentUSize.externalDeclarations.filter fun d =>
    m.imports.any (·.declaration? == some d)
  set callerRewrites := ResidentUSize.callSiteRewrites.filter fun rw =>
    match rw.target with
    | .declaration d => present.contains d
    | .runtime _ => false
  by_cases hPres : present.contains ``USize.ofNat = true
  · have hFind : callerRewrites.find? (·.target == .declaration ``USize.ofNat) = some ofNatCallSiteRewrite :=
      find_two_filter_fst ofNatCallSiteRewrite toNatCallSiteRewrite _ _
        (by simpa [ofNatCallSiteRewrite] using hPres) (by decide)
    have hProbe := callSite_rewrites_probe hFind hCR
    have hKeepBody : ofNatCallSiteRewrite.body.map (rewriteInstruction present) = ofNatCallSiteRewrite.body :=
      usize_rewrite_preserves_flat (fun d hd => (Array.mem_filter.mp hd).1) _
        (ofNatCallSite_calls.imp (fun n hn => by rw [hn]; exact usize_extName_not_in_decls ``USize.ofNat) _)
    have hMemOut : ResidentUSize.ofNatFunction ∈ out.functions := by
      rw [hOutFns]
      apply Array.mem_append_right
      refine Array.mem_filter.mpr ⟨usize_ofNatFunction_mem_functions, ?_⟩
      exact Array.contains_iff_mem.mpr (Array.mem_map_of_mem (Array.contains_iff_mem.mp hPres))
    have hRoot : Rooted out.functions ResidentUSize.ofNatFunction :=
      ⟨⟨ResidentUSize.ofNatFunction, hMemOut, .refl _⟩,
       NonAllocNatConv.usizeOfNat.helperFn_settled,
       NonAllocNatConv.usizeOfNat.helperFn_calls_bigNumeric.imp (fun name ⟨h, hMem, hEq⟩ => by
         obtain ⟨g, hGMem, hGName⟩ := hHasBNOut h hMem
         exact ⟨g, hGMem, hGName.trans hEq⟩) _,
       NonAllocNatConv.usizeOfNat.helperFn_real.2,
       NonAllocNatConv.usizeOfNat.helperFn_real.1⟩
    refine ⟨ofNatCallSiteRewrite.body,
      .inr ⟨ResidentUSize.ofNatFunction :: bigNumericNatGroup, ⟨rfl, rfl⟩,
        by simpa using hRoot, by simpa using ofNatCallSite_calls⟩, ?_⟩
    intro i f hAt hCells
    obtain ⟨fn', hFn'At, hBlk⟩ := hProbe i f hAt hCells
    have hLt := (Array.getElem?_eq_some_iff.mp hFn'At).1
    refine ⟨{ fn' with body := fn'.body.map (rewriteInstruction present) }, ?_, ?_⟩
    · rw [hOutFns, Array.getElem?_append_left (by simp [hLt]), Array.getElem?_map, hFn'At]; rfl
    · intro j l hJ
      rw [List.getElem?_map, hBlk j l hJ]
      simp [rewriteInstruction, hKeepBody]
  · have hFalse : present.contains ``USize.ofNat = false := Bool.eq_false_iff.mpr hPres
    have hNone : callerRewrites.find? (·.target == .declaration ``USize.ofNat) = none := by
      rw [Array.find?_eq_none]
      intro rw_ hMem hEq
      have hT := eq_of_beq hEq
      have hP := (Array.mem_filter.mp hMem).2
      rw [hT] at hP
      exact hPres hP
    have hProbe := callSite_untouched_probe hNone hCR
    refine ⟨[.call (.declaration ``USize.ofNat)], .inl rfl, fun i f hAt hCells => ?_⟩
    obtain ⟨fn', hFn'At, hBlk⟩ := hProbe i f hAt hCells
    have hLt := (Array.getElem?_eq_some_iff.mp hFn'At).1
    refine ⟨{ fn' with body := fn'.body.map (rewriteInstruction present) }, ?_, ?_⟩
    · rw [hOutFns, Array.getElem?_append_left (by simp [hLt]), Array.getElem?_map, hFn'At]; rfl
    · intro j l hJ
      rw [List.getElem?_map, hBlk j l hJ]
      simp only [Option.map_some, rewriteInstruction, List.map_cons, List.map_nil, hFalse,
        Bool.false_eq_true, ↓reduceIte]

end USizeInlineSteps

/-! ### Complete `HelperInstalled` for ALL 12 `NonAllocNatConv` ops (0 open step premises!) -/

/-- Code/helper relation for all 12 `NonAllocNatConv` ops (11 single-call + inline `USize.ofNat`). -/
def nonAllocMake : Make := fun _ t p fs =>
  ∃ k : NonAllocNatConv, t = .declaration k.declName ∧
    p = nonAllocCallSiteCode k ∧ fs = k.helperFn :: bigNumericNatGroup

/-- Code/helper relation for the 8 proof-free `NonAllocNatConv` ops. -/
def nonAllocNoProofMake : Make := fun _ t p fs =>
  ∃ k : NonAllocNatConv, k.hasProof = false ∧ t = .declaration k.declName ∧
    p = nonAllocCallSiteCode k ∧ fs = k.helperFn :: bigNumericNatGroup

theorem nonAllocMake_free {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (made : nonAllocMake source t p fs) : ∀ f ∈ fs, Linker.Free f.name := by
  obtain ⟨k, _, _, rfl⟩ := made
  intro f mem
  rcases List.mem_cons.mp mem with rfl | memG
  · exact k.helperFn_free
  · exact bigNumericNatGroup_free f memG

theorem nonAllocMake_falls {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (made : nonAllocMake source t p fs) : Linker.Falls p ∧ p ≠ [] := by
  obtain ⟨k, _, rfl, _⟩ := made
  cases k with
  | usizeOfNat => exact ofNatCallSite_falls
  | _ => simp [nonAllocCallSiteCode, Linker.Falls, Linker.flows, Linker.flowsOne]

private theorem artifactFrontPolicy_steps (art : BinaryArtifact) (entries : Array Name) :
    (Linker.artifactFrontPolicy art entries).steps =
    (ResidentLinker.closedApplicationAvailablePolicy
      (prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName)).steps := rfl

private theorem bigNumericOrder_of_steps_eq {p1 p2 : ResidentLinker.Policy}
    (hEq : p1.steps = p2.steps) (h : BigNumericOrder p2) : BigNumericOrder p1 :=
  ⟨by rw [hEq]; exact h.before⟩

private theorem bigNumericReady_of_order {policy : ResidentLinker.Policy} {s : FwModule}
    (h : BigNumericOrder policy) :
    BigNumericNamesReady policy.steps.toList s ∧ BigNumericReady policy.steps.toList s :=
  ⟨Or.inl h.before, Or.inl h.before⟩

/-- **Complete `HelperInstalled` for ALL 12 `NonAllocNatConv` ops across ALL 42 linker steps!** -/
def nonAllocInstalled : HelperInstalled (fun t => ∃ n, t = .declaration n ∧ NonAllocOwn n) nonAllocMake :=
  HelperInstalled.of_steps
    (fun _ => BigNumericNamesReady)
    (fun _ => BigNumericReady)
    (fun _ => bigNumericNamesReady_invariant)
    (fun _ => bigNumericReady_runInvariant)
    (fun {_ entries art _ _ _} _ _ _ =>
      bigNumericReady_of_order (bigNumericOrder_of_steps_eq (artifactFrontPolicy_steps art entries)
        (closed_before_bigNumeric _ _)))
    (by
      rintro source _ ⟨n, rfl, k, rfl⟩ s hNC hPlain ss m out hReady ok
      by_cases hFW : s = .fixedWidthAvailable
      · subst hFW
        cases hIsFW : k.isFixedWidth with
        | true =>
          rcases fixedWidth_groupInstalls k hIsFW m out hReady ok with hSame | ⟨f, ⟨k', _, hName, rfl⟩, hRoot, _, hSlots⟩
          · exact stepAt_of_slots_same hSame
          · have hEqK : k' = k := by cases k <;> cases k' <;> first | rfl | exact absurd hName (by decide)
            subst k'
            have hCode : nonAllocCallSiteCode k = [.call (.declaration k.helperFn.name)] := by
              cases k <;> simp [NonAllocNatConv.isFixedWidth] at hIsFW ⊢ <;> rfl
            refine ⟨[.call (.declaration k.helperFn.name)],
              .inr ⟨k.helperFn :: bigNumericNatGroup, ⟨k, rfl, hCode.symm, rfl⟩,
                by simpa using hRoot, by simp [Calls, CallsOne]⟩,
              fun i fn at_ cf => let ⟨g, atg, sl⟩ := hSlots i fn at_; ⟨g, atg, (sl cf).2⟩⟩
        | false =>
          have hNotIn : ResidentFixedWidth.externalDeclarations.contains k.declName = false := by
            cases k <;> simp [NonAllocNatConv.isFixedWidth] at hIsFW <;> decide +kernel
          exact stepAt_of_slots_same (fixedWidth_spares_other hNotIn ok)
      by_cases hUS : s = .usizeAvailable
      · subst hUS
        cases k with
        | usizeOfNat =>
          exact (usizeOfNat_stepAt hReady ok).imp fun p fs ⟨hp, hfs⟩ => ⟨.usizeOfNat, rfl, hp, hfs⟩
        | usizeOfNatLT =>
          rcases usizeOfNatLT_groupInstalls m out hReady ok with hSame | ⟨f, ⟨k', _, hName, rfl⟩, hRoot, _, hSlots⟩
          · exact stepAt_of_slots_same hSame
          · have hEqK : k' = .usizeOfNatLT := by cases k' <;> first | rfl | exact absurd hName (by decide)
            subst hEqK
            refine ⟨[.call (.declaration ResidentUSize.ofNatLTFunction.name)],
              .inr ⟨ResidentUSize.ofNatLTFunction :: bigNumericNatGroup, ⟨.usizeOfNatLT, rfl, rfl, rfl⟩,
                by simpa [NonAllocNatConv.helperFn] using hRoot, by simp [Calls, CallsOne]⟩,
              fun i fn at_ cf => let ⟨g, atg, sl⟩ := hSlots i fn at_; ⟨g, atg, (sl cf).2⟩⟩
        | _ =>
          exact stepAt_of_slots_same (usize_spares_other (by decide +kernel) ok)
      by_cases hFS : s = .floatStrict
      · subst hFS
        have hNotFloat : ResidentFloat.externalDeclarations.contains k.declName = false := by
          cases k <;> decide +kernel
        exact stepAt_of_extTrack (float_spares_nonFloat hNotFloat .floatStrict (.inl rfl) ok)
      by_cases hFA : s = .floatAvailable
      · subst hFA
        have hNotFloat : ResidentFloat.externalDeclarations.contains k.declName = false := by
          cases k <;> decide +kernel
        exact stepAt_of_extTrack (float_spares_nonFloat hNotFloat .floatAvailable (.inr rfl) ok)
      exact stepAt_of_extTrack (fwn_spares_other_steps nonAlloc_mem_all hNC hPlain hFW hFS hFA hUS ok))
    (by
      rintro source t p fs x _ ⟨k, _, _, rfl⟩ hReal hHead
      have hBN : Has x.functions bigNumericNatGroup := hReal.resolve_left (by simp [BigNumericBefore])
      intro u hu
      rcases List.mem_cons.mp hu with rfl | huG
      · exact hHead k.helperFn rfl k.helperFn (by simp)
      · exact hBN u huG)

/-- **Complete `HelperInstalled` for the 8 proof-free `NonAllocNatConv` ops.** -/
def nonAllocNoProofInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ NonAllocNoProofOwn n) nonAllocNoProofMake where
  Names := nonAllocInstalled.Names
  Real := nonAllocInstalled.Real
  names := nonAllocInstalled.names
  real := nonAllocInstalled.real
  start := nonAllocInstalled.start
  batch := by
    rintro source _ ⟨n, rfl, k, hNP, rfl⟩ xs ss m out whole hReady ok
    refine (nonAllocInstalled.batch source (.declaration k.declName) ⟨k.declName, rfl, k, rfl⟩
      whole hReady ok).imp fun p fs ⟨k', hEq, hp, hfs⟩ => ?_
    have hK : k' = k := by
      have hN := CallTarget.declaration.inj hEq
      cases k <;> cases k' <;> first | rfl | exact absurd hN (by decide)
    subst k'
    exact ⟨k, hNP, rfl, hp, hfs⟩
  finish := by
    rintro source t p fs x ⟨n, rfl, k, hNP, rfl⟩ ⟨k', _, hEq, hp, hfs⟩ hReal hHead
    exact nonAllocInstalled.finish source (.declaration k.declName) p fs x ⟨k.declName, rfl, k, rfl⟩
      ⟨k', hEq, hp, hfs⟩ hReal hHead

/-! ### Complete `HelperInstalled` for ALL 3 allocating `AllocNatConv` ops (0 open step premises!) -/

/-- The 2 frontier-independent `ResidentNumeric` helpers called by all 3 `AllocNatConv`
helpers (`allocateOneLimbFunction` and `makeNaturalFunction`). -/
def numericMakeNatGroup : List FwFunction := [
  ResidentNumeric.allocateOneLimbFunction,
  ResidentNumeric.makeNaturalFunction]

theorem numericMakeNatGroup_settled : ∀ f ∈ numericMakeNatGroup, Settled f := by
  intro f mem
  simp only [numericMakeNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact numericAllocNatGroup_settled 0 _ (by simp [numericAllocNatGroup])
  · exact numericAllocNatGroup_settled 0 _ (by simp [numericAllocNatGroup])

theorem numericMakeNatGroup_free : ∀ f ∈ numericMakeNatGroup, Linker.Free f.name := by
  intro f mem
  simp only [numericMakeNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact numericAllocNatGroup_free 0 _ (by simp [numericAllocNatGroup])
  · exact numericAllocNatGroup_free 0 _ (by simp [numericAllocNatGroup])

theorem numericMakeNatGroup_still : ∀ f ∈ numericMakeNatGroup, Still f.body := by
  intro f mem
  simp only [numericMakeNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
    exact still_of_stillB _ (by decide +kernel)

theorem numericMakeNatGroup_real :
    ∀ f ∈ numericMakeNatGroup, f.body ≠ [] ∧ isHelper f.name = true := by
  intro f mem
  simp only [numericMakeNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact numericAllocNatGroup_real 0 _ (by simp [numericAllocNatGroup])
  · exact numericAllocNatGroup_real 0 _ (by simp [numericAllocNatGroup])

theorem numericMakeNatGroup_group (g : Nat) :
    Group (ResidentAllocator.allocateFunction g :: numericMakeNatGroup) := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | memN
  · exact ⟨allocateFunction_settled g, Calls.imp (fun _ => False.elim) _ (allocateFunction_silent g)⟩
  · refine ⟨numericMakeNatGroup_settled f memN, ?_⟩
    simp only [numericMakeNatGroup, List.mem_cons, List.not_mem_nil, or_false] at memN
    rcases memN with rfl | rfl
    · exact calls_of_callsOnlyB (p := fun n => n == ResidentAllocator.allocateName)
        (fun n hn => ⟨ResidentAllocator.allocateFunction g, by simp, (beq_iff_eq.mp hn).symm⟩)
        _ (by decide +kernel)
    · exact calls_of_callsOnlyB (p := fun n => n == ResidentNumeric.allocateOneLimbName)
        (fun n hn => ⟨ResidentNumeric.allocateOneLimbFunction, by simp [numericMakeNatGroup],
          (beq_iff_eq.mp hn).symm⟩) _ (by decide +kernel)

/-- Code/helper relation for all 3 `AllocNatConv` ops (`UInt32.toNat`, `UInt64.toNat`, `USize.toNat`). -/
def allocMake : Make := fun _ t p fs =>
  ∃ a : AllocNatConv, t = .declaration a.declName ∧
    p = allocCallSiteCode a ∧ fs = a.helperFn :: numericMakeNatGroup

theorem allocMake_free {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (made : allocMake source t p fs) : ∀ f ∈ fs, Linker.Free f.name := by
  obtain ⟨a, _, _, rfl⟩ := made
  intro f mem
  rcases List.mem_cons.mp mem with rfl | memG
  · exact a.helperFn_free
  · exact numericMakeNatGroup_free f memG

theorem allocMake_falls {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (made : allocMake source t p fs) : Linker.Falls p ∧ p ≠ [] := by
  obtain ⟨a, _, rfl, _⟩ := made
  cases a with
  | usizeToNat => exact toNatCallSite_falls
  | _ => simp [allocCallSiteCode, Linker.Falls, Linker.flows, Linker.flowsOne]

/-- Order predicate: `.numericAvailable` appears strictly before `.fixedWidthAvailable`,
`.floatAvailable`, and `.usizeAvailable`, and `.floatStrict` never appears. -/
def NumericBeforeUse : List ResidentLinker.Step → Prop
  | [] => False
  | .numericAvailable :: post => .numericAvailable ∉ post ∧ .floatStrict ∉ post
  | s :: rest => s ≠ .fixedWidthAvailable ∧ s ≠ .floatAvailable ∧ s ≠ .floatStrict ∧
      s ≠ .usizeAvailable ∧ NumericBeforeUse rest

/-- Order predicate: `.allocator` appears strictly before `.numericAvailable`, which
appears strictly before `.fixedWidthAvailable`, `.floatAvailable`, `.usizeAvailable`,
and `.floatStrict` never appears. -/
def AllocBeforeNumeric : List ResidentLinker.Step → Prop
  | [] => False
  | .allocator :: post => NumericBeforeUse post
  | s :: rest => s ≠ .numericAvailable ∧ s ≠ .fixedWidthAvailable ∧ s ≠ .floatAvailable ∧
      s ≠ .floatStrict ∧ s ≠ .usizeAvailable ∧ AllocBeforeNumeric rest

/-- Plan invariant for `AllocNatConv`: tracks `.allocator` → `.numericAvailable` →
`HasNames m.functions numericMakeNatGroup ∧ .floatStrict ∉ ss`. -/
def NumericAllocNamesReady (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  AllocBeforeNumeric ss ∨ NumericBeforeUse ss ∨
    (HasNames m.functions numericMakeNatGroup ∧ .floatStrict ∉ ss)

/-- Run invariant for `AllocNatConv`: tracks the closed group
`ResidentAllocator.allocateFunction g :: numericMakeNatGroup` on real modules. -/
def NumericAllocReady (ss : List ResidentLinker.Step) (m : FwModule) : Prop :=
  AllocBeforeNumeric ss ∨
    ((∃ g, Has m.functions [ResidentAllocator.allocateFunction g]) ∧ NumericBeforeUse ss) ∨
    ((∃ g, Has m.functions (ResidentAllocator.allocateFunction g :: numericMakeNatGroup)) ∧
      .floatStrict ∉ ss)

/-- Keep `AllocBeforeNumeric` abstract across `artifactFrontPolicy` (mirrors `BigNumericOrder`). -/
private structure AllocNumericOrder (policy : ResidentLinker.Policy) : Prop where
  before : AllocBeforeNumeric policy.steps.toList

private theorem closed_allocOrder (m : FwModule) (exports : Array Name) :
    AllocNumericOrder (ResidentLinker.closedApplicationAvailablePolicy m exports) := by
  constructor
  simp only [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.availableCommonSteps,
    ResidentLinker.commonSteps, Array.toList_append, Array.toList_filter]
  cases getTag : m.runtimeOperations.contains .getTag <;>
    cases shared : m.runtimeOperations.contains .isShared <;>
      simp [List.filter, ResidentLinker.closedApplicationFamilySteps, AllocBeforeNumeric, NumericBeforeUse]

private theorem numericAvailable_installs_group {m out : FwModule}
    (ok : applyStep false .numericAvailable m = .ok out) :
    Has out.functions numericMakeNatGroup := by
  unfold applyStep at ok
  dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  have hPost : Post (fun out => Has out.functions numericMakeNatGroup)
      (ResidentNumeric.internalizeAvailable m false) := by
    unfold ResidentNumeric.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    post
    intro f mem
    refine ⟨f, ?_, .refl f⟩
    apply Array.mem_append_left
    apply Array.mem_append_right
    simp only [numericMakeNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [ResidentNumeric.internalFunctions]
  exact hPost out ok'

private theorem numericBeforeUse_append {xs rest : List ResidentLinker.Step}
    (h : NumericBeforeUse (xs ++ rest)) :
    (.numericAvailable ∈ xs ∧ .floatStrict ∉ rest) ∨ NumericBeforeUse rest := by
  induction xs with
  | nil => exact .inr h
  | cons s ts ih =>
    cases s with
    | numericAvailable =>
      exact .inl ⟨by simp, fun hF => h.2 (List.mem_append_right ts hF)⟩
    | _ =>
      have hStep : _ ≠ ResidentLinker.Step.fixedWidthAvailable ∧
          _ ≠ ResidentLinker.Step.floatAvailable ∧
          _ ≠ ResidentLinker.Step.floatStrict ∧
          _ ≠ ResidentLinker.Step.usizeAvailable ∧ NumericBeforeUse (ts ++ rest) := h
      rcases ih hStep.2.2.2.2 with ⟨hIn, hNoF⟩ | hRest
      · exact .inl ⟨List.mem_cons_of_mem _ hIn, hNoF⟩
      · exact .inr hRest

private theorem allocBeforeNumeric_append {xs rest : List ResidentLinker.Step}
    (h : AllocBeforeNumeric (xs ++ rest)) :
    (.numericAvailable ∈ xs ∧ .floatStrict ∉ rest) ∨
    NumericBeforeUse rest ∨ AllocBeforeNumeric rest := by
  induction xs with
  | nil => exact .inr (.inr h)
  | cons s ts ih =>
    cases s with
    | allocator =>
      rcases numericBeforeUse_append h with hIn | hNum
      · exact .inl ⟨List.mem_cons_of_mem _ hIn.1, hIn.2⟩
      · exact .inr (.inl hNum)
    | _ =>
      have hStep : _ ≠ ResidentLinker.Step.numericAvailable ∧
          _ ≠ ResidentLinker.Step.fixedWidthAvailable ∧
          _ ≠ ResidentLinker.Step.floatAvailable ∧
          _ ≠ ResidentLinker.Step.floatStrict ∧
          _ ≠ ResidentLinker.Step.usizeAvailable ∧ AllocBeforeNumeric (ts ++ rest) := h
      rcases ih hStep.2.2.2.2.2 with ⟨hIn, hNoF⟩ | hNum | hAll
      · exact .inl ⟨List.mem_cons_of_mem _ hIn, hNoF⟩
      · exact .inr (.inl hNum)
      · exact .inr (.inr hAll)

private theorem allocBeforeNumeric_append_full {xs rest : List ResidentLinker.Step}
    (h : AllocBeforeNumeric (xs ++ rest)) :
    (.allocator ∈ xs ∧ .numericAvailable ∈ xs ∧ .floatStrict ∉ rest) ∨
    (.allocator ∈ xs ∧ NumericBeforeUse rest) ∨
    AllocBeforeNumeric rest := by
  induction xs with
  | nil => exact .inr (.inr h)
  | cons s ts ih =>
    cases s with
    | allocator =>
      rcases numericBeforeUse_append h with ⟨hNumIn, hNoF⟩ | hNumRest
      · exact .inl ⟨by simp, List.mem_cons_of_mem _ hNumIn, hNoF⟩
      · exact .inr (.inl ⟨by simp, hNumRest⟩)
    | _ =>
      have hStep : _ ≠ ResidentLinker.Step.numericAvailable ∧
          _ ≠ ResidentLinker.Step.fixedWidthAvailable ∧
          _ ≠ ResidentLinker.Step.floatAvailable ∧
          _ ≠ ResidentLinker.Step.floatStrict ∧
          _ ≠ ResidentLinker.Step.usizeAvailable ∧ AllocBeforeNumeric (ts ++ rest) := h
      rcases ih hStep.2.2.2.2.2 with ⟨hA, hN, hNoF⟩ | ⟨hA, hNum⟩ | hAll
      · exact .inl ⟨List.mem_cons_of_mem _ hA, List.mem_cons_of_mem _ hN, hNoF⟩
      · exact .inr (.inl ⟨List.mem_cons_of_mem _ hA, hNum⟩)
      · exact .inr (.inr hAll)

private theorem steps_allocReady {xs : List ResidentLinker.Step}
    (plain : ∀ s ∈ xs, isTailCallStep s = false)
    {m out : FwModule} (hMem : .allocator ∈ xs)
    (ok : applySteps false xs m = .ok out) :
    ∃ g, Has out.functions [ResidentAllocator.allocateFunction g] := by
  induction xs generalizing m with
  | nil => cases hMem
  | cons s rest ih =>
    rw [applySteps] at ok
    obtain ⟨mid, first, more⟩ := bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hInRest
    · obtain ⟨g, hIn⟩ := alloc_step_has_alloc first
      have hTrack := steps_track (W := fun _ => False) rest
        (fun t mt => ⟨plain t (List.mem_cons_of_mem _ mt), fun _ h => h.elim⟩) mid out more
      exact ⟨g, has_of_stay (has_singleton hIn)
        (fun f hf => by rw [List.mem_singleton.mp hf]; exact allocateFunction_settled g) hTrack.stay⟩
    · exact ih (fun t mt => plain t (List.mem_cons_of_mem _ mt)) hInRest more

private theorem steps_numericReady {xs : List ResidentLinker.Step}
    (plain : ∀ s ∈ xs, isTailCallStep s = false)
    {m out : FwModule} (hMem : .numericAvailable ∈ xs)
    (ok : applySteps false xs m = .ok out) :
    Has out.functions numericMakeNatGroup := by
  induction xs generalizing m with
  | nil => cases hMem
  | cons s rest ih =>
    rw [applySteps] at ok
    obtain ⟨mid, first, more⟩ := bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hInRest
    · have hMid := numericAvailable_installs_group first
      have hTrack := steps_track (W := fun _ => False) rest
        (fun t mt => ⟨plain t (List.mem_cons_of_mem _ mt), fun _ h => h.elim⟩) mid out more
      exact has_of_stay hMid numericMakeNatGroup_settled hTrack.stay
    · exact ih (fun t mt => plain t (List.mem_cons_of_mem _ mt)) hInRest more

private theorem numericAllocNamesReady_invariant : PlanInvariant NumericAllocNamesReady where
  probe h := h.imp id (fun h2 => h2.imp id fun ⟨has, noF⟩ => ⟨fun f mem => by
    obtain ⟨g, hg, hName⟩ := has f mem
    simp only [probeModule]
    exact ⟨{ g with body := [] }, Array.mem_push_of_mem _ (Array.mem_map_of_mem hg), hName⟩, noF⟩)
  step {s ss m out} plain h ok := by
    rcases h with hAlloc | hNum | ⟨hHas, hNoF⟩
    · cases s with
      | allocator => exact .inr (.inl hAlloc)
      | _ => exact .inl hAlloc.2.2.2.2.2
    · cases s with
      | numericAvailable =>
        exact .inr (.inr ⟨hasNames_of_has (numericAvailable_installs_group ok), hNum.2⟩)
      | _ => exact .inr (.inl hNum.2.2.2.2)
    · have hTrack := step_track (W := fun _ => False) plain (fun _ h => h.elim) m out ok
      exact .inr (.inr ⟨hasNames_of_names hHas hTrack.names,
        fun hF => hNoF (List.mem_cons_of_mem _ hF)⟩)
  tails {s ss m} n tail h := by
    rcases h with hAlloc | hNum | ⟨hHas, hNoF⟩
    · cases s with
      | allocator => simp [isTailCallStep] at tail
      | _ => exact .inl hAlloc.2.2.2.2.2
    · cases s with
      | numericAvailable => simp [isTailCallStep] at tail
      | _ => exact .inr (.inl hNum.2.2.2.2)
    · refine .inr (.inr ⟨fun f mem => ?_, fun hF => hNoF (List.mem_cons_of_mem _ hF)⟩)
      obtain ⟨g, hGMem, hName⟩ := hHas f mem
      obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
      have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
      have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
      unfold helperTailCalls; dsimp only
      by_cases hIdx : i < n
      · exact ⟨g, Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩, hName⟩
      · exact ⟨(TailCall.rewriteFunction g).1,
          Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩,
          (tailCall_rewriteFunction_name g).trans hName⟩
  plan {xs ss m out} plain h ok := by
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at h; exact h
    · rcases h with hAlloc | hNum | ⟨hHas, hNoF⟩
      · rcases allocBeforeNumeric_append hAlloc with ⟨hInXs, hNoF⟩ | hNumRest | hAllocRest
        · have hP := steps_numericReady (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hInXs r.steps
          exact .inr (.inr ⟨hasNames_of_has (plan_new r hP numericMakeNatGroup_real), hNoF⟩)
        · exact .inr (.inl hNumRest)
        · exact .inl hAllocRest
      · rcases numericBeforeUse_append hNum with ⟨hInXs, hNoF⟩ | hNumRest
        · have hP := steps_numericReady (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hInXs r.steps
          exact .inr (.inr ⟨hasNames_of_has (plan_new r hP numericMakeNatGroup_real), hNoF⟩)
        · exact .inr (.inl hNumRest)
      · exact .inr (.inr ⟨plan_hasNames_of_old r hHas, fun hF => hNoF (List.mem_append_right _ hF)⟩)

private theorem numericAllocReady_runInvariant : RunInvariant NumericAllocReady where
  cache {ss m out} h ok := by
    have hTrack := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
    rcases h with hAlloc | ⟨⟨g, hA⟩, hNum⟩ | ⟨⟨g, hHas⟩, hNoF⟩
    · exact .inl hAlloc.2.2.2.2.2
    · exact .inr (.inl ⟨⟨g, has_of_stay hA
        (fun f hf => by rw [List.mem_singleton.mp hf]; exact allocateFunction_settled g)
        hTrack.stay⟩, hNum.2.2.2.2⟩)
    · exact .inr (.inr ⟨⟨g, has_of_stay hHas
        (fun f hf => (numericMakeNatGroup_group g f hf).1) hTrack.stay⟩,
        fun hF => hNoF (List.mem_cons_of_mem _ hF)⟩)
  tails {s ss m} n tail h := by
    have hTailHas : ∀ {fs : List FwFunction}, (∀ f ∈ fs, Settled f) → Has m.functions fs →
        Has (helperTailCalls n m).functions fs := by
      intro fs hSet hHas f mem
      obtain ⟨g, hGMem, hSame⟩ := hHas f mem
      have hGSet := hSame.settled (hSet f mem)
      obtain ⟨i, hAt⟩ := Array.getElem?_of_mem hGMem
      have hLt := (Array.getElem?_eq_some_iff.mp hAt).1
      have hEq := (Array.getElem?_eq_some_iff.mp hAt).2
      unfold helperTailCalls; dsimp only
      by_cases hIdx : i < n
      · exact ⟨g, Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩, hSame⟩
      · exact ⟨(TailCall.rewriteFunction g).1,
          Array.mem_iff_getElem.mpr ⟨i, by simp [hLt], by rw [Array.getElem_mapIdx]; simp [hIdx, hEq]⟩,
          hSame.trans (tail_same g hGSet)⟩
    rcases h with hAlloc | ⟨⟨g, hA⟩, hNum⟩ | ⟨⟨g, hHas⟩, hNoF⟩
    · cases s with
      | allocator => simp [isTailCallStep] at tail
      | _ => exact .inl hAlloc.2.2.2.2.2
    · cases s with
      | numericAvailable => simp [isTailCallStep] at tail
      | _ => exact .inr (.inl ⟨⟨g, hTailHas
          (fun f hf => by rw [List.mem_singleton.mp hf]; exact allocateFunction_settled g) hA⟩,
          hNum.2.2.2.2⟩)
    · exact .inr (.inr ⟨⟨g, hTailHas (fun f hf => (numericMakeNatGroup_group g f hf).1) hHas⟩,
        fun hF => hNoF (List.mem_cons_of_mem _ hF)⟩)
  plan {xs ss m out} plain h ok := by
    rcases persistentPlan xs m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
    · have hNil : xs.toList = [] := by rw [Array.isEmpty_iff.mp hEmpty]
      rw [hNil, List.nil_append] at h; exact h
    · rcases h with hAlloc | ⟨⟨g, hA⟩, hNum⟩ | ⟨⟨g, hHas⟩, hNoF⟩
      · rcases allocBeforeNumeric_append_full hAlloc with ⟨hAIn, hNIn, hNoF⟩ | ⟨hAIn, hNumRest⟩ | hAllocRest
        · obtain ⟨g, hPA⟩ := steps_allocReady (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hAIn r.steps
          have hPN := steps_numericReady (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hNIn r.steps
          have hOutA := plan_new r hPA (fun f hf => by rw [List.mem_singleton.mp hf]; exact allocateFunction_real g)
          have hOutN := plan_new r hPN numericMakeNatGroup_real
          refine .inr (.inr ⟨⟨g, fun f hf => ?_⟩, hNoF⟩)
          rcases List.mem_cons.mp hf with rfl | hfN
          · exact hOutA _ (by simp)
          · exact hOutN f hfN
        · obtain ⟨g, hPA⟩ := steps_allocReady (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hAIn r.steps
          exact .inr (.inl ⟨⟨g, plan_new r hPA (fun f hf => by rw [List.mem_singleton.mp hf]; exact allocateFunction_real g)⟩, hNumRest⟩)
        · exact .inl hAllocRest
      · rcases numericBeforeUse_append hNum with ⟨hNIn, hNoF⟩ | hNumRest
        · have hOutA := plan_function r hA (allocateFunction_group g)
          have hPN := steps_numericReady (fun s ms => plain s (Array.mem_toList_iff.mp ms)) hNIn r.steps
          have hOutN := plan_new r hPN numericMakeNatGroup_real
          refine .inr (.inr ⟨⟨g, fun f hf => ?_⟩, hNoF⟩)
          rcases List.mem_cons.mp hf with rfl | hfN
          · exact hOutA _ (by simp)
          · exact hOutN f hfN
        · exact .inr (.inl ⟨⟨g, plan_function r hA (allocateFunction_group g)⟩, hNumRest⟩)
      · exact .inr (.inr ⟨⟨g, plan_function r hHas (numericMakeNatGroup_group g)⟩,
          fun hF => hNoF (List.mem_append_right _ hF)⟩)

private theorem allocNatConv_calls_makeNatural (a : AllocNatConv) :
    Calls (fun n => n = ResidentNumeric.makeNaturalName) a.helperFn.body := by
  cases a <;>
    exact calls_of_callsOnlyB (p := fun n => n == ResidentNumeric.makeNaturalName)
      (fun n hn => beq_iff_eq.mp hn) _ (by decide +kernel)

private theorem numericNames_at_use {s : ResidentLinker.Step} {ss : List ResidentLinker.Step} {m : FwModule}
    (hReady : NumericAllocNamesReady (s :: ss) m)
    (hUse : s = .fixedWidthAvailable ∨ s = .floatAvailable ∨ s = .usizeAvailable) :
    HasNames m.functions numericMakeNatGroup := by
  rcases hReady with hA | hN | ⟨hHas, _⟩
  · rcases hUse with rfl | rfl | rfl <;> simp [AllocBeforeNumeric] at hA
  · rcases hUse with rfl | rfl | rfl <;> simp [NumericBeforeUse] at hN
  · exact hHas

private theorem noFloatStrict_of_ready {ss : List ResidentLinker.Step} {m : FwModule}
    (hReady : NumericAllocNamesReady (.floatStrict :: ss) m) : False := by
  rcases hReady with hA | hN | ⟨_, hNoF⟩
  · exact hA.2.2.2.1 rfl
  · exact hN.2.2.1 rfl
  · exact hNoF (by simp)

open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize in
/-- `.usizeAvailable` installs `toNatCallSiteRewrite.body` + rooted `ResidentUSize.toNatFunction`
for `USize.toNat` (or leaves `[.call (.declaration `USize.toNat)]` untouched when absent)! -/
private theorem usizeToNat_stepAt {ss : List ResidentLinker.Step} {m out : FwModule}
    (hReady : NumericAllocNamesReady (.usizeAvailable :: ss) m)
    (ok : applyStep false .usizeAvailable m = .ok out) :
    StepAt (fun p fs => p = toNatCallSiteRewrite.body ∧
      fs = ResidentUSize.toNatFunction :: numericMakeNatGroup) (.declaration ``USize.toNat) m out := by
  have hHasNum := numericNames_at_use hReady (.inr (.inr rfl))
  have hTrack := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
  have hHasNumOut := hasNames_of_names hHasNum hTrack.names
  obtain ⟨cr, hCR, hOutFns⟩ := usize_avail_decomp ok
  set present := ResidentUSize.externalDeclarations.filter fun d =>
    m.imports.any (·.declaration? == some d)
  set callerRewrites := ResidentUSize.callSiteRewrites.filter fun rw =>
    match rw.target with
    | .declaration d => present.contains d
    | .runtime _ => false
  by_cases hPres : present.contains ``USize.toNat = true
  · have hFind : callerRewrites.find? (·.target == .declaration ``USize.toNat) = some toNatCallSiteRewrite :=
      find_two_filter_snd ofNatCallSiteRewrite toNatCallSiteRewrite _ _
        (by decide) (by simpa [toNatCallSiteRewrite] using hPres) (by decide)
    have hProbe := callSite_rewrites_probe hFind hCR
    have hKeepBody : toNatCallSiteRewrite.body.map (rewriteInstruction present) = toNatCallSiteRewrite.body :=
      usize_rewrite_preserves_flat (fun d hd => (Array.mem_filter.mp hd).1) _
        (toNatCallSite_calls.imp (fun n hn => by rw [hn]; exact usize_extName_not_in_decls ``USize.toNat) _)
    have hMemOut : ResidentUSize.toNatFunction ∈ out.functions := by
      rw [hOutFns]
      apply Array.mem_append_right
      refine Array.mem_filter.mpr ⟨usize_toNatFunction_mem_functions, ?_⟩
      exact Array.contains_iff_mem.mpr (Array.mem_map_of_mem (Array.contains_iff_mem.mp hPres))
    have hRoot : Rooted out.functions ResidentUSize.toNatFunction :=
      ⟨⟨ResidentUSize.toNatFunction, hMemOut, .refl _⟩,
       AllocNatConv.usizeToNat.helperFn_settled,
       (allocNatConv_calls_makeNatural .usizeToNat).imp (fun name hEq => by
         obtain ⟨g, hGMem, hGName⟩ := hHasNumOut ResidentNumeric.makeNaturalFunction
           (by simp [numericMakeNatGroup])
         exact ⟨g, hGMem, hGName.trans hEq.symm⟩) _,
       AllocNatConv.usizeToNat.helperFn_real.2,
       AllocNatConv.usizeToNat.helperFn_real.1⟩
    refine ⟨toNatCallSiteRewrite.body,
      .inr ⟨ResidentUSize.toNatFunction :: numericMakeNatGroup, ⟨rfl, rfl⟩,
        by simpa using hRoot, by simpa using toNatCallSite_calls⟩, ?_⟩
    intro i f hAt hCells
    obtain ⟨fn', hFn'At, hBlk⟩ := hProbe i f hAt hCells
    have hLt := (Array.getElem?_eq_some_iff.mp hFn'At).1
    refine ⟨{ fn' with body := fn'.body.map (rewriteInstruction present) }, ?_, ?_⟩
    · rw [hOutFns, Array.getElem?_append_left (by simp [hLt]), Array.getElem?_map, hFn'At]; rfl
    · intro j l hJ
      rw [List.getElem?_map, hBlk j l hJ]
      simp [rewriteInstruction, hKeepBody]
  · have hFalse : present.contains ``USize.toNat = false := Bool.eq_false_iff.mpr hPres
    have hNone : callerRewrites.find? (·.target == .declaration ``USize.toNat) = none := by
      rw [Array.find?_eq_none]
      intro rw_ hMem hEq
      have hT := eq_of_beq hEq
      have hP := (Array.mem_filter.mp hMem).2
      rw [hT] at hP
      exact hPres hP
    have hProbe := callSite_untouched_probe hNone hCR
    refine ⟨[.call (.declaration ``USize.toNat)], .inl rfl, fun i f hAt hCells => ?_⟩
    obtain ⟨fn', hFn'At, hBlk⟩ := hProbe i f hAt hCells
    have hLt := (Array.getElem?_eq_some_iff.mp hFn'At).1
    refine ⟨{ fn' with body := fn'.body.map (rewriteInstruction present) }, ?_, ?_⟩
    · rw [hOutFns, Array.getElem?_append_left (by simp [hLt]), Array.getElem?_map, hFn'At]; rfl
    · intro j l hJ
      rw [List.getElem?_map, hBlk j l hJ]
      simp only [Option.map_some, rewriteInstruction, List.map_cons, List.map_nil, hFalse,
        Bool.false_eq_true, ↓reduceIte]

private theorem allocNumericOrder_of_steps_eq {p1 p2 : ResidentLinker.Policy}
    (hEq : p1.steps = p2.steps) (h : AllocNumericOrder p2) : AllocNumericOrder p1 :=
  ⟨by rw [hEq]; exact h.before⟩

private theorem allocReady_of_order {policy : ResidentLinker.Policy} {s : FwModule}
    (h : AllocNumericOrder policy) :
    NumericAllocNamesReady policy.steps.toList s ∧ NumericAllocReady policy.steps.toList s :=
  ⟨Or.inl h.before, Or.inl h.before⟩

/-- **Complete `HelperInstalled` for ALL 3 allocating `AllocNatConv` ops across ALL 42 steps!** -/
def allocInstalled : HelperInstalled (fun t => ∃ n, t = .declaration n ∧ AllocOwn n) allocMake :=
  HelperInstalled.of_steps
    (fun _ => NumericAllocNamesReady)
    (fun _ => NumericAllocReady)
    (fun _ => numericAllocNamesReady_invariant)
    (fun _ => numericAllocReady_runInvariant)
    (fun {_ entries art _ _ _} _ _ _ =>
      allocReady_of_order (allocNumericOrder_of_steps_eq (artifactFrontPolicy_steps art entries)
        (closed_allocOrder _ _)))
    (by
      rintro source _ ⟨n, rfl, a, rfl⟩ s hNC hPlain ss m out hReady ok
      by_cases hFS : s = .floatStrict
      · subst hFS; exact (noFloatStrict_of_ready hReady).elim
      by_cases hFW : s = .fixedWidthAvailable
      · subst hFW
        cases a with
        | uint32ToNat =>
          have hHasNum := numericNames_at_use hReady (.inl rfl)
          have hTrack := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
          have hHasNumOut := hasNames_of_names hHasNum hTrack.names
          rcases fixedWidth_alloc_installs_uint32ToNat ok with hSame | ⟨hMemOut, hSlots⟩
          · exact stepAt_of_slots_same hSame
          · have hRoot : Rooted out.functions ResidentFixedWidth.uint32ToNatFunction :=
              ⟨⟨ResidentFixedWidth.uint32ToNatFunction, hMemOut, .refl _⟩,
               AllocNatConv.uint32ToNat.helperFn_settled,
               (allocNatConv_calls_makeNatural .uint32ToNat).imp (fun name hEq => by
                 obtain ⟨g, hGMem, hGName⟩ := hHasNumOut ResidentNumeric.makeNaturalFunction
                   (by simp [numericMakeNatGroup])
                 exact ⟨g, hGMem, hGName.trans hEq.symm⟩) _,
               AllocNatConv.uint32ToNat.helperFn_real.2,
               AllocNatConv.uint32ToNat.helperFn_real.1⟩
            refine ⟨[.call (.declaration ResidentFixedWidth.uint32ToNatFunction.name)],
              .inr ⟨ResidentFixedWidth.uint32ToNatFunction :: numericMakeNatGroup,
                ⟨.uint32ToNat, rfl, rfl, rfl⟩, by simpa using hRoot, by simp [Calls, CallsOne]⟩,
              fun i fn at_ cf => let ⟨g, atg, sl⟩ := hSlots i fn at_; ⟨g, atg, (sl cf).2⟩⟩
        | uint64ToNat =>
          exact stepAt_of_slots_same (fixedWidth_spares_other (by decide +kernel) ok)
        | usizeToNat =>
          exact stepAt_of_slots_same (fixedWidth_spares_other (by decide +kernel) ok)
      by_cases hFA : s = .floatAvailable
      · subst hFA
        cases a with
        | uint64ToNat =>
          have hHasNum := numericNames_at_use hReady (.inr (.inl rfl))
          have hTrack := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
          have hHasNumOut := hasNames_of_names hHasNum hTrack.names
          rcases float_alloc_installs_uint64ToNat ok with hSame | ⟨hMemOut, hSlots⟩
          · exact stepAt_of_slots_same hSame
          · have hRoot : Rooted out.functions ResidentFloat.uint64ToNatFunction :=
              ⟨⟨ResidentFloat.uint64ToNatFunction, hMemOut, .refl _⟩,
               AllocNatConv.uint64ToNat.helperFn_settled,
               (allocNatConv_calls_makeNatural .uint64ToNat).imp (fun name hEq => by
                 obtain ⟨g, hGMem, hGName⟩ := hHasNumOut ResidentNumeric.makeNaturalFunction
                   (by simp [numericMakeNatGroup])
                 exact ⟨g, hGMem, hGName.trans hEq.symm⟩) _,
               AllocNatConv.uint64ToNat.helperFn_real.2,
               AllocNatConv.uint64ToNat.helperFn_real.1⟩
            refine ⟨[.call (.declaration ResidentFloat.uint64ToNatFunction.name)],
              .inr ⟨ResidentFloat.uint64ToNatFunction :: numericMakeNatGroup,
                ⟨.uint64ToNat, rfl, rfl, rfl⟩, by simpa using hRoot, by simp [Calls, CallsOne]⟩,
              fun i fn at_ cf => let ⟨g, atg, sl⟩ := hSlots i fn at_; ⟨g, atg, (sl cf).2⟩⟩
        | uint32ToNat =>
          exact stepAt_of_extTrack (float_spares_nonFloat (by decide +kernel) .floatAvailable (.inr rfl) ok)
        | usizeToNat =>
          exact stepAt_of_extTrack (float_spares_nonFloat (by decide +kernel) .floatAvailable (.inr rfl) ok)
      by_cases hUS : s = .usizeAvailable
      · subst hUS
        cases a with
        | usizeToNat =>
          exact (usizeToNat_stepAt hReady ok).imp fun p fs ⟨hp, hfs⟩ => ⟨.usizeToNat, rfl, hp, hfs⟩
        | uint32ToNat =>
          exact stepAt_of_slots_same (usize_spares_other (by decide +kernel) ok)
        | uint64ToNat =>
          exact stepAt_of_slots_same (usize_spares_other (by decide +kernel) ok)
      exact stepAt_of_extTrack (fwn_spares_other_steps alloc_mem_all hNC hPlain hFW hFS hFA hUS ok))
    (by
      rintro source t p fs x _ ⟨a, _, _, rfl⟩ hReal hHead
      have hNum : Has x.functions numericMakeNatGroup := by
        rcases hReal with hA | ⟨_, hN⟩ | ⟨⟨g, hHas⟩, _⟩
        · exact hA.elim
        · exact hN.elim
        · exact fun u hu => hHas u (List.mem_cons_of_mem _ hu)
      intro u hu
      rcases List.mem_cons.mp hu with rfl | huG
      · exact hHead a.helperFn rfl a.helperFn (by simp)
      · exact hNum u huG)

private theorem policy_usize (art : BinaryArtifact) (entries : Array Name) :
    .usizeAvailable ∈ (Linker.artifactFrontPolicy art entries).steps := by
  simp [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy,
    ResidentLinker.availableCommonSteps, ResidentLinker.closedApplicationFamilySteps]

private theorem nonAlloc_reserved {t : CallTarget} {v : FVarId}
    (mem : v ∈ match t with
      | .declaration n => if n == ``USize.ofNat then [inlineOfNatLocal, inlineOfNatResultLocal] else []
      | .runtime _ => [])
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  cases t with
  | runtime _ => cases mem
  | declaration n =>
    dsimp only at mem
    by_cases hEq : n = ``USize.ofNat
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte] at mem
      refine ⟨.usizeAvailable, policy_usize art entries, ofNatCallSiteRewrite, ?_, rfl, ?_⟩
      · simp [callSiteRewritesForStep, callSitePolicyForStep, ResidentUSize.callSiteRewrites]
      · simpa [ofNatCallSiteRewrite] using mem
    · have hFalse : (n == ``USize.ofNat) = false := beq_false_of_ne hEq
      simp [hFalse] at mem

private theorem alloc_reserved {t : CallTarget} {v : FVarId}
    (mem : v ∈ match t with
      | .declaration n => if n == ``USize.toNat then [inlineToNatLocal, inlineToNatResultLocal] else []
      | .runtime _ => [])
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  cases t with
  | runtime _ => cases mem
  | declaration n =>
    dsimp only at mem
    by_cases hEq : n = ``USize.toNat
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte] at mem
      refine ⟨.usizeAvailable, policy_usize art entries, toNatCallSiteRewrite, ?_, rfl, ?_⟩
      · simp [callSiteRewritesForStep, callSitePolicyForStep, ResidentUSize.callSiteRewrites]
      · simpa [toNatCallSiteRewrite] using mem
    · have hFalse : (n == ``USize.toNat) = false := beq_false_of_ne hEq
      simp [hFalse] at mem

end LinkerPlacement

/-! ## 4. `Operates` for all 15 ops and exported `HelperEntry` definitions -/

section OperatesAndEntries

open FirTalos.ExecSteps FirTalos.Linking
open private externalImport_isPanicCore_eq mentionsDecl
  NonAllocNatConv.mentions_validateNatural
  validateNatural_mentions_validateCommon
  validateNatural_mentions_naturalLow
  validateNatural_mentions_naturalHigh
  eq_of_same_empty_locals
  resolved_external_of_import
  from FirTalos.Binary.FixedWidthNatContract
open private target_of_external_slot from FirTalos.Binary.ExternalImport
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead
open private makeNatural_prog from FirTalos.Binary.LinkerFixedWidthNat
open private retypeObject immediateUSizeToNat checkedUSizeToNat from Fir.Wasm.Emit.ResidentUSize
open private retypeNatural from Fir.Wasm.Emit.ResidentFloat

/-- Every live `.natural` cell represented under `MemRel true` with linked-memory view
`Mirrors start s tm` (`heapBase ≤ start`) satisfies `NaturalValidatorAdmission` —
discharged directly from `Free.numbers` via `natural_admission`! -/
private theorem canonicalNaturalHeap_of_memRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s tm : MemoryState} {am : AddrMap} {start : Nat}
    (base : heapBase ≤ start) (view : Mirrors start s tm)
    (mem : MemRel true tables h s am) : CanonicalNaturalHeap h s am := by
  intro loc cell addr n hCell hLive hMap hObj
  obtain ⟨hdr, hRead, _⟩ := mem.heap.at_live hCell hLive hMap
  exact natural_admission mem.heap mem.2 hCell hLive hMap hObj
    (Nat.le_trans base (view.above hRead))

/-! ### 4A. Shared signature, `Walk`, inline-slot, and decoded-group helpers -/

private theorem walk_trans_after {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {depth : Nat} {b' : Store Unit} {old : StructuredWasmState Unit → Prop}
    {x y z : StructuredWasmState Unit}
    (h1 : Walk n (Quiet view depth b') old x y)
    (hY : Quiet view depth b' y)
    (h2 : Walk n (Quiet view depth b') (Quiet view depth b') y z) :
    Walk n (Quiet view depth b') old x z := by
  induction h1 with
  | one step => exact .after step hY h2
  | before step hO _ ih => exact .before step hO (ih hY h2)
  | after step hNew _ ih => exact .after step hNew (ih hY h2)

private theorem walk_step_before {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {depth : Nat} {b b' : Store Unit} {s1 s2 s3 : StructuredWasmState Unit}
    (hStep : StructuredWasmStep n {} s1 s2) (hStore : s2.store = b)
    (hRest : Walk n (Quiet view depth b') (Quiet view depth b) s2 s3) :
    Walk n (Quiet view depth b') (Quiet view depth b) s1 s3 :=
  .before hStep (.inr (by rw [hStore])) hRest

private theorem walk_call_any {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b b' : Store Unit} {s : Locals} {vs' : List Value} {i N : Nat}
    {rest : Program} {frames : List StructuredWasmFrame}
    (closed : n.imports = []) (emitted : Emitted n)
    (hRun : Wasm.run N n i b s.values {} = .Success vs' b') :
    Walk n (Quiet view (Binary.Endless.callDepth frames) b')
      (Quiet view (Binary.Endless.callDepth frames) b)
      ⟨b, .running s (.call i :: rest), frames⟩
      ⟨b', .running { s with values := vs' } rest, frames⟩ := by
  obtain ⟨_, path⟩ := run_steps (s := s) (rest := []) (frames := []) emitted hRun
  generalize e :
    (⟨b', .running { s with values := vs' } [], []⟩ : StructuredWasmState Unit) = y at path
  have hSt : y.store = b' := by rw [← e]
  cases path with
  | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
  | cons first tailPath =>
    cases first with
    | atomic atom => exact atom.elim
    | importedCall imp' => rw [closed] at imp'; simp at imp'
    | enterCall none' found' =>
      have hLift := lift_path tailPath (by rw [← e]) rest frames
        (old := Quiet view (Binary.Endless.callDepth frames) b)
        (new := Quiet view (Binary.Endless.callDepth frames) b')
        (fun w hw => .inl hw) (fs := []) rfl
      rw [hSt] at hLift
      exact .before (.enterCall none' found') (.inl (by simp [Binary.Endless.callDepth])) hLift

private theorem set?_withValues {t t' : Locals} {idx : Nat} {v : Value} (vs : List Value)
    (h : t.set? idx v = some t') :
    ({ t with values := vs }).set? idx v = some { t' with values := vs } := by
  cases t with
  | mk ps ls _ =>
    simp only [Locals.set?] at h ⊢
    split at h
    · next h1 => cases h; simp [h1]
    · next h1 =>
      split at h
      · next h2 => cases h; simp [h1, h2]
      · cases h

private theorem findFVar_bounds {xs : List (FVarId × AbiKind)} {v : FVarId} {idx : Nat}
    (h : FirTalos.findFVar? xs v = some idx) : idx < xs.length := by
  induction xs generalizing idx with
  | nil => simp [FirTalos.findFVar?] at h
  | cons hd tl ih =>
    simp only [FirTalos.findFVar?] at h
    split at h
    · cases h; simp
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.succ_lt_succ (ih hj)

private theorem findFVar_ge_of_not_mem_prefix {xs ys : List (FVarId × AbiKind)} {v : FVarId} {idx : Nat}
    (hNot : ∀ e ∈ xs, e.1 ≠ v)
    (h : FirTalos.findFVar? (xs ++ ys) v = some idx) : xs.length ≤ idx := by
  induction xs generalizing idx with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    have hNe : hd.1 ≠ v := hNot hd (by simp)
    have hNeName : hd.1.name ≠ v.name := by
      rcases hd with ⟨⟨n1⟩, k1⟩; rcases v with ⟨n2⟩
      intro hEq; exact hNe (congrArg FVarId.mk hEq)
    simp only [List.cons_append, FirTalos.findFVar?, beq_iff_eq, hNeName, ↓reduceIte] at h
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Nat.succ_le_succ (ih (fun e he => hNot e (List.mem_cons_of_mem _ he)) hj)

private theorem findFVar_slot_in_extra {before linked : FwModule} {c : Linker.Code} {ρ : Nat → Nat}
    {j idx : Nat} {src g : FwFunction} {v : FVarId} {scratch : List FVarId}
    (valid : Fir.Wasm.validateModule linked = .ok ())
    (hSrcAt : before.functions[j - before.imports.size]? = some src)
    (hGMem : g ∈ linked.functions)
    (hPlaced : Linker.Placed c ρ src g)
    (hClean : LocalsApart scratch src)
    (hVIn : v ∈ scratch)
    (hFind : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) v = some idx) :
    ((Linker.table before linked c ρ).shape j).own ≤ idx ∧
    idx < ((Linker.table before linked c ρ).shape j).own + ((Linker.table before linked c ρ).shape j).extra := by
  obtain ⟨_, _, _, hFindG⟩ := Linker.find_name valid hGMem
  rw [hPlaced.name] at hFindG
  have hShape : (Linker.table before linked c ρ).shape j =
      ⟨src.params.size + src.locals.size, g.locals.size - src.locals.size⟩ := by
    simp [Linker.table, hSrcAt, hFindG]
  obtain ⟨extra, hExtra⟩ := hPlaced.locals
  have hLocLen : src.locals.size ≤ g.locals.size := by
    have hLen := congrArg List.length hExtra
    simp only [Linker.slots, List.length_append, List.length_map, Array.length_toList] at hLen
    omega
  have hTake : g.locals.toList.take src.locals.size = (g.locals.toList.take src.locals.size) := rfl
  have hSplit : g.params.toList ++ g.locals.toList =
      (g.params.toList ++ g.locals.toList.take src.locals.size) ++
      g.locals.toList.drop src.locals.size := by
    rw [List.append_assoc, List.take_append_drop]
  have hNotPref : ∀ e ∈ g.params.toList ++ g.locals.toList.take src.locals.size, e.1 ≠ v := by
    intro e he
    rcases List.mem_append.mp he with hp | hl
    · rw [hPlaced.params] at hp
      intro hEq; subst hEq
      exact hClean.1 e (Array.mem_toList_iff.mp hp) hVIn
    · obtain ⟨i, hILt, hIEq⟩ := List.mem_iff_getElem.mp hl
      simp only [List.length_take, Array.length_toList] at hILt
      have hILtSrc : i < src.locals.size := by omega
      have hILtG : i < g.locals.size := Nat.lt_of_lt_of_le hILtSrc hLocLen
      have hNameEq : (g.locals.toList[i]).1 = (src.locals.toList[i]).1 := by
        have hGet := congrArg (fun l => l[i]?) hExtra
        have hLenMap : i < (List.map (fun x : FVarId × AbiKind => (x.1, x.2.valueType)) src.locals.toList).length := by
          simp [hILtSrc]
        simp only [Linker.slots, List.getElem?_append_left hLenMap,
          List.getElem?_map, Array.getElem?_toList,
          Array.getElem?_eq_getElem hILtG, Array.getElem?_eq_getElem hILtSrc,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hGet
        exact hGet.1
      rw [List.getElem_take] at hIEq
      intro hEq
      have hMemSrc : src.locals[i] ∈ src.locals := Array.getElem_mem hILtSrc
      have hNameE : (src.locals[i]).1 = v := by
        rw [← Array.getElem_toList, ← hNameEq, hIEq, hEq]
      exact hClean.2 src.locals[i] hMemSrc (hNameE ▸ hVIn)
  have hGe := findFVar_ge_of_not_mem_prefix hNotPref (hSplit ▸ hFind)
  have hLt := findFVar_bounds hFind
  rw [hShape]
  simp only [List.length_append, List.length_take, Array.length_toList, hPlaced.params] at hGe hLt ⊢
  omega

private theorem nonAlloc_import_sig {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {art : BinaryArtifact} {k : NonAllocNatConv} {row : Fir.Wasm.Import}
    (prog : ProgramFacts mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : NonAllocTyped mod k.declName)
    (mem : row ∈ art.source.imports) (key : row.key = .external k.declName) :
    row.signature.params = (if k.hasProof then #[.tobject, .erased] else #[.tobject]) ∧
    row.signature.results.size = 1 ∧
    ∀ types, row.externalTypes? = some types → types.isPanicCore = false := by
  obtain ⟨k', hKName, d, attr, hFound, hExt, hNP, hPs, hRet⟩ := typed
  have hKEq : k' = k := by cases k <;> cases k' <;> first | rfl | exact absurd hKName (by decide)
  subst k'
  obtain ⟨d', attr', hFound', hExt', hImp⟩ := sourceExternal_of_key prog.accepted compiled mem key
  cases Option.some.inj (hFound.symm.trans hFound')
  cases hExt.symm.trans hExt'
  have hDeclName : d.name = k.declName := by
    simpa [Program.findDecl?] using Array.find?_some hFound
  have hPanic : ∀ types, row.externalTypes? = some types → types.isPanicCore = false := by
    intro types hTypes
    rw [externalImport_isPanicCore_eq hExt hImp hTypes, hDeclName]
    exact hNP
  unfold Fir.Wasm.externalImport at hImp
  dsimp only at hImp
  cases hSig : ({ params := d.params.map (·.type), result := d.type } : Fir.Wasm.ExternalTypes).signature with
  | error _ => simp [hSig, Bind.bind, Except.bind] at hImp
  | ok sig =>
    simp only [hSig, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hImp
    subst hImp
    unfold Fir.Wasm.ExternalTypes.signature at hSig
    dsimp only at hSig
    have hRkOk : ∃ rk : Array AbiKind, Fir.Wasm.resultKinds d.type = .ok rk ∧ rk.size = 1 := by
      unfold Fir.Wasm.resultKinds
      rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type (.scalar k.resultScalar) hRet]
      cases k <;> exact ⟨_, rfl, rfl⟩
    obtain ⟨rk, hRk, hRkSize⟩ := hRkOk
    cases hHP : k.hasProof with
    | true =>
      simp only [hHP, ↓reduceIte] at hPs ⊢
      obtain ⟨p0, p1, hDP, hP0, _, hP1⟩ := hPs
      rw [hDP] at hSig
      have hA0 : Fir.Wasm.abiKind? p0.type = .ok (some .tobject) :=
        Fir.Wasm.abiKind?_eq_impureType_ofExpr? p0.type .tobject hP0
      have hA1 : Fir.Wasm.abiKind? p1.type = .ok (some .erased) :=
        Fir.Wasm.abiKind?_eq_impureType_ofExpr? p1.type .erased hP1
      rw [← Array.foldlM_toList] at hSig
      have hL : (#[p0, p1].map (·.type)).toList = [p0.type, p1.type] := by rw [Array.toList_map]; rfl
      rw [hL] at hSig
      simp only [List.foldlM_cons, List.foldlM_nil, hA0, hA1, hRk,
        Bind.bind, Except.bind, pure, Except.pure, Array.push, Except.ok.injEq] at hSig
      cases hSig
      exact ⟨rfl, hRkSize, hPanic⟩
    | false =>
      simp only [hHP, Bool.false_eq_true, ↓reduceIte] at hPs ⊢
      obtain ⟨p0, hDP, hP0, _⟩ := hPs
      rw [hDP] at hSig
      have hA0 : Fir.Wasm.abiKind? p0.type = .ok (some .tobject) :=
        Fir.Wasm.abiKind?_eq_impureType_ofExpr? p0.type .tobject hP0
      rw [← Array.foldlM_toList] at hSig
      have hL : (#[p0].map (·.type)).toList = [p0.type] := by rw [Array.toList_map]; rfl
      rw [hL] at hSig
      simp only [List.foldlM_cons, List.foldlM_nil, hA0, hRk,
        Bind.bind, Except.bind, pure, Except.pure, Array.push, Except.ok.injEq] at hSig
      cases hSig
      exact ⟨rfl, hRkSize, hPanic⟩

private theorem alloc_import_sig {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {art : BinaryArtifact} {a : AllocNatConv} {row : Fir.Wasm.Import}
    (prog : ProgramFacts mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : AllocTyped mod a.declName)
    (mem : row ∈ art.source.imports) (key : row.key = .external a.declName) :
    row.signature.params = #[allocParamAbiKind a] ∧
    row.signature.results = #[.tobject] ∧
    ∀ types, row.externalTypes? = some types → types.isPanicCore = false := by
  obtain ⟨a', hAName, d, attr, p0, hFound, hExt, hNP, hPs, hP0, hRet⟩ := typed
  have hAEq : a' = a := by cases a <;> cases a' <;> first | rfl | exact absurd hAName (by decide)
  subst a'
  obtain ⟨d', attr', hFound', hExt', hImp⟩ := sourceExternal_of_key prog.accepted compiled mem key
  cases Option.some.inj (hFound.symm.trans hFound')
  cases hExt.symm.trans hExt'
  have hDeclName : d.name = a.declName := by
    simpa [Program.findDecl?] using Array.find?_some hFound
  have hPanic : ∀ types, row.externalTypes? = some types → types.isPanicCore = false := by
    intro types hTypes
    rw [externalImport_isPanicCore_eq hExt hImp hTypes, hDeclName]
    exact hNP
  unfold Fir.Wasm.externalImport at hImp
  dsimp only at hImp
  cases hSig : ({ params := d.params.map (·.type), result := d.type } : Fir.Wasm.ExternalTypes).signature with
  | error _ => simp [hSig, Bind.bind, Except.bind] at hImp
  | ok sig =>
    simp only [hSig, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hImp
    subst hImp
    unfold Fir.Wasm.ExternalTypes.signature at hSig
    dsimp only at hSig
    rw [hPs, ← Array.foldlM_toList] at hSig
    have hL : (#[p0].map (·.type)).toList = [p0.type] := by rw [Array.toList_map]; rfl
    rw [hL] at hSig
    have hP0Abi : Fir.Wasm.abiKind? p0.type = .ok (some (allocParamAbiKind a)) := by
      rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? p0.type (.scalar (allocParamScalar a)) hP0]
      cases a <;> rfl
    have hRetAbi : Fir.Wasm.resultKinds d.type = .ok #[.tobject] := by
      unfold Fir.Wasm.resultKinds
      rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type .tobject hRet]; rfl
    simp only [List.foldlM_cons, List.foldlM_nil, hP0Abi, hRetAbi,
      Bind.bind, Except.bind, pure, Except.pure, Array.push, Except.ok.injEq] at hSig
    cases hSig
    exact ⟨rfl, rfl, hPanic⟩

/-- Build `BigNumericNatHelpers art.linked (translated art.linked rows) {}` directly
from `moved` for `k.helperFn :: bigNumericNatGroup` and `k.helperFn` surviving in `art.linked`. -/
private theorem bigNumericHelpers_of_moved {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {ρ : Nat → Nat}
    (d : Decoded linked bytes rows decoded) (k : NonAllocNatConv)
    (moved : ∀ u ∈ k.helperFn :: bigNumericNatGroup,
      (∃ h ∈ linked.functions, h.name = u.name) → ∃ h ∈ linked.functions, Moved ρ u h)
    {actual : FwFunction} (hActMem : actual ∈ linked.functions) (hActSame : Same k.helperFn actual) :
    Nonempty (BigNumericNatHelpers (host := Unit) linked (translated linked rows) {}) := by
  have sameOfThere : ∀ u ∈ bigNumericNatGroup,
      (∃ h ∈ linked.functions, h.name = u.name) → ∃ h ∈ linked.functions, Same u h := by
    intro u hu hThere
    obtain ⟨h, hMem, hMov⟩ := moved u (List.mem_cons_of_mem _ hu) hThere
    exact ⟨h, hMem, moved_same_of_still hMov (bigNumericNatGroup_still u hu)⟩
  have hVnThere : ∃ g ∈ linked.functions, g.name = ResidentBigNumeric.validateNaturalName :=
    mem_functions_of_mentionsDecl d hActMem (by rw [hActSame.body]; exact NonAllocNatConv.mentions_validateNatural k)
  obtain ⟨vnFn, hVnMem, hVnSame⟩ := sameOfThere ResidentBigNumeric.validateNaturalFunction
    (by simp [bigNumericNatGroup]) hVnThere
  have hComThere := mem_functions_of_mentionsDecl d hVnMem
    (by rw [hVnSame.body]; exact validateNatural_mentions_validateCommon)
  have hLowThere := mem_functions_of_mentionsDecl d hVnMem
    (by rw [hVnSame.body]; exact validateNatural_mentions_naturalLow)
  have hHighThere := mem_functions_of_mentionsDecl d hVnMem
    (by rw [hVnSame.body]; exact validateNatural_mentions_naturalHigh)
  have hHas : Has linked.functions bigNumericNatGroup := by
    intro f mem
    simp only [bigNumericNatGroup, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact sameOfThere _ (by simp [bigNumericNatGroup]) hComThere
    · exact ⟨vnFn, hVnMem, hVnSame⟩
    · exact sameOfThere _ (by simp [bigNumericNatGroup]) hLowThere
    · exact sameOfThere _ (by simp [bigNumericNatGroup]) hHighThere
  exact exists_bigNumericNatHelpers_of_decoded d hHas

/-- Adapt `k.helperFn` from `Same k.helperFn actual` (fixed-width via empty terminal,
`USize` via empty locals). -/
private theorem adapt_nonAlloc_helper {linked : FwModule} (k : NonAllocNatConv)
    {actual : FwFunction} {adapted : Wasm.Function}
    (sameFn : Same k.helperFn actual) (adaptAct : FirTalos.function linked actual = .ok adapted) :
    FirTalos.function linked k.helperFn = .ok adapted := by
  cases hFW : k.isFixedWidth with
  | true =>
    have hTerm := k.helperFn_terminal_fixedWidth hFW
    refine function_of_same sameFn adaptAct ?_
    have hT1 : FirTalos.functionTerminal linked k.helperFn = [] := by
      cases hChk : Fir.Wasm.checkInstructions
          { module := linked, function := k.helperFn,
            locals := (k.helperFn.params ++ k.helperFn.locals).toList } (some []) k.helperFn.body with
      | error _ => unfold FirTalos.functionTerminal; dsimp only; rw [hChk]
      | ok flow => exact (Linker.functionTerminal_eq ⟨flow, hChk⟩).trans hTerm
    have hT2 : FirTalos.functionTerminal linked actual = [] := by
      cases hChk : Fir.Wasm.checkInstructions
          { module := linked, function := actual,
            locals := (actual.params ++ actual.locals).toList } (some []) actual.body with
      | error _ => unfold FirTalos.functionTerminal; dsimp only; rw [hChk]
      | ok flow => exact (Linker.functionTerminal_eq ⟨flow, hChk⟩).trans (by rw [sameFn.body]; exact hTerm)
    rw [hT1, hT2]
  | false =>
    have hEmptyLoc : k.helperFn.locals = #[] := by cases k <;> rfl
    have hEq : actual = k.helperFn := eq_of_same_empty_locals hEmptyLoc sameFn
    rwa [← hEq]

/-- Every `TypedCall` on a `NonAllocNatConv` at a linked-memory heap agrees between
`canonicalNatTarget` and `typedTarget mod tables (host mod)` (no extra canonicality
premise — `CanonicalNaturalHeap` comes directly from `Free.numbers` via `natural_admission`)! -/
private theorem nonAlloc_agreesOn {host : Spec.Module → TargetOracle}
    (hHostEq : ∀ m (k : NonAllocNatConv) args s w, (m.metaOf k.declName).publicIO = false →
      host m k.declName args s w = scalarExternalTarget m k.declName args s w)
    {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {k : NonAllocNatConv} {start : Nat} {s tm : MemoryState}
    (base : heapBase ≤ start) (view : Mirrors start s tm)
    (prog : ProgramFacts mod entry) (typed : NonAllocTyped mod k.declName) :
    AgreesOn (canonicalNatTarget mod tables (scalarExternalTarget mod))
      (typedTarget mod tables (host mod)) k.declName s := by
  intro args w
  by_cases hT : TypedCall mod tables k.declName args s
  · left
    obtain ⟨q, h, am, hEq, wf, _, live, mem, vals⟩ := id hT
    have hCan : CanonicalNatCall mod tables k.declName args s :=
      ⟨q, h, am, hEq, wf, live, mem, canonicalNaturalHeap_of_memRel base view mem, vals⟩
    simp only [typedTarget, canonicalNatTarget, hT, hCan, ↓reduceIte]
    exact hHostEq mod k args s w (typed.priv prog)
  · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, hT, ↓reduceIte]⟩

/-! ### 4B. Inline `USize.ofNat` call-site decoding and `Operation` -/

/-- Exact Wasm program emitted for `ResidentUSize.ofNatCallSiteRewrite.body`. -/
def usizeOfNatInlineProgram (valIdx resIdx helperIdx : Nat) : Wasm.Program := [
  .localSet valIdx,
  .localGet valIdx,
  .const 1,
  .and,
  .iff 0 0
    [.localGet valIdx, .const 1, .shrU, .extendUI32, .wrapI64, .localSet resIdx]
    [.localGet valIdx, .call helperIdx, .localSet resIdx],
  .localGet resIdx]

private theorem decode_ofNatCallSite {sm : FwModule} {fn : FwFunction} {labels : FirTalos.LabelContext}
    {ρ : Nat → Nat} {q : Wasm.Program}
    (hOk : FirTalos.instructions sm fn labels (Linker.regl ρ ofNatCallSiteRewrite.body) = .ok q) :
    ∃ valIdx resIdx helperIdx,
      FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineOfNatLocal = some valIdx ∧
      FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineOfNatResultLocal = some resIdx ∧
      FirTalos.callIndex? sm (.declaration ResidentUSize.ofNatFunction.name) = some helperIdx ∧
      q = usizeOfNatInlineProgram valIdx resIdx helperIdx := by
  have hRegl : Linker.regl ρ ofNatCallSiteRewrite.body = ofNatCallSiteRewrite.body := by
    simp [ofNatCallSiteRewrite, Linker.regl, Linker.reglOne]
  rw [hRegl] at hOk
  simp only [ofNatCallSiteRewrite, FirTalos.instructions, FirTalos.instruction,
    Bind.bind, Except.bind, pure, Except.pure] at hOk
  cases hV : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineOfNatLocal with
  | none => simp [hV] at hOk
  | some valIdx =>
    simp only [hV] at hOk
    cases hR : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineOfNatResultLocal with
    | none => simp [hR] at hOk
    | some resIdx =>
      simp only [hR] at hOk
      cases hC : FirTalos.callIndex? sm (.declaration (ResidentUSize.externalName `USize.ofNat)) with
      | none => simp [hC] at hOk
      | some helperIdx =>
        simp only [hC, Except.ok.injEq] at hOk
        cases hOk
        exact ⟨valIdx, resIdx, helperIdx, rfl, rfl, hC, rfl⟩

/-- `Operation` for inline `ResidentUSize.ofNatCallSiteRewrite` against `canonicalNatTarget`,
using caller scratch locals `valIdx, resIdx ∈ [z.own, z.own + z.extra)` and cold helper `helperIdx`. -/
private theorem operation_usizeOfNat_inline
    {V : Type} {mod : Spec.Module} {tables : ClosureTables}
    {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k helperIdx valIdx resIdx start g : Nat}
    {imp : ImportDecl} {op : ExternalOperation} {resKind : AbiKind}
    {sm : FwModule} {targetFn : Wasm.Function}
    (H : BigNumericNatHelpers (host := Unit) sm n {})
    (store : ScalarStore (canonicalNatTarget mod tables (scalarExternalTarget mod)) start g R ends)
    (closed : n.imports = []) (emitted : Emitted n)
    (imported : m.imports[k]? = some imp)
    (hostAt : env.funcs[k]? = some (externalFn op resKind))
    (opName : op.name = ``USize.ofNat)
    (opParams : op.signature.params = #[.tobject])
    (impParams : imp.params.length = 1)
    (impResults : imp.results.length = 1)
    (ordinary : op.isPanicCore = false)
    (adapted : FirTalos.function sm ResidentUSize.ofNatFunction = .ok targetFn)
    (notImport : n.imports[helperIdx]? = none)
    (found : n.funcs[helperIdx - n.imports.length]? = some targetFn)
    (hValGe : z.own ≤ valIdx) (hValLt : valIdx < z.own + z.extra)
    (hResGe : z.own ≤ resIdx) (hResLt : resIdx < z.own + z.extra) :
    Operation m n env R view full ends z k (usizeOfNatInlineProgram valIdx resIdx helperIdx) where
  returns {a a' b s s' t fuel} rel more done := by
    have hRet := execOne_host imported hostAt done
    obtain ⟨vs, hInv, rfl⟩ := hRet
    have hInvOrig := hInv
    have hPin := store.pinned rel
    have hMem := store.memory rel
    simp only [externalFn, externalStep] at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList
        (s.values.take imp.params.length).reverse with
    | error _ => simp [hDec, trap] at hInv
    | ok lanes =>
      rw [hDec] at hInv
      simp only [ConcreteExternalImpl.invoke] at hInv
      cases hCall : a.host.externals.call
          (concreteExternalRequest op resKind lanes.toArray) a.host.runtime with
      | error _ => simp [hCall, trap] at hInv
      | ok resp =>
        rw [hCall] at hInv
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hInv
        split at hInv
        · simp only [HostResult.Return.injEq] at hInv
          obtain ⟨rfl, rfl⟩ := hInv
          have hLive := canonicalNatTarget_of_return hPin ordinary hDec hInvOrig
          obtain ⟨q, h, am, hQName, hQWF, hLiveArgs, hMemRel, hCanonH, hVals⟩ := hLive
          have hBaseCall := call_of_canonicalNat (by rwa [← hPin])
          have hTargetOk : ∃ v obs, v.toLaneValue = resp.value ∧
              scalarExternalTarget mod op.name
                (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap a.host.runtime.world =
                .ok v resp.heap resp.world obs := by
            simp only [hostedServices, concreteExternalRequest, ordinary,
              Bool.false_eq_true, ↓reduceIte, ExternalOracleReply] at hBaseCall
            cases hT : scalarExternalTarget mod op.name
                (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap a.host.runtime.world with
            | ok v hp wd obs =>
              rw [hT] at hBaseCall
              simp only [Except.ok.injEq] at hBaseCall
              rw [← hBaseCall]
              exact ⟨v, obs, rfl, rfl⟩
            | refuse _ | exhausted _ | panic _ => rw [hT] at hBaseCall; cases hBaseCall
          obtain ⟨resVal, obs, hResLane, hT⟩ := hTargetOk
          rw [opName] at hT
          cases hValsS : s.values with
          | nil =>
            rw [opParams, hValsS] at hDec
            simp [decodePhysicalLanes] at hDec
          | cons v0 tail =>
            have hTake : (v0 :: tail).take imp.params.length = [v0] := by rw [impParams]; rfl
            have hDrop : (v0 :: tail).drop imp.params.length = tail := by rw [impParams]; rfl
            rw [opParams, hValsS, hTake, List.reverse_singleton] at hDec
            cases v0 with
            | i32 w32 =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              have hLanesLen : (#[.word32 (Word32.ofUInt32 w32)].map ConcreteValue.ofLaneValue : Array ConcreteValue).size =
                  if NonAllocNatConv.usizeOfNat.hasProof then 2 else 1 := by
                simp [NonAllocNatConv.hasProof]
              obtain ⟨hHeapEq, hWorldEq, hObsNone, word, nVal, hArgsShape, hReadN,
                  ⟨dDecl, hDeclFind, p0, hP0At, hP0Ns⟩, hPhysVal⟩ :=
                NonAllocNatConv.usizeOfNat.scalarTarget_ok hLanesLen
                  (by simpa [NonAllocNatConv.declName] using hT)
              rw [hResLane] at hPhysVal
              simp only [NonAllocNatConv.hasProof, Bool.false_eq_true, ↓reduceIte,
                List.map_toArray, List.map_cons, List.map_nil, Array.mk.injEq,
                List.cons.injEq, and_true, ConcreteValue.ofLaneValue,
                ConcreteValue.word32.injEq] at hArgsShape
              have hW32 : w32 = UInt32.ofNat word.value := by
                rw [← hArgsShape]; exact UInt32.ofNat_toNat.symm
              have hQ0Lt : 0 < q.args.size := by
                have := hVals.1; simp at this; omega
              have hArg0Rel : SpecValueRel am (.word32 word) (q.args[0]'hQ0Lt) := by
                have hAt0 := hVals.2 0 (by simp) hQ0Lt
                simpa [ConcreteValue.ofLaneValue, hArgsShape] using hAt0
              have hArg0NotScalar : ∀ sv, (q.args[0]'hQ0Lt) ≠ .scalar sv := by
                obtain ⟨_, d', hFind', _, hParamsEq, _, _, _, env', hBound⟩ := hQWF
                rw [← hQName, opName] at hFind'
                cases hDeclFind.symm.trans hFind'
                have hP0Q : q.params[0]? = some p0 := by rw [hParamsEq]; exact hP0At
                have hMemPair : (p0, q.args[0]'hQ0Lt) ∈ q.params.toList.zip q.args.toList := by
                  cases h1 : q.params.toList with
                  | nil =>
                    have : q.params.toList[0]? = some p0 := by rw [Array.getElem?_toList]; exact hP0Q
                    simp [h1] at this
                  | cons p0' ps' =>
                    cases h2 : q.args.toList with
                    | nil =>
                      have : q.args.toList.length = q.args.size := Array.length_toList
                      rw [h2] at this; simp at this; omega
                    | cons a0' as' =>
                      have hp : p0' = p0 := by
                        have : q.params.toList[0]? = some p0 := by rw [Array.getElem?_toList]; exact hP0Q
                        simp [h1] at this; exact this
                      have ha : a0' = q.args[0]'hQ0Lt := by
                        have : q.args.toList[0]? = some (q.args[0]'hQ0Lt) := by
                          rw [Array.getElem?_toList, Array.getElem?_eq_getElem hQ0Lt]
                        rw [h2] at this; exact Option.some.inj this
                      subst hp ha; simp
                obtain ⟨t0, w0, hTy0, hChk0⟩ := (Spec.RC.bindParams_typed hBound).2 (p0, q.args[0]'hQ0Lt) hMemPair
                exact checked_word (fun u hu => hP0Ns u (hu ▸ hTy0)) hChk0
              have hLive0 : LiveValue h (q.args[0]'hQ0Lt) := LiveArgs.value hLiveArgs (Array.getElem_mem hQ0Lt)
              obtain ⟨tm, hResMem, hMir⟩ := hMem.memory
              have hNatRel : NatWordRel tm w32 nVal := by
                rw [hW32]
                exact natWordRel_of_specValueRel_mirror hMir hMemRel hCanonH hArg0Rel hArg0NotScalar hLive0 hReadN
              have hTVals : t.values = .i32 w32 :: tail := by
                rw [more.values, hValsS]
              obtain ⟨t1, hSetVal, hGetVal1, _, hMore1⟩ :=
                more.setExtra (idx := valIdx) (v := .i32 w32) hValGe hValLt
              obtain ⟨t2, hSetRes, hGetRes2, _, hMore2⟩ :=
                hMore1.setExtra (idx := resIdx) (v := .i32 (UInt32.ofNat nVal)) hResGe hResLt
              have hGetVal1' (vs : List Value) :
                  ({ t1 with values := vs }).get valIdx = some (.i32 w32) := by
                simpa [Locals.get] using hGetVal1
              have hSetResPush :
                  ({ t1 with values := .i32 (UInt32.ofNat nVal) :: tail }).set? resIdx
                    (.i32 (UInt32.ofNat nVal)) =
                    some { t2 with values := .i32 (UInt32.ofNat nVal) :: tail } :=
                set?_withValues (.i32 (UInt32.ofNat nVal) :: tail) hSetRes
              have hGetRes2' (vs : List Value) :
                  ({ t2 with values := vs }).get resIdx = some (.i32 (UInt32.ofNat nVal)) := by
                simpa [Locals.get] using hGetRes2
              have hHidden : hostedServices.observe
                  (canonicalNatTarget mod tables (scalarExternalTarget mod))
                  ((concreteExternalRequest op resKind #[.word32 (Word32.ofUInt32 w32)]).event
                    a.host.runtime.heap a.host.runtime.world resp.value resp.world) = none := by
                apply canonicalNat_observe_none
                simp only [hostedServices, concreteExternalRequest, ConcreteExternalRequest.event,
                  ordinary, Bool.false_eq_true, ↓reduceIte, opName]
                have hT' : scalarExternalTarget mod ``USize.ofNat
                    (#[.word32 (Word32.ofUInt32 w32)].map ConcreteValue.ofLaneValue)
                    a.host.runtime.heap a.host.runtime.world =
                    .ok resVal resp.heap resp.world obs := by simpa using hT
                rw [hT', hObsNone]
              refine .inl ⟨b, { t2 with values := .i32 (UInt32.ofNat nVal) :: tail },
                store.response rel hHeapEq hWorldEq hHidden, ?_, ?_⟩
              · rw [impResults, List.take_one, List.head?_cons, Option.toList_some, hPhysVal, hDrop]
                exact hMore2.withValues (.i32 (UInt32.ofNat nVal) :: tail)
              · intro rest frames
                have hStepSetVal :
                    execOne 1 n b t (.localSet valIdx) {} =
                      .Fallthrough b { t1 with values := tail } := by
                  rw [execOne.eq_def]; dsimp only; rw [hTVals]; dsimp only; rw [hSetVal]
                have hStepGetVal (vs : List Value) :
                    execOne 1 n b { t1 with values := vs } (.localGet valIdx) {} =
                      .Fallthrough b { t1 with values := .i32 w32 :: vs } := by
                  rw [execOne.eq_def]; dsimp only; rw [hGetVal1']
                have hStepConst (c : UInt32) (vs : List Value) :
                    execOne 1 n b { t1 with values := vs } (.const c) {} =
                      .Fallthrough b { t1 with values := .i32 c :: vs } := by
                  rw [execOne.eq_def]
                have hStepAnd (c1 c2 : UInt32) (vs : List Value) :
                    execOne 1 n b { t1 with values := .i32 c1 :: .i32 c2 :: vs } .and {} =
                      .Fallthrough b { t1 with values := .i32 (c1 &&& c2) :: vs } := by
                  rw [execOne.eq_def]
                have hStepSetRes :
                    execOne 1 n b { t1 with values := .i32 (UInt32.ofNat nVal) :: tail } (.localSet resIdx) {} =
                      .Fallthrough b { t2 with values := tail } := by
                  rw [execOne.eq_def]; dsimp only; rw [hSetResPush]
                have hStepGetRes :
                    execOne 1 n b { t2 with values := tail } (.localGet resIdx) {} =
                      .Fallthrough b { t2 with values := .i32 (UInt32.ofNat nVal) :: tail } := by
                  rw [execOne.eq_def]; dsimp only; rw [hGetRes2']
                have hAfterIf :
                    Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                      (Quiet view (Binary.Endless.callDepth frames) b)
                      ⟨b, .running { t2 with values := tail } [],
                        .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                      ⟨b, .running { t2 with values := .i32 (UInt32.ofNat nVal) :: tail } rest, frames⟩ :=
                  walk_step_before .leaveLabel rfl (.one (.atomic (by trivial) hStepGetRes))
                simp only [usizeOfNatInlineProgram, List.cons_append, List.nil_append]
                apply walk_step_before (.atomic (by trivial) hStepSetVal) rfl
                apply walk_step_before (.atomic (by trivial) (hStepGetVal tail)) rfl
                apply walk_step_before (.atomic (by trivial) (hStepConst 1 _)) rfl
                apply walk_step_before (.atomic (by trivial) (hStepAnd 1 _ tail)) rfl
                cases hNatRel with
                | immediate _ hBnd =>
                  have hOdd := encodeImmediate_and_one nVal hBnd
                  rw [hOdd]
                  apply walk_step_before (.enterIffThen (by decide)) rfl
                  simp only [List.drop_zero]
                  apply walk_step_before (.atomic (by trivial) (hStepGetVal tail)) rfl
                  apply walk_step_before (.atomic (by trivial) (hStepConst 1 _)) rfl
                  have hShr : execOne 1 n b
                      { t1 with values := .i32 1 :: .i32 (UInt32.ofNat (Word32.encodeImmediate nVal hBnd).value) :: tail }
                      .shrU {} =
                      .Fallthrough b { t1 with values := .i32 (UInt32.ofNat nVal) :: tail } := by
                    rw [execOne.eq_def]; dsimp only
                    rw [show (1 % 32 : UInt32) = 1 from rfl, encodeImmediate_shr_one nVal hBnd]
                  apply walk_step_before (.atomic (by trivial) hShr) rfl
                  have hExt : execOne 1 n b { t1 with values := .i32 (UInt32.ofNat nVal) :: tail }
                      .extendUI32 {} =
                      .Fallthrough b { t1 with values := .i64 (UInt64.ofNat (UInt32.ofNat nVal).toNat) :: tail } := by
                    rw [execOne.eq_def]
                  apply walk_step_before (.atomic (by trivial) hExt) rfl
                  have hWrap : UInt32.ofNat ((UInt64.ofNat (UInt32.ofNat nVal).toNat).toNat % 2 ^ 32) =
                      UInt32.ofNat nVal := by
                    apply UInt32.toNat_inj.mp
                    rw [UInt32.toNat_ofNat',
                      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (UInt32.ofNat nVal).toNat_lt (by decide))]
                    have hLt := (UInt32.ofNat nVal).toNat_lt
                    change ((UInt32.ofNat nVal).toNat % 4294967296) % 4294967296 = (UInt32.ofNat nVal).toNat
                    omega
                  have hWrp : execOne 1 n b
                      { t1 with values := .i64 (UInt64.ofNat (UInt32.ofNat nVal).toNat) :: tail }
                      .wrapI64 {} =
                      .Fallthrough b { t1 with values := .i32 (UInt32.ofNat nVal) :: tail } := by
                    rw [execOne.eq_def]; dsimp only; rw [hWrap]
                  apply walk_step_before (.atomic (by trivial) hWrp) rfl
                  apply walk_step_before (.atomic (by trivial) hStepSetRes) rfl
                  exact hAfterIf
                | heap addr _ hdr adm =>
                  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts tm addr hdr adm.headerRead
                  have hEven : (1 : UInt32) &&& UInt32.ofNat addr.value = 0 :=
                    FirTalos.Concrete.ResidentBigNumeric.heapWord_selected addr hFacts.1
                  rw [hEven]
                  apply walk_step_before .enterIffElse rfl
                  simp only [List.drop_zero]
                  apply walk_step_before (.atomic (by trivial) (hStepGetVal tail)) rfl
                  have hTerm := terminatesWith_usizeOfNatKind (kind := .plain) (tail := tail)
                    H adapted notImport found hResMem (.heap addr nVal hdr adm)
                  obtain ⟨N, hN⟩ := hTerm
                  obtain ⟨outVs, rb, hRunOk, rfl, hOutEq⟩ := hN N (Nat.le_refl _)
                  simp only [FirTalos.Concrete.ResidentUSize.callArguments, List.cons_append,
                    List.nil_append] at hRunOk
                  rw [hOutEq] at hRunOk
                  have hCallWalk := walk_call_any (view := view)
                    (s := { t1 with values := .i32 (UInt32.ofNat addr.value) :: tail })
                    (rest := [.localSet resIdx])
                    (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                    closed emitted hRunOk
                  refine walk_trans_after hCallWalk (.inr rfl) ?_
                  apply walk_step_before (.atomic (by trivial) hStepSetRes) rfl
                  exact hAfterIf
            | _ =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                Bind.bind, Except.bind] at hDec
              cases hDec
        · simp [trap] at hInv
  traps {a a' b s t fuel msg} rel _ done ends' := by
    have hExh : HostedExhausted a' := store.exhausted a' ends'
    have hInv := execOne_host_trap imported hostAt done
    have hPin := store.pinned rel
    simp only [externalFn, externalStep] at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList
        (s.values.take imp.params.length).reverse with
    | error e =>
      simp only [hDec, trap, Wasm.HostResult.Trap.injEq] at hInv
      obtain ⟨rfl, _⟩ := hInv
      have hNR := decodePhysicalLanes_error_not_runtime hDec
      rcases hExh with ⟨req, hEq⟩ | ⟨w, hEq⟩
      · exact (hNR _ (Option.some.inj hEq)).elim
      · exact (hNR _ (Option.some.inj hEq)).elim
    | ok lanes =>
      rw [hDec] at hInv
      simp only [ConcreteExternalImpl.invoke] at hInv
      cases hCall : a.host.externals.call
          (concreteExternalRequest op resKind lanes.toArray) a.host.runtime with
      | error e =>
        simp only [hCall, trap] at hInv
        obtain ⟨rfl, _⟩ := Wasm.HostResult.Trap.inj hInv
        rw [hPin] at hCall
        simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
          ↓reduceIte, ExternalOracleReply, canonicalNatTarget] at hCall
        by_cases hPass : CanonicalNatCall mod tables op.name
            (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap
        · simp only [hPass, ↓reduceIte] at hCall
          cases hT : scalarExternalTarget mod op.name
              (lanes.toArray.map ConcreteValue.ofLaneValue)
              a.host.runtime.heap a.host.runtime.world with
          | ok _ _ _ _ => rw [hT] at hCall; cases hCall
          | refuse _ | panic _ =>
            rw [hT] at hCall; cases hCall
            simp [HostedExhausted, ConcreteError.toTrap] at hExh
          | exhausted _ =>
            rw [opName] at hT
            unfold scalarExternalTarget withPublicHost at hT
            split at hT
            · simp at hT
            · unfold leafHost at hT
              cases hFind : mod.program.findDecl? ``USize.ofNat with
              | none => simp [hFind] at hT
              | some d =>
                simp only [hFind] at hT
                split at hT
                · cases hXs : contentsAt a.host.runtime.heap d.params
                      (lanes.toArray.map ConcreteValue.ofLaneValue) with
                  | none => rw [hXs] at hT; simp at hT
                  | some xs =>
                    simp only [hXs, Option.bind_some] at hT
                    cases hTab : scalarTable ``USize.ofNat xs with
                    | none => rw [hTab] at hT; simp at hT
                    | some c' =>
                      simp only [hTab] at hT
                      split at hT
                      · obtain ⟨_, rfl⟩ := NonAllocNatConv.usizeOfNat.returns_scalar xs c' hTab
                        simp [answer] at hT
                      · simp at hT
                · simp at hT
        · simp only [hPass, ↓reduceIte] at hCall; cases hCall
          simp [HostedExhausted, ConcreteError.toTrap] at hExh
      | ok resp =>
        rw [hCall] at hInv
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hInv
        split at hInv
        · simp at hInv
        · simp only [trap] at hInv
          obtain ⟨rfl, _⟩ := Wasm.HostResult.Trap.inj hInv
          simp [HostedExhausted] at hExh

/-- **Complete `Operates` for ALL 12 `NonAllocNatConv` ops (11 single-call + inline `USize.ofNat`)**
targeting `tableHost` with **ZERO extra premises**! -/
theorem nonAllocOperates :
    Operates tableHost (fun m t => ∃ n, t = .declaration n ∧ NonAllocTyped m n)
      nonAllocMake (fun t => match t with
        | .declaration n => if n == ``USize.ofNat then [inlineOfNatLocal, inlineOfNatResultLocal] else []
        | .runtime _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  have key : row.key = .external nm := by
    have eq' : targetOf art.source row = .declaration nm := eq
    unfold targetOf at eq'
    split at eq'
    · next h => cases eq'; exact h
    · cases eq'
  have teq : t = .declaration nm := eq
  rw [teq] at made
  obtain ⟨k, hDeclEq, hCallCode, rfl⟩ := made
  cases CallTarget.declaration.inj hDeclEq
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  have hSig := nonAlloc_import_sig site.program site.compiled typed (Array.mem_of_getElem? srcAt) key
  obtain ⟨op, resKind, hostAt, hOpName, hOpParams, hImpRes, hOrd⟩ :=
    resolved_external_of_import k site.resolved orig at_ key hSig.1 hSig.2.1 hSig.2.2
  refine mode.lift at_ hostAt ?_
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have hEmitted : Emitted n := translated_emitted site.bytes
  have hAgrees : ∀ {a b}, R a b →
      AgreesOn (canonicalNatTarget mod tables (scalarExternalTarget mod))
        (typedTarget mod tables (tableHost mod)) op.name a.host.runtime.heap := by
    intro a b rel
    obtain ⟨_, _, hMir⟩ := (store.reading.store rel).memory
    rw [hOpName]
    exact nonAlloc_agreesOn (fun _ k args s w io => host_same_nonAlloc k io args s w)
      store.allocating.startBase hMir site.program typed
  cases hIsUSize : (k == .usizeOfNat) with
  | false =>
    have hSingle : c (.declaration k.declName) = [.call (.declaration k.helperFn.name)] := by
      cases k <;> simp at hIsUSize <;> simpa [nonAllocCallSiteCode] using hCallCode
    obtain ⟨idx, rfl, hIdx⟩ :=
      compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hSingle
    obtain ⟨actual, adapted, atIdx, hActMem, hActName, hAdaptAct, hFuncAt⟩ :=
      decoded_func_of_callIndex site.bytes hIdx
    obtain ⟨_, hThere, hMov⟩ := moved k.helperFn (by simp) ⟨actual, hActMem, hActName⟩
    obtain ⟨_, atIdx', hSame⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed
      hThere (moved_same_of_still hMov k.helperFn_still) hIdx
    cases Option.some.inj (atIdx.symm.trans atIdx')
    obtain ⟨H⟩ := bigNumericHelpers_of_moved site.bytes k moved hActMem hSame
    have hAdaptHelper := adapt_nonAlloc_helper k hSame hAdaptAct
    refine Operation.retarget (one := canonicalNatTarget mod tables (scalarExternalTarget mod))
      (fun _ => True) store.scalar hAgrees (fun _ => trivial) at_ hostAt (.inr ⟨resKind, rfl⟩)
      fun store' _ => ?_
    exact k.operation_of_scalarStore H store' hClosed hEmitted at_ hostAt
      hOpName hOpParams hImpRes hOrd hAdaptHelper
      (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFuncAt)
  | true =>
    have hKEq : k = .usizeOfNat := eq_of_beq hIsUSize
    subst hKEq
    obtain ⟨src, gFn, target, labels, hSrcAt, hGMem, hPlaced, hTargetAt, hTargetIn, hRowCode⟩ := hit
    have extAt : FirTalos.findImportTarget? before (.declaration ``USize.ofNat) = some l := by
      have prepAt := compiled_prepared_external_import_index site.compiled srcAt key
      unfold FirTalos.findImportTarget? at prepAt ⊢
      rw [site.imports.base]; exact prepAt
    cases target_of_external_slot extAt hTargetAt
    simp only [nonAllocCallSiteCode, NonAllocNatConv.declName] at hCallCode
    rw [hCallCode] at hRowCode
    obtain ⟨valIdx, resIdx, helperIdx, hValFind, hResFind, hHelperIdx, rfl⟩ :=
      decode_ofNatCallSite hRowCode
    have hCleanF := clean src (Array.mem_of_getElem? hSrcAt) (teq ▸ hTargetIn)
    have hClean : LocalsApart [inlineOfNatLocal, inlineOfNatResultLocal] src := by
      simpa [teq, NonAllocNatConv.declName] using hCleanF
    obtain ⟨hValGe, hValLt⟩ := findFVar_slot_in_extra site.bytes.valid hSrcAt hGMem hPlaced
      hClean (by simp) hValFind
    obtain ⟨hResGe, hResLt⟩ := findFVar_slot_in_extra site.bytes.valid hSrcAt hGMem hPlaced
      hClean (by simp) hResFind
    obtain ⟨actual, adapted, atIdx, hActMem, hActName, hAdaptAct, hFuncAt⟩ :=
      decoded_func_of_callIndex site.bytes hHelperIdx
    obtain ⟨_, hThere, hMov⟩ := moved ResidentUSize.ofNatFunction (by left) ⟨actual, hActMem, hActName⟩
    obtain ⟨_, atIdx', hSame⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed
      hThere (moved_same_of_still hMov NonAllocNatConv.usizeOfNat.helperFn_still) hHelperIdx
    cases Option.some.inj (atIdx.symm.trans atIdx')
    obtain ⟨H⟩ := bigNumericHelpers_of_moved site.bytes .usizeOfNat moved hActMem hSame
    have hAdaptHelper := adapt_nonAlloc_helper .usizeOfNat hSame hAdaptAct
    have hImpParams : imp.params.length = 1 := by
      have hTgt := FirTalos.Concrete.adaptedImport_at hosted.adaptedFromSource orig
      have hImpEq : imp = FirTalos.importDecl row := (Option.some.inj (hTgt.symm.trans at_)).symm
      rw [hImpEq]; simp [FirTalos.importDecl, hSig.1, NonAllocNatConv.hasProof]
    refine Operation.retarget (one := canonicalNatTarget mod tables (scalarExternalTarget mod))
      (fun _ => True) store.scalar hAgrees (fun _ => trivial) at_ hostAt (.inr ⟨resKind, rfl⟩)
      fun store' _ => ?_
    exact operation_usizeOfNat_inline H store' hClosed hEmitted at_ hostAt
      hOpName hOpParams hImpParams hImpRes hOrd hAdaptHelper
      (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using hFuncAt)
      hValGe hValLt hResGe hResLt

/-- **Joint `HelperEntry` for all 8 proof-free `Nat → FixedWidth` conversions** on
`tableHost` — **ZERO extra premises**! -/
noncomputable def nonAllocNoProofEntry_table :
    HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ NonAllocNoProofTyped m n
  owns t := ∃ n, t = .declaration n ∧ NonAllocNoProofOwn n
  owned := fun ⟨n, eq, t⟩ => ⟨n, eq, t.2⟩
  make := nonAllocNoProofMake
  scratch t := match t with
    | .declaration n => if n == ``USize.ofNat then [inlineOfNatLocal, inlineOfNatResultLocal] else []
    | .runtime _ => []
  reserved := nonAlloc_reserved
  names := by rintro m n ⟨_, eq, ⟨⟨k, rfl, _⟩, _⟩⟩; cases eq; exact k.not_flat
  ordinary := by
    rintro m n d attr ⟨_, eq, ⟨⟨k, rfl, d', attr', found', ext', ok, _⟩, _⟩⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases ext'.symm.trans ext
    exact ok
  free := fun {source _ _ _} h => nonAllocMake_free (source := source) (let ⟨k, _, eq, hp, hfs⟩ := h; ⟨k, eq, hp, hfs⟩)
  falls := fun {source _ _ _} h => nonAllocMake_falls (source := source) (let ⟨k, _, eq, hp, hfs⟩ := h; ⟨k, eq, hp, hfs⟩)
  served := {
    total := by rintro m entry tables q h s am w prog ⟨_, eq, t⟩; cases eq; exact nonAllocNoProofServed.total w prog t
    related := by rintro m entry tables q h h' s am args w v prog ⟨_, eq, t⟩; cases eq; exact nonAllocNoProofServed.related prog t }
  installed := nonAllocNoProofInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, tnp⟩ := covered
    obtain ⟨k, _, hDecl, hp, hfs⟩ := made
    exact nonAllocOperates site orig at_ ⟨nm, eq, tnp.1⟩ ⟨k, hDecl, hp, hfs⟩ moved clean
      hit store mode

/-- **Joint `HelperEntry` for ALL 12 `Nat → FixedWidth` conversions** on `tableHost`,
parameterized only by `GoneProofBridge` for the 4 `ofNatLT` ops. -/
noncomputable def nonAllocEntry_table (hGone : GoneProofBridge) :
    HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ NonAllocTyped m n
  owns t := ∃ n, t = .declaration n ∧ NonAllocOwn n
  owned := fun ⟨n, eq, k, hK, _⟩ => ⟨n, eq, k, hK⟩
  make := nonAllocMake
  scratch t := match t with
    | .declaration n => if n == ``USize.ofNat then [inlineOfNatLocal, inlineOfNatResultLocal] else []
    | .runtime _ => []
  reserved := nonAlloc_reserved
  names := by rintro m n ⟨_, eq, k, rfl, _⟩; cases eq; exact k.not_flat
  ordinary := by
    rintro m n d attr ⟨_, eq, k, rfl, d', attr', found', ext', ok, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases ext'.symm.trans ext
    exact ok
  free := nonAllocMake_free
  falls := nonAllocMake_falls
  served := {
    total := by rintro m entry tables q h s am w prog ⟨_, eq, t⟩; cases eq; exact (nonAllocServed hGone).total w prog t
    related := by rintro m entry tables q h h' s am args w v prog ⟨_, eq, t⟩; cases eq; exact (nonAllocServed hGone).related prog t }
  installed := nonAllocInstalled
  operates := nonAllocOperates

/-- **Joint `HelperEntry` for all 8 proof-free `Nat → FixedWidth` conversions**
(`UInt8.{ofBitVec,ofNat}`, `UInt16.ofNat`, `UInt32.{ofBitVec,ofNat}`,
`UInt64.{ofBitVec,ofNat}`, `USize.ofNat` including inline call-site rewrite),
targeting `(tablePrimitives, tableHostIn)` with **ZERO extra premises**! -/
noncomputable def nonAllocNoProofEntry :
    HelperEntry tablePrimitives tableHostIn :=
  nonAllocNoProofEntry_table.released (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    fun w p ⟨_, eq, t⟩ wf typed live => by
      cases eq
      obtain ⟨v, hAns⟩ := nonAlloc_answers p t.1 wf typed live (fun k hP hEq => by
        obtain ⟨k', hNP, hEq'⟩ := t.2
        have hSame : k = k' := by
          have hNames : k'.declName = k.declName := hEq'.trans hEq
          cases k <;> cases k' <;> first | rfl | exact absurd hNames (by decide)
        subst hSame; rw [hNP] at hP; cases hP)
      exact .inr ⟨_, (hAns w).1⟩

/-- **Joint `HelperEntry` for ALL 12 `Nat → FixedWidth` conversions** targeting
`(tablePrimitives, tableHostIn)`, parameterized ONLY by `GoneProofBridge`. -/
noncomputable def nonAllocEntry (hGone : GoneProofBridge) :
    HelperEntry tablePrimitives tableHostIn :=
  (nonAllocEntry_table hGone).released (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    fun w p ⟨_, eq, t⟩ wf typed live => by
      cases eq
      obtain ⟨v, hAns⟩ := nonAlloc_answers p t wf typed live
        (fun k hP hEq => hGone k hP hEq wf typed)
      exact .inr ⟨_, (hAns w).1⟩

/-! ### 4C. `Operates` and `HelperEntry` for ALL 3 allocating `FixedWidth → Nat` conversions (0 extra premises!) -/

/-- Exact Wasm program emitted for `ResidentUSize.toNatCallSiteRewrite.body`. -/
def usizeToNatInlineProgram (valIdx resIdx helperIdx : Nat) : Wasm.Program := [
  .localSet valIdx,
  .localGet valIdx,
  .const 2147483648,
  .ltU,
  .iff 0 0
    [.localGet valIdx, .const 1, .shl, .const 1, .or, .extendUI32, .wrapI64, .localSet resIdx]
    [.localGet valIdx, .call helperIdx, .localSet resIdx],
  .localGet resIdx]

private theorem decode_toNatCallSite {sm : FwModule} {fn : FwFunction} {labels : FirTalos.LabelContext}
    {ρ : Nat → Nat} {q : Wasm.Program}
    (hOk : FirTalos.instructions sm fn labels (Linker.regl ρ toNatCallSiteRewrite.body) = .ok q) :
    ∃ valIdx resIdx helperIdx,
      FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineToNatLocal = some valIdx ∧
      FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineToNatResultLocal = some resIdx ∧
      FirTalos.callIndex? sm (.declaration ResidentUSize.toNatFunction.name) = some helperIdx ∧
      q = usizeToNatInlineProgram valIdx resIdx helperIdx := by
  have hRegl : Linker.regl ρ toNatCallSiteRewrite.body = toNatCallSiteRewrite.body := by
    simp [toNatCallSiteRewrite, boxImmediateUSize, Linker.regl, Linker.reglOne]
  rw [hRegl] at hOk
  simp only [toNatCallSiteRewrite, boxImmediateUSize, List.cons_append, List.nil_append,
    FirTalos.instructions, FirTalos.instruction,
    Bind.bind, Except.bind, pure, Except.pure] at hOk
  cases hV : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineToNatLocal with
  | none => simp [hV] at hOk
  | some valIdx =>
    simp only [hV] at hOk
    cases hR : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) inlineToNatResultLocal with
    | none => simp [hR] at hOk
    | some resIdx =>
      simp only [hR] at hOk
      cases hC : FirTalos.callIndex? sm (.declaration (ResidentUSize.externalName `USize.toNat)) with
      | none => simp [hC] at hOk
      | some helperIdx =>
        simp only [hC, Except.ok.injEq] at hOk
        cases hOk
        exact ⟨valIdx, resIdx, helperIdx, rfl, rfl, hC, rfl⟩

private theorem allocNatConv_mentions_makeNatural (a : AllocNatConv) :
    mentionsDecl ResidentNumeric.makeNaturalName a.helperFn.body = true := by
  cases a <;> decide

private theorem makeNatural_mentions_allocateOneLimb :
    mentionsDecl ResidentNumeric.allocateOneLimbName
      ResidentNumeric.makeNaturalFunction.body = true := by decide

/-- OOM propagation through `ResidentFixedWidth.uint32ToNatFunction`. -/
private theorem uint32ToNat_oom {sm : FwModule} {n : Wasm.Module}
    {makeIdx fnIdx g : Nat} {gFn : Wasm.Function} {b : Store Unit} {val : UInt32} {tail : List Value}
    (adapted : FirTalos.function sm ResidentFixedWidth.uint32ToNatFunction = .ok gFn)
    (makeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hHigh : 2147483648 ≤ val.toNat)
    (hOom : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n makeIdx b [.i32 0, .i32 val] {} =
      .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n fnIdx b (.i32 val :: tail) {} =
      .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  obtain ⟨paramsEq, _, _⟩ := FirTalos.Correctness.function_preserves_signature adapted
  obtain ⟨sp, _, _⟩ := FirTalos.Concrete.ResidentFixedWidthNat.uint32ToNatFunction_physicalSignature
  have hP : gFn.params = [.i32] := paramsEq.trans sp
  have hBody := FirTalos.Concrete.ResidentFixedWidthNat.adaptedUInt32ToNatFunction_body adapted makeCall
  refine traps_of_wp notImport found ?_
  rw [hBody]
  set args := .i32 val :: tail
  set entry := gFn.toLocals (args.take gFn.numParams).reverse
  have hVals0 : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  have hL0 : entry.get 0 = some (.i32 val) := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hL0' (vs : List Value) : ({ entry with values := vs } : Locals).get 0 = some (.i32 val) := hL0
  have hNotLt : ¬ (val < 2147483648) := by
    rw [UInt32.lt_iff_toNat_lt]; change ¬ (val.toNat < 2147483648); omega
  unfold FirTalos.Concrete.ResidentFixedWidthNat.uint32ToNatProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hL0, hVals0,
    Wasm.wp_const_cons, Wasm.wp_ltU_cons, hNotLt, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Wasm.wp_localGet_cons, hL0', Wasm.wp_const_cons]
  exact wp_call_trap hOom rfl

/-- OOM propagation through `ResidentUSize.toNatFunction`. -/
private theorem usizeToNat_oom {sm : FwModule} {n : Wasm.Module}
    {makeIdx fnIdx g : Nat} {gFn : Wasm.Function} {b : Store Unit} {val : UInt32} {tail : List Value}
    (adapted : FirTalos.function sm ResidentUSize.toNatFunction = .ok gFn)
    (makeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hHigh : 2147483648 ≤ val.toNat)
    (hOom : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n makeIdx b [.i32 0, .i32 val] {} =
      .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n fnIdx b (.i32 val :: tail) {} =
      .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  obtain ⟨paramsEq, _, _⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hP : gFn.params = [.i32] := by rw [paramsEq]; rfl
  have hProg : FirTalos.instructions sm ResidentUSize.toNatFunction []
      ResidentUSize.toNatFunction.body =
      .ok [.localGet 0, .const 2147483648, .ltU,
        .iff 0 0
          [.localGet 0, .const 1, .shl, .const 1, .or, .extendUI32, .wrapI64, .ret]
          [.localGet 0, .extendUI32, .wrapI64, .const 0, .call makeIdx, .extendUI32, .wrapI64, .ret]] := by
    simp [ResidentUSize.toNatFunction, immediateUSizeToNat, checkedUSizeToNat, boxImmediateUSize, retypeObject,
      FirTalos.instructions, FirTalos.instruction, makeCall, FirTalos.findFVar?,
      Bind.bind, Except.bind, pure, Except.pure]
  have hBody := adapted_body_eq adapted hProg
  refine traps_of_wp notImport found ?_
  rw [hBody]
  set args := .i32 val :: tail
  set entry := gFn.toLocals (args.take gFn.numParams).reverse
  have hVals0 : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  have hL0 : entry.get 0 = some (.i32 val) := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hL0' (vs : List Value) : ({ entry with values := vs } : Locals).get 0 = some (.i32 val) := hL0
  have hNotLt : ¬ (val < 2147483648) := by
    rw [UInt32.lt_iff_toNat_lt]; change ¬ (val.toNat < 2147483648); omega
  have hWrap : UInt32.ofNat ((UInt64.ofNat val.toNat).toNat % 2 ^ 32) = val := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', UInt64.toNat_ofNat_of_lt' (Nat.lt_trans val.toNat_lt (by decide))]
    have hLt := val.toNat_lt
    change (val.toNat % 4294967296) % 4294967296 = val.toNat; omega
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hL0, hVals0,
    Wasm.wp_const_cons, Wasm.wp_ltU_cons, hNotLt, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Wasm.wp_localGet_cons, hL0',
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, hWrap, Wasm.wp_const_cons]
  exact wp_call_trap hOom rfl

/-- OOM propagation through `ResidentFloat.uint64ToNatFunction`. -/
private theorem uint64ToNat_oom {sm : FwModule} {n : Wasm.Module}
    {makeIdx fnIdx g : Nat} {gFn : Wasm.Function} {b : Store Unit} {val : UInt64} {tail : List Value}
    (adapted : FirTalos.function sm ResidentFloat.uint64ToNatFunction = .ok gFn)
    (makeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (notImport : n.imports[fnIdx]? = none)
    (found : n.funcs[fnIdx - n.imports.length]? = some gFn)
    (hOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n makeIdx b [.i32 (val >>> 32).toUInt32, .i32 val.toUInt32] {} =
        .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n fnIdx b (.i64 val :: tail) {} =
      .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable" := by
  obtain ⟨paramsEq, localsEq, _⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hP : gFn.params = [.i64] := by rw [paramsEq]; rfl
  have hL : gFn.locals = [.i32, .i32, .i32, .i32, .i32] := by rw [localsEq]; rfl
  have hProg : FirTalos.instructions sm ResidentFloat.uint64ToNatFunction []
      ResidentFloat.uint64ToNatFunction.body =
      .ok [.localGet 0, .wrapI64, .localSet 1,
        .localGet 0, .constI64 32, .shrUI64, .wrapI64, .localSet 2,
        .localGet 1, .localGet 2, .call makeIdx, .localSet 3,
        .const 0, .load32 0, .localSet 4,
        .const 0, .localGet 3, .store32 0,
        .const 0, .load32 0, .localSet 5,
        .const 0, .localGet 4, .store32 0,
        .localGet 5, .ret] := by
    simp [ResidentFloat.uint64ToNatFunction, retypeNatural, FirTalos.instructions, FirTalos.instruction,
      makeCall, FirTalos.findFVar?, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hBody := adapted_body_eq adapted hProg
  refine traps_of_wp notImport found ?_
  rw [hBody]
  set args := .i64 val :: tail
  set entry := gFn.toLocals (args.take gFn.numParams).reverse
  have hVals0 : entry.values = [] := by simp [entry, Wasm.Function.toLocals]
  have hE0 : entry.get 0 = some (.i64 val) := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP]
  have hLen0 : entry.params.length + entry.locals.length = 6 := by
    simp [entry, args, Wasm.Function.toLocals, Wasm.Function.numParams, hP, hL]
  obtain ⟨e1, hSet1⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { entry with values := [.i32 val.toUInt32] }) (index := 1) (value := .i32 val.toUInt32)
    (by change 1 < entry.params.length + entry.locals.length; omega)
  have hUp1 := FirTalos.Correctness.localUpdate_of_set? hSet1
  have hLen1 := FirTalos.Correctness.locals_lengths_of_set? hSet1
  have hLen1' : e1.params.length + e1.locals.length = 6 := by
    have h1 := hLen1.1; have h2 := hLen1.2; dsimp only at h1 h2; omega
  have hE1_0 (vs : List Value) : ({ e1 with values := vs } : Locals).get 0 = some (.i64 val) := by
    change e1.get 0 = _; rw [hUp1.2 (by decide)]; exact hE0
  obtain ⟨e2, hSet2⟩ := FirTalos.Correctness.locals_set?_exists
    (locals := { e1 with values := [.i32 (val >>> 32).toUInt32] }) (index := 2)
    (value := .i32 (val >>> 32).toUInt32) (by change 2 < e1.params.length + e1.locals.length; omega)
  have hUp2 := FirTalos.Correctness.localUpdate_of_set? hSet2
  have hE2_1 (vs : List Value) : ({ e2 with values := vs } : Locals).get 1 = some (.i32 val.toUInt32) := by
    change e2.get 1 = _; rw [hUp2.2 (by decide)]; exact hUp1.1
  have hE2_2 (vs : List Value) : ({ e2 with values := vs } : Locals).get 2 = some (.i32 (val >>> 32).toUInt32) :=
    hUp2.1
  have hWrap64 (x : UInt64) : UInt32.ofNat (x.toNat % 2 ^ 32) = x.toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', UInt64.toNat_toUInt32]
    change (x.toNat % 4294967296) % 4294967296 = x.toNat % 4294967296; omega
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hE0, hVals0,
    Wasm.wp_wrapI64_cons, hWrap64, Wasm.wp_localSet_cons, hSet1, hE1_0,
    Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, show (32 % 64 : UInt64) = 32 by decide,
    hSet2, hE2_1, hE2_2]
  exact wp_call_trap hOom rfl

/-- Extract the 3 adapted numeric-allocation helpers (`allocateFunction g`,
`allocateOneLimbFunction`, `makeNaturalFunction`) and `a.helperFn` from `Site` + `moved`. -/
private theorem alloc_helpers_of_moved {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {ρ : Nat → Nat} {g : Nat}
    (d : Decoded linked bytes rows decoded) (hStart : Linker.HeapStart linked g)
    (a : AllocNatConv)
    (moved : ∀ u ∈ a.helperFn :: numericMakeNatGroup,
      (∃ h ∈ linked.functions, h.name = u.name) → ∃ h ∈ linked.functions, Moved ρ u h)
    {helperIdx : Nat}
    (hHelperIdx : FirTalos.callIndex? linked (.declaration a.helperFn.name) = some helperIdx) :
    ∃ (allocIdx oneIdx makeIdx : Nat) (gAlloc gOne gMake gFn : Wasm.Function),
      FirTalos.callIndex? linked (.declaration ResidentAllocator.allocateName) = some allocIdx ∧
      FirTalos.function linked (ResidentAllocator.allocateFunction g) = .ok gAlloc ∧
      (translated linked rows).funcs[allocIdx]? = some gAlloc ∧
      FirTalos.callIndex? linked (.declaration ResidentNumeric.allocateOneLimbName) = some oneIdx ∧
      FirTalos.function linked ResidentNumeric.allocateOneLimbFunction = .ok gOne ∧
      (translated linked rows).funcs[oneIdx]? = some gOne ∧
      FirTalos.callIndex? linked (.declaration ResidentNumeric.makeNaturalName) = some makeIdx ∧
      FirTalos.function linked ResidentNumeric.makeNaturalFunction = .ok gMake ∧
      (translated linked rows).funcs[makeIdx]? = some gMake ∧
      FirTalos.function linked a.helperFn = .ok gFn ∧
      (translated linked rows).funcs[helperIdx]? = some gFn := by
  obtain ⟨allocIdx, gAlloc, hAllocCall, hAllocAd, hAllocRow⟩ := allocator_in_decoded d hStart
  obtain ⟨act, gAct, hAtAct, hActMem, hActName, hActAd, hActRow⟩ :=
    decoded_func_of_callIndex d hHelperIdx
  obtain ⟨_, hActThere, hActMov⟩ := moved a.helperFn (by simp) ⟨act, hActMem, hActName⟩
  obtain ⟨_, hAtAct', hActSame⟩ := HelperAt.of_mem_callIndex d.valid d.closed
    hActThere (moved_same_of_still hActMov a.helperFn_still) hHelperIdx
  cases Option.some.inj (hAtAct.symm.trans hAtAct')
  have hActAdapt : FirTalos.function linked a.helperFn = .ok gAct := by
    cases a with
    | uint32ToNat =>
      have hEq := eq_of_same_empty_locals rfl hActSame; rwa [← hEq]
    | usizeToNat =>
      have hEq := eq_of_same_empty_locals rfl hActSame; rwa [← hEq]
    | uint64ToNat =>
      exact function_of_same_last_ret d.valid hActMem hActSame hActAd rfl
  have hMakeThere := mem_functions_of_mentionsDecl d hActMem
    (by rw [hActSame.body]; exact allocNatConv_mentions_makeNatural a)
  obtain ⟨mFn, hMMem, hMMov⟩ := moved ResidentNumeric.makeNaturalFunction (by simp [numericMakeNatGroup]) hMakeThere
  have hMSame : Same ResidentNumeric.makeNaturalFunction mFn :=
    moved_same_of_still hMMov (numericMakeNatGroup_still _ (by simp [numericMakeNatGroup]))
  have hMEq : mFn = ResidentNumeric.makeNaturalFunction := eq_of_same_empty_locals rfl hMSame
  subst hMEq
  obtain ⟨makeIdx, gMake, hMakeCall, _, hMakeAd, hMakeRow⟩ := decoded_func_of_mem d hMMem
  have hOneThere := mem_functions_of_mentionsDecl d hMMem makeNatural_mentions_allocateOneLimb
  obtain ⟨oFn, hOMem, hOMov⟩ := moved ResidentNumeric.allocateOneLimbFunction (by simp [numericMakeNatGroup]) hOneThere
  have hOSame : Same ResidentNumeric.allocateOneLimbFunction oFn :=
    moved_same_of_still hOMov (numericMakeNatGroup_still _ (by simp [numericMakeNatGroup]))
  obtain ⟨oneIdx, hOFind, hOAt, _⟩ := Linker.find_name d.valid hOMem
  have hOneCall : FirTalos.callIndex? linked (.declaration ResidentNumeric.allocateOneLimbName) = some oneIdx := by
    rw [hOSame.name] at hOFind
    change linked.functions.findIdx? (·.name == ResidentNumeric.allocateOneLimbName) = some oneIdx at hOFind
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?,
      d.closed, hOFind, Option.orElse]
  obtain ⟨gOne, hOneAd, hOneRow⟩ := helperAt_adapted_ret d ⟨oFn, hOAt, hOSame⟩ (by rfl)
  exact ⟨allocIdx, oneIdx, makeIdx, gAlloc, gOne, gMake, gAct,
    hAllocCall, hAllocAd, hAllocRow, hOneCall, hOneAd, hOneRow,
    hMakeCall, hMakeAd, hMakeRow, hActAdapt, hActRow⟩

/-- Decode a `tableHostIn` reply for any `AllocNatConv` (`UInt32.toNat`, `UInt64.toNat`,
`USize.toNat`) directly from `AllocTyped` + `ProgramFacts`! -/
private theorem decode_alloc_tableHostIn {mod : Spec.Module} {entry : Name}
    {a : AllocNatConv} (prog : ProgramFacts mod entry) (typed : AllocTyped mod a.declName)
    (sv : Spec.ScalarValue .bits32) (n : Nat)
    (hSv : match a, sv with
      | .uint32ToNat, .uint32 x => n = x.toNat
      | .uint64ToNat, .uint64 x => n = x.toNat
      | .usizeToNat, .usize x => n = x.toNat
      | _, _ => False)
    (s : MemoryState) (w : Nat) :
    tableHostIn mod a.declName #[lane sv] s w = answerIn s w (Leaf.give n) := by
  obtain ⟨a', hAName, d, attr, p0, hFound, hExt, _, hPs, hP0Ty, hRet⟩ := typed
  have hAEq : a' = a := by cases a <;> cases a' <;> first | rfl | exact absurd hAName (by decide)
  subst a'
  have hOwned : (mod.metaOf a.declName).resultMode = .owned := by
    rw [(Spec.checkModule_sound (accepted_start prog.accepted).1).mode hFound]
    cases a <;> rfl
  have hTab : scalarTable a.declName [.scalar sv] = some (Leaf.give n) := by
    cases a <;> cases sv <;> simp at hSv <;> subst hSv <;> rfl
  have hHasTy : hasType (Leaf.give n) .tobject = true := by
    simp only [Leaf.give]; split <;> rfl
  have hAns : answerable (Leaf.give n) = true := by
    simp only [Leaf.give]
    split
    · rfl
    · next hNot => simp only [answerable, decide_eq_true_eq]; omega
  have hCont : contentsAt s #[p0] #[lane sv] = some [.scalar sv] := by
    cases a <;> cases sv <;> simp at hSv <;>
      simp [contentsAt, paramType, hP0Ty, allocParamScalar, decode, lane]
  have hLent : allLentAt #[p0] #[lane sv] = true := by
    cases a <;> cases sv <;> simp at hSv <;>
      simp [allLentAt, paramType, hP0Ty, allocParamScalar, isRef, lane]
  have hOwnBeq : (Spec.ResultMode.owned == Spec.ResultMode.owned) = true := rfl
  simp only [tableHostIn, not_read_alloc a, Bool.false_eq_true, ↓reduceIte,
    leafHostIn, hFound, hPs, hLent, hOwned, hOwnBeq, Bool.and_self,
    hCont, Option.bind_some, hTab, hAns, hRet, Option.any_some, hHasTy, ↓reduceIte]

/-- Unified 4-arm execution lemma for `ResidentNumeric.makeNaturalFunction` over
`HelperStore` + `Mode` (covering immediate, reuse, bump, and OOM in BOTH observing
and bounded runs!). -/
private theorem makeNatural_helperStore_outcome
    {V : Type} {tgt : TargetOracle} {n : Wasm.Module} {sm : FwModule}
    {start g allocIdx oneIdx makeIdx : Nat} {gAlloc gOne gMake : Wasm.Function}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    (store : HelperStore tgt n start g dispatch descriptors R view full ends)
    (closed : n.imports = []) (mem32 : n.memIs64 = false)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAd : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (hAllocRow : n.funcs[allocIdx]? = some gAlloc)
    (hOneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneIdx)
    (hOneAd : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gOne)
    (hOneRow : n.funcs[oneIdx]? = some gOne)
    (hMakeAd : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMake)
    (hMakeRow : n.funcs[makeIdx]? = some gMake)
    {a : Store Host} {b : Store Unit} (rel : R a b)
    (low high : UInt32) (hLarge : maxImmediatePayload < limbPairValue low high) :
    (∃ (blk : ReleasedBlock) (rest : ReleasedBlockIndex) (s' : MemoryState) (b' : Store Unit),
      allocateIn (allocateNatural · (limbPairValue low high))
        a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, blk.address) ∧
      R (setHeap (clearFailure a) s' rest) b' ∧
      0 < b'.mem.pages ∧
      ∀ tail, Wasm.TerminatesWith {} n makeIdx b ([.i32 high, .i32 low] ++ tail)
        (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat blk.address.value) :: tail)) ∨
    (∃ (s' : MemoryState) (b' : Store Unit) (addr : Word32),
      addr.value = a.host.runtime.heap.heapCursor ∧
      allocateIn (allocateNatural · (limbPairValue low high))
        a.host.runtime.heap.released a.host.runtime.heap = .ok (s', a.host.runtime.heap.released, addr) ∧
      R (setHeap (clearFailure a) s' a.host.runtime.heap.released) b' ∧
      0 < b'.mem.pages ∧
      ∀ tail, Wasm.TerminatesWith {} n makeIdx b ([.i32 high, .i32 low] ++ tail)
        (fun st' vs => st' = b' ∧ vs = .i32 (UInt32.ofNat addr.value) :: tail)) ∨
    (ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none ∧
      (UInt32.size ≤ a.host.runtime.heap.heapCursor + 40 ∨
        b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + 40) ∧
          b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + 40)) ∧
      ∀ tail, ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n makeIdx b ([.i32 high, .i32 low] ++ tail) {} =
          .Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable") := by
  have alloc := store.allocating
  have sv := alloc.store rel
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hANotImp : n.imports[allocIdx]? = none := by rw [closed]; rfl
  have hAFnd : n.funcs[allocIdx - n.imports.length]? = some gAlloc := by rw [closed]; simpa using hAllocRow
  have hONotImp : n.imports[oneIdx]? = none := by rw [closed]; rfl
  have hOFnd : n.funcs[oneIdx - n.imports.length]? = some gOne := by rw [closed]; simpa using hOneRow
  have hMNotImp : n.imports[makeIdx]? = none := by rw [closed]; rfl
  have hMFnd : n.funcs[makeIdx - n.imports.length]? = some gMake := by rw [closed]; simpa using hMakeRow
  cases hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 with
  | some pair =>
    obtain ⟨blk, rest⟩ := pair
    obtain ⟨place, linkVal, hPlace, _, _, _, _, _, hLists1, hAllocRun⟩ :=
      allocBlock_storeView_reuse sv hBase hAllocAd hANotImp hAFnd hTake
    obtain ⟨s', hAllocIn, hSv', hS'F, hS'Page, hS'Cur, hRestAbove, hZero', hRep⟩ :=
      storeView_alloc_reuse (oneLimbNatural_objectWriteSpec hLarge) sv alloc.startBase
        (alloc.releasedAbove rel) (alloc.frontier rel) (alloc.pageAlign rel)
        (alloc.zeroTail rel) hTake hPlace hLists1
    set mem' := writeOneLimbNaturalBytes (b.mem.write32 place linkVal)
      (UInt32.ofNat blk.address.value) low high
    set b' : Store Unit := { b with mem := mem' }
    have hCap' : b'.mem.pages ≤ b'.memoryCap n 0 := by
      change mem'.pages ≤ b.memoryCap n 0
      rw [writeOneLimbNaturalBytes_pages, ResidentMemoryRel.write32_pages]
      exact alloc.cap rel
    have hRel' : R (setHeap (clearFailure a) s' rest) b' :=
      alloc.keep rel hSv' (by rw [hS'Cur]; exact alloc.startLe rel) hRestAbove
        ⟨hS'F.cursorAligned, hS'F.cursorInBounds, hS'F.unusedZero⟩
        hS'Page hZero' hCap' rfl rfl (fun _ _ => rfl) hRep
    have hPosPages : 0 < b'.mem.pages := by
      obtain ⟨tm, hRelTm, hMirTm⟩ := hSv'.memory
      have hLe : heapBase ≤ b'.mem.pages * wasmPageBytes := by
        have h1 : heapBase ≤ s'.heapCursor := by rw [hS'Cur]; exact hBase
        have hCurEq : tm.heapCursor = s'.heapCursor := hMirTm.cursor
        have h2 : s'.heapCursor ≤ tm.memory.size := by
          rw [← hCurEq]; exact hMirTm.frontier.cursorInBounds
        rw [← hRelTm.size_eq]; exact Nat.le_trans h1 h2
      unfold heapBase wasmPageBytes at hLe; omega
    obtain ⟨_, _, _, _, _, hBlkBytes⟩ := takeExact_split hTake
    have hBlkMem : blk ∈ a.host.runtime.heap.released :=
      (takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)).mem_iff.mpr (List.mem_cons_self ..)
    have hBlkLim := (sv.lists.dead blk hBlkMem).limit
    obtain ⟨tm0, hRelTm0, hMirTm0⟩ := sv.memory
    have hCurLePages : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRelTm0.size_eq, ← hMirTm0.cursor]; exact hMirTm0.frontier.cursorInBounds
    have hFit : (UInt32.ofNat blk.address.value).toNat + 40 ≤ b.mem.pages * wasmPageBytes := by
      rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) sv.lists.fits)]; omega
    have hU32 : (UInt32.ofNat blk.address.value).toNat + 40 ≤ UInt32.size := by
      rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) sv.lists.fits)]
      have := sv.lists.fits; omega
    have hOneRun := terminatesWith_allocateOneLimb_of_alloc (low := low) (high := high) (tail := [])
      hOneAd hAllocCall hONotImp hOFnd hAllocRun (by simpa using hFit) hU32
    exact .inl ⟨blk, rest, s', b', hAllocIn, hRel', hPosPages, fun tail =>
      makeNatural_large_of_oneLimb (tail := tail) hMakeAd hOneCall hMNotImp hMFnd hLarge hOneRun⟩
  | none =>
    by_cases hFits : a.host.runtime.heap.heapCursor + 40 < UInt32.size
    · by_cases hRoom : pagesFor (a.host.runtime.heap.heapCursor + 40) ≤ b.memoryCap n 0
      · obtain ⟨_, _, _, hAllocRun⟩ :=
          allocBlock_storeView_bump sv hBase (alloc.cap rel) hAllocAd hANotImp hAFnd mem32
            hTake (by decide) (by decide) hFits hRoom
        obtain ⟨s', hLtW, hAllocIn, hSv', hS'F, hS'Page, hS'Cur, hZero', hRep⟩ :=
          storeView_alloc_bump (oneLimbNatural_objectWriteSpec hLarge) sv alloc.startBase
            (alloc.startLe rel) (alloc.frontier rel) (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hFits
        let b1 := bumped b g (a.host.runtime.heap.heapCursor + 40)
        let mem' := writeOneLimbNaturalBytes b1.mem
          (UInt32.ofNat a.host.runtime.heap.heapCursor) low high
        let b' : Store Unit := { b1 with mem := mem' }
        have hCap' : b'.mem.pages ≤ b'.memoryCap n 0 := by
          change max b.mem.pages (pagesFor (a.host.runtime.heap.heapCursor + 40)) ≤ b.memoryCap n 0
          exact Nat.max_le.mpr ⟨alloc.cap rel, hRoom⟩
        obtain ⟨hBFrame, hGLen, hGOther⟩ :=
          bumped_globals_frame b g (a.host.runtime.heap.heapCursor + 40) mem'
        have hRel' : R (setHeap (clearFailure a) s' a.host.runtime.heap.released) b' :=
          alloc.keep rel hSv' (by rw [hS'Cur]; exact Nat.le_trans (alloc.startLe rel) (Nat.le_add_right _ _))
            (alloc.releasedAbove rel) ⟨hS'F.cursorAligned, hS'F.cursorInBounds, hS'F.unusedZero⟩
            hS'Page hZero' hCap' hBFrame hGLen hGOther hRep
        have hPosPages : 0 < b'.mem.pages := by
          obtain ⟨tm, hRelTm, hMirTm⟩ := hSv'.memory
          have hLe : heapBase ≤ b'.mem.pages * wasmPageBytes := by
            have h1 : heapBase ≤ s'.heapCursor := by rw [hS'Cur]; omega
            have hCurEq : tm.heapCursor = s'.heapCursor := hMirTm.cursor
            have h2 : s'.heapCursor ≤ tm.memory.size := by
              rw [← hCurEq]; exact hMirTm.frontier.cursorInBounds
            rw [← hRelTm.size_eq]; exact Nat.le_trans h1 h2
          unfold heapBase wasmPageBytes at hLe; omega
        have hB1Pages : a.host.runtime.heap.heapCursor + 40 ≤ b1.mem.pages * wasmPageBytes := by
          have hPf : a.host.runtime.heap.heapCursor + 40 ≤
              pagesFor (a.host.runtime.heap.heapCursor + 40) * wasmPageBytes := by
            unfold pagesFor wasmPageBytes; omega
          exact Nat.le_trans hPf (Nat.mul_le_mul_right wasmPageBytes (Nat.le_max_right ..))
        have hAddrNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat =
            a.host.runtime.heap.heapCursor := UInt32.toNat_ofNat_of_lt' (by omega)
        have hOneRun := terminatesWith_allocateOneLimb_of_alloc (low := low) (high := high) (tail := [])
          hOneAd hAllocCall hONotImp hOFnd hAllocRun (by rw [hAddrNat]; exact hB1Pages) (by rw [hAddrNat]; omega)
        exact .inr (.inl ⟨s', b', ⟨a.host.runtime.heap.heapCursor, hLtW⟩, rfl, hAllocIn, hRel', hPosPages,
          fun tail => makeNatural_large_of_oneLimb (tail := tail) hMakeAd hOneCall hMNotImp hMFnd hLarge hOneRun⟩)
      · have hCapLt : b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + 40) := Nat.lt_of_not_ge hRoom
        have hPgLt : b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + 40) :=
          Nat.lt_of_le_of_lt (alloc.cap rel) hCapLt
        have hAllocOom := allocBlock_storeView_oom sv hBase hAllocAd hANotImp hAFnd mem32
          hTake (by decide) (by decide) (by decide) (.inr ⟨hPgLt, hCapLt⟩)
        have hOneOom := allocateOneLimb_oom (low := low) (high := high) (tail := [])
          hOneAd hAllocCall hONotImp hOFnd hAllocOom
        exact .inr (.inr ⟨rfl, .inr ⟨hPgLt, hCapLt⟩, fun tail =>
          makeNatural_large_oom (tail := tail) hMakeAd hOneCall hMNotImp hMFnd hLarge hOneOom⟩)
    · have hGeU32 : UInt32.size ≤ a.host.runtime.heap.heapCursor + 40 := Nat.le_of_not_lt hFits
      have hAllocOom := allocBlock_storeView_oom sv hBase hAllocAd hANotImp hAFnd mem32
        hTake (by decide) (by decide) (by decide) (.inl hGeU32)
      have hOneOom := allocateOneLimb_oom (low := low) (high := high) (tail := [])
        hOneAd hAllocCall hONotImp hOFnd hAllocOom
      exact .inr (.inr ⟨rfl, .inl hGeU32, fun tail =>
        makeNatural_large_oom (tail := tail) hMakeAd hOneCall hMNotImp hMFnd hLarge hOneOom⟩)

private theorem allocateNatural_bump_cursor {s s' : MemoryState} {n : Nat} {a : Word32}
    (hF : s.FrontierInvariant)
    (hLarge : maxImmediatePayload < n) (hLt64 : n < UInt64.size)
    (hTake : ReleasedBlockIndex.takeExact s.released 40 = none)
    (hAlloc : allocateIn (allocateNatural · n) s.released s = .ok (s', s.released, a)) :
    s'.heapCursor = s.heapCursor + 40 := by
  have hLimbs : (naturalLimbs n).length = 1 := by
    rw [naturalLimbs]; simp [hLt64]
  have hSpec := oneLimbNatural_objectWriteSpec (low := (UInt64.ofNat n).toUInt32)
    (high := (UInt64.ofNat n >>> 32).toUInt32) (by
      have hEq : limbPairValue (UInt64.ofNat n).toUInt32 (UInt64.ofNat n >>> 32).toUInt32 = n := by
        unfold limbPairValue
        rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
          UInt64.toNat_ofNat_of_lt' hLt64]
        change n % 4294967296 + 4294967296 * ((n >>> (32 % 64)) % 4294967296) = n
        rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (32 % 64) = 4294967296 by decide]
        have : n < 4294967296 * 4294967296 := hLt64
        omega
      rw [hEq]; exact hLarge)
  have hValEq : limbPairValue (UInt64.ofNat n).toUInt32 (UInt64.ofNat n >>> 32).toUInt32 = n := by
    unfold limbPairValue
    rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' hLt64]
    change n % 4294967296 + 4294967296 * ((n >>> (32 % 64)) % 4294967296) = n
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (32 % 64) = 4294967296 by decide]
    have : n < 4294967296 * 4294967296 := hLt64
    omega
  rw [← hValEq] at hAlloc
  obtain ⟨t0, hOp0, hCur0, _, _, _, _, _⟩ := hSpec.alloc_ok .initial MemoryState.initial_frontierInvariant (Nat.le_refl _) (by decide)
  unfold allocateIn at hAlloc
  dsimp only at hAlloc
  rw [hOp0] at hAlloc
  dsimp only at hAlloc
  rw [hCur0] at hAlloc
  simp only [MemoryState.initial, Nat.add_sub_cancel_left, hTake] at hAlloc
  cases hA : allocateNatural s (limbPairValue (UInt64.ofNat n).toUInt32 (UInt64.ofNat n >>> 32).toUInt32) with
  | error _ => rw [hA] at hAlloc; cases hAlloc
  | ok pr =>
    rw [hA] at hAlloc
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAlloc
    obtain ⟨rfl, _, _⟩ := hAlloc
    exact hSpec.cursor s hF hA

private theorem limbPairValue_u32 (v : UInt32) : limbPairValue v 0 = v.toNat := by
  simp [limbPairValue]

private theorem limbPairValue_u64 (v : UInt64) :
    limbPairValue v.toUInt32 (v >>> 32).toUInt32 = v.toNat := by
  unfold limbPairValue
  rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  change v.toNat % 4294967296 + 4294967296 * ((v.toNat >>> (32 % 64)) % 4294967296) = v.toNat
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (32 % 64) = 4294967296 by decide]
  have : v.toNat < 4294967296 * 4294967296 := v.toNat_lt
  omega

private theorem alloc_post_rel {V : Type} {tgt : TargetOracle} {n : Wasm.Module}
    {start g : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    (store : HelperStore tgt n start g dispatch descriptors R view full ends)
    {a : Store Host} {b' : Store Unit} {s' : MemoryState} {rest : ReleasedBlockIndex}
    {e : ConcreteExternalEvent}
    (hRelKeep : R (setHeap (clearFailure a) s' rest) b')
    (hObs : hostedServices.observe tgt e = none) :
    let hp : MemoryState := { s' with released := rest }
    R (replaceRuntime a { a.host.runtime with heap := hp, trace := a.host.runtime.trace.push e }) b' :=
  store.silent hRelKeep hObs

private theorem answerIn_observe_none (s : MemoryState) (w : Nat) (c : Content) :
    (match answerIn s w c with | .ok _ _ _ obs => obs | _ => none) = none := by
  cases c with
  | erased | scalar _ | tagged _ _ => rfl
  | leaf o =>
    simp only [answerIn, Primitives.place]
    cases allocateIn (allocateLeaf · o) s.released s with
    | ok _ => rfl
    | error _ =>
      dsimp only
      by_cases hL : wordModulus - s.heapCursor < cellBytes o <;> simp [hL]

private theorem typed_answerIn_observe_none (P : Prop) {d : Decidable P}
    (s : MemoryState) (w : Nat) (c : Content) :
    (match (@ite _ P d (answerIn s w c) (.refuse "no related typed arguments")) with
     | .ok _ _ _ obs => obs | _ => none) = none := by
  cases d with
  | isTrue _ => exact answerIn_observe_none s w c
  | isFalse _ => rfl

private theorem allocateNatural_released_eq_of_takeNone
    {s s' : MemoryState} {rest' : ReleasedBlockIndex} {addr' : Word32} {nVal : Nat}
    (hLarge : maxImmediatePayload < nVal) (hLt64 : nVal < UInt64.size)
    (hTakeNone : ReleasedBlockIndex.takeExact s.released 40 = none)
    (hAl : allocateIn (allocateNatural · nVal) s.released s = .ok (s', rest', addr')) :
    rest' = s.released := by
  have hPair : limbPairValue (UInt64.ofNat nVal).toUInt32 (UInt64.ofNat nVal >>> 32).toUInt32 = nVal := by
    unfold limbPairValue
    rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' hLt64]
    change nVal % 4294967296 + 4294967296 * ((nVal >>> (32 % 64)) % 4294967296) = nVal
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (32 % 64) = 4294967296 by decide]
    have : nVal < 4294967296 * 4294967296 := hLt64
    omega
  have hSpec := oneLimbNatural_objectWriteSpec
    (low := (UInt64.ofNat nVal).toUInt32) (high := (UInt64.ofNat nVal >>> 32).toUInt32)
    (by rw [hPair]; exact hLarge)
  rw [← hPair] at hAl
  obtain ⟨t0, hOp0, hCur0, _⟩ := hSpec.alloc_ok .initial
    MemoryState.initial_frontierInvariant (Nat.le_refl _) (by decide)
  unfold allocateIn at hAl; dsimp only at hAl
  rw [hOp0] at hAl; dsimp only at hAl; rw [hCur0] at hAl
  simp only [MemoryState.initial, Nat.add_sub_cancel_left, hTakeNone] at hAl
  cases hA1 : allocateNatural s (limbPairValue (UInt64.ofNat nVal).toUInt32 (UInt64.ofNat nVal >>> 32).toUInt32) with
  | error _ => rw [hA1] at hAl; cases hAl
  | ok _ =>
    rw [hA1] at hAl
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAl
    exact hAl.2.1.symm

private theorem alloc_noOomBounded {n : Wasm.Module} {V : Type}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full cut : Store Unit → Prop}
    {ends : Store Host → Prop} {start g : Nat}
    (alloc : Allocating n R view full ends start g)
    {a0 a' : Store Host} {b0 : Store Unit} {s' : MemoryState} {nVal : Nat} {addr0 : Word32}
    (rel0 : R a0 b0)
    (hLarge : maxImmediatePayload < nVal) (hLt64 : nVal < UInt64.size)
    (hTake : ReleasedBlockIndex.takeExact a0.host.runtime.heap.released 40 = none)
    (hOomCond : UInt32.size ≤ a0.host.runtime.heap.heapCursor + 40 ∨
      b0.mem.pages < pagesFor (a0.host.runtime.heap.heapCursor + 40) ∧
        b0.memoryCap n 0 < pagesFor (a0.host.runtime.heap.heapCursor + 40))
    (hAlloc : allocateIn (allocateNatural · nVal) a0.host.runtime.heap.released a0.host.runtime.heap =
      .ok (s', a0.host.runtime.heap.released, addr0))
    (hCurMatch : a'.host.runtime.heap.heapCursor = s'.heapCursor)
    (hRes : (a'.host.runtime.heap.heapCursor < UInt32.size ∧ b0.memoryCap n 0 = 65536) ∨
      cut (setFrontierStore b0 g ResidentAllocator.oomFrontierMark)) :
    cut (setFrontierStore b0 g ResidentAllocator.oomFrontierMark) := by
  rcases hRes with ⟨hPostCur, hCap65⟩ | hCut
  · exfalso
    have hCurEq := allocateNatural_bump_cursor (alloc.frontier rel0) hLarge hLt64 hTake hAlloc
    have hEnd : a0.host.runtime.heap.heapCursor + 40 < UInt32.size := by omega
    rcases hOomCond with hGe | ⟨_, hCapLt⟩
    · omega
    · have hPagesLe : pagesFor (a0.host.runtime.heap.heapCursor + 40) ≤ 65536 := by
        unfold pagesFor wasmPageBytes
        have hU : UInt32.size = 4294967296 := rfl
        omega
      omega
  · exact hCut

/-- **Complete `Operates` for ALL 3 allocating `AllocNatConv` ops (`UInt32.toNat`,
`UInt64.toNat`, and inline `USize.toNat`) targeting `tableHostIn` — ZERO extra premises!** -/
theorem allocOperates :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ AllocTyped m n)
      allocMake (fun t => match t with
        | .declaration n => if n == ``USize.toNat then [inlineToNatLocal, inlineToNatResultLocal] else []
        | .runtime _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  have key : row.key = .external nm := by
    have eq' : targetOf art.source row = .declaration nm := eq
    unfold targetOf at eq'
    split at eq'
    · next h => cases eq'; exact h
    · cases eq'
  have teq : t = .declaration nm := eq
  rw [teq] at made
  obtain ⟨a, hDeclEq, hCallCode, rfl⟩ := made
  cases CallTarget.declaration.inj hDeclEq
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  have hSig := alloc_import_sig site.program site.compiled typed (Array.mem_of_getElem? srcAt) key
  obtain ⟨types, resKind?, hostRow, hTypes, hResEq, _, hHostAt, hFnEq⟩ :=
    Concrete.resolveHostsIn_external_at site.resolved orig key
  have hResKind : resKind? = some .tobject := by
    cases resKind? with
    | none => rw [hSig.2.1] at hResEq; cases hResEq
    | some rk =>
      rw [hSig.2.1] at hResEq
      have hInj := Array.mk.inj hResEq
      cases List.cons.inj hInj |>.1
      rfl
  subst hResKind
  set op : ExternalOperation := {
    name := a.declName
    paramTypes := types.params
    resultType := types.result
    signature := row.signature
    isPanicCore := types.isPanicCore }
  have hHostEnv : hosts.env.funcs[l]? = some (externalFn op .tobject) := by
    simp only [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hHostAt, Option.map_some, hFnEq, op]
  have hOrd : types.isPanicCore = false := hSig.2.2 types hTypes
  obtain ⟨hf', hEnv'At, hModeRet, hModeTrap⟩ := mode.row hHostEnv
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have hEmitted : Emitted n := translated_emitted site.bytes
  have hMem32 : n.memIs64 = false := by
    simp [n, translated, Wasm.Module.memIs64, site.frontier.memory]
  have hImpEq : imp = FirTalos.importDecl row :=
    (Option.some.inj ((FirTalos.Concrete.adaptedImport_at hosted.adaptedFromSource orig).symm.trans at_)).symm
  have hImpParams : imp.params.length = 1 := by
    rw [hImpEq]; simp [FirTalos.importDecl, hSig.1]
  have hImpResults : imp.results.length = 1 := by
    rw [hImpEq]; simp [FirTalos.importDecl, hSig.2.1]
  -- Split between the 2 single-call ops (`UInt32.toNat`, `UInt64.toNat`) and inline `USize.toNat`
  cases a with
  | uint32ToNat =>
    have hSingle : c (.declaration ``UInt32.toNat) = [.call (.declaration ResidentFixedWidth.uint32ToNatFunction.name)] :=
      hCallCode
    obtain ⟨fnIdx, rfl, hFnIdx⟩ :=
      compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hSingle
    obtain ⟨allocIdx, oneIdx, makeIdx, gAlloc, gOne, gMake, gFn,
      hAllocCall, hAllocAd, hAllocRow, hOneCall, hOneAd, hOneRow,
      hMakeCall, hMakeAd, hMakeRow, hFnAd, hFnRow⟩ :=
      alloc_helpers_of_moved site.bytes site.frontier .uint32ToNat moved hFnIdx
    have hFnNotImp : n.imports[fnIdx]? = none := by rw [hClosed]; rfl
    have hFnFnd : n.funcs[fnIdx - n.imports.length]? = some gFn := by rw [hClosed]; simpa using hFnRow
    refine operation_helper (m := hosted.adapted.wasmModule) (n := n) (env := env')
      hClosed hEmitted hFnRow at_ hEnv'At ?_ ?_
    · -- Returns branch (`UInt32.toNat`)
      intro stA stA' b args vs tail rel hInv'
      obtain ⟨hInv, hResource⟩ := hModeRet rel hInv'
      have hPin := store.pinned rel
      have hClean := store.clean rel
      simp only [externalFn, externalStep] at hInv
      cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
      | error _ => simp [hDec, trap] at hInv
      | ok lanes =>
        rw [hDec] at hInv
        simp only [ConcreteExternalImpl.invoke] at hInv
        cases hCall : stA.host.externals.call
            (concreteExternalRequest op .tobject lanes.toArray) stA.host.runtime with
        | error _ => simp [hCall, trap] at hInv
        | ok resp =>
          rw [hCall] at hInv
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hInv
          split at hInv
          · simp only [HostResult.Return.injEq] at hInv
            obtain ⟨rfl, rfl⟩ := hInv
            -- Decode `args = [.i32 w]`
            have hArgU32 : ∃ w : UInt32, args = [.i32 w] ∧ lanes = [.word32 (Word32.ofUInt32 w)] := by
              rw [show op.signature.params = #[.uint32] from hSig.1] at hDec
              cases args with
              | nil => simp [decodePhysicalLanes] at hDec
              | cons v0 rest =>
                cases rest with
                | cons _ _ =>
                  simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hDec
                  cases h1 : decodePhysicalLane .uint32 v0 with
                  | error e1 => rw [h1] at hDec; cases e1 <;> simp at hDec
                  | ok _ => simp [h1] at hDec
                | nil =>
                  cases v0 with
                  | i32 w =>
                    simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                      Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
                    exact ⟨w, rfl, hDec.symm⟩
                  | _ =>
                    simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                      Bind.bind, Except.bind] at hDec
                    cases hDec
            obtain ⟨w, rfl, rfl⟩ := hArgU32
            rw [hPin] at hCall
            simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true,
              ↓reduceIte, ExternalOracleReply, typedTarget, op, AllocNatConv.declName] at hCall
            by_cases hTC : TypedCall mod tables ``UInt32.toNat
                (#[.word32 (Word32.ofUInt32 w)].map ConcreteValue.ofLaneValue) stA.host.runtime.heap
            · simp only [hTC, ↓reduceIte] at hCall
              have hHostVal := decode_alloc_tableHostIn site.program typed (.uint32 w) w.toNat rfl
                stA.host.runtime.heap stA.host.runtime.world
              simp only [AllocNatConv.declName] at hHostVal
              have hMapEq : (#[.word32 (Word32.ofUInt32 w)].map ConcreteValue.ofLaneValue : Array ConcreteValue) = #[lane (.uint32 w)] := by
                simp [ConcreteValue.ofLaneValue, lane]
              rw [hMapEq, hHostVal] at hCall
              have hObsNone : hostedServices.observe (typedTarget mod tables (tableHostIn mod))
                  ((concreteExternalRequest op .tobject #[.word32 (Word32.ofUInt32 w)]).event
                    stA.host.runtime.heap stA.host.runtime.world resp.value resp.world) = none := by
                simp only [hostedServices, concreteExternalRequest, ConcreteExternalRequest.event,
                  hOrd, Bool.false_eq_true, ↓reduceIte, typedTarget, op, AllocNatConv.declName, hMapEq, hHostVal]
                exact typed_answerIn_observe_none _ _ _ _
              by_cases hLow : w.toNat < 2147483648
              · -- Immediate arm
                have hLe : w.toNat ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
                have hGive : Leaf.give w.toNat = .tagged w.toNat hLe := by
                  simp [Leaf.give, hLe]
                rw [hGive] at hCall
                simp only [answerIn, answer, Except.ok.injEq] at hCall
                cases resp; cases hCall
                have hRun := uint32ToNat_low (b := b) (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd hLow
                refine .inl ?_
                obtain ⟨N, hN⟩ := hRun
                refine ⟨N, fun fuel hf => ?_⟩
                obtain ⟨outVs, rb, hR, rfl, hOut⟩ := hN fuel hf
                refine ⟨outVs, rb, hR, by rw [hOut, hImpResults]; rfl, ?_⟩
                exact store.silent rel hObsNone
              · -- Allocating arm (`2^31 ≤ w.toNat`)
                have hGe : 2147483648 ≤ w.toNat := Nat.le_of_not_lt hLow
                have hLarge : maxImmediatePayload < limbPairValue w 0 := by
                  rw [limbPairValue_u32]; unfold maxImmediatePayload; omega
                have hNotLe : ¬ (w.toNat ≤ maxImmediatePayload) := by unfold maxImmediatePayload; omega
                have hGive : Leaf.give w.toNat = .leaf (.natural w.toNat) := by simp [Leaf.give, hNotLe]
                rw [hGive] at hCall
                simp only [answerIn, Primitives.place, allocateLeaf] at hCall
                rcases makeNatural_helperStore_outcome store hClosed hMem32
                    hAllocCall hAllocAd hAllocRow hOneCall hOneAd hOneRow hMakeAd hMakeRow
                    rel w 0 hLarge with
                  ⟨blk, rest, s', b', hAllocIn, hRelKeep, _, hMakeRun⟩ |
                  ⟨s', b', addr, hAddrVal, hAllocIn, hRelKeep, _, hMakeRun⟩ |
                  ⟨hTakeNone, hOomCond, hMakeOom⟩
                · -- Reuse
                  rw [limbPairValue_u32] at hAllocIn
                  rw [hAllocIn] at hCall
                  simp only [Except.ok.injEq] at hCall
                  cases resp; cases hCall
                  have hRun := uint32ToNat_high_of_makeNatural (tail := tail) hFnAd hMakeCall
                    hFnNotImp hFnFnd hGe (hMakeRun [])
                  refine .inl ?_
                  obtain ⟨N, hN⟩ := hRun
                  refine ⟨N, fun fuel hf => ?_⟩
                  obtain ⟨outVs, rb, hR, rfl, hOut⟩ := hN fuel hf
                  refine ⟨outVs, rb, hR, by rw [hOut, hImpResults]; rfl, ?_⟩
                  exact alloc_post_rel store hRelKeep hObsNone
                · -- Bump
                  rw [limbPairValue_u32] at hAllocIn
                  rw [hAllocIn] at hCall
                  simp only [Except.ok.injEq] at hCall
                  cases resp; cases hCall
                  have hRun := uint32ToNat_high_of_makeNatural (tail := tail) hFnAd hMakeCall
                    hFnNotImp hFnFnd hGe (hMakeRun [])
                  refine .inl ?_
                  obtain ⟨N, hN⟩ := hRun
                  refine ⟨N, fun fuel hf => ?_⟩
                  obtain ⟨outVs, rb, hR, rfl, hOut⟩ := hN fuel hf
                  refine ⟨outVs, rb, hR, by rw [hOut, hImpResults]; rfl, ?_⟩
                  exact alloc_post_rel store hRelKeep hObsNone
                · -- OOM (target ran out before host)
                  cases hAl : allocateIn (allocateNatural · w.toNat)
                      stA.host.runtime.heap.released stA.host.runtime.heap with
                  | error _ =>
                    rw [hAl] at hCall; dsimp only at hCall
                    by_cases hL : wordModulus - stA.host.runtime.heap.heapCursor < cellBytes (.natural w.toNat) <;>
                      simp [hL] at hCall
                  | ok tri =>
                    obtain ⟨s', rest', addr'⟩ := tri
                    rw [hAl] at hCall
                    simp only [Except.ok.injEq] at hCall
                    cases resp; cases hCall
                    have hRestEq := allocateNatural_released_eq_of_takeNone
                      (by unfold maxImmediatePayload; omega) (Nat.lt_trans w.toNat_lt (by decide))
                      hTakeNone hAl
                    subst hRestEq
                    have hCut := alloc_noOomBounded store.allocating rel
                      (by unfold maxImmediatePayload; omega) (Nat.lt_trans w.toNat_lt (by decide))
                      hTakeNone hOomCond hAl rfl hResource
                    obtain ⟨N, hNOom⟩ := uint32ToNat_oom (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd
                      hGe (hMakeOom [])
                    exact .inr ⟨N, _, "unreachable", hNOom N (Nat.le_refl _), hCut, (store.allocating.oom rel).2⟩
            · simp only [hTC, ↓reduceIte] at hCall; cases hCall
          · simp [trap] at hInv
    · -- Traps branch (`UInt32.toNat`)
      intro stA stA' b args tail msg rel hTrap' ended
      obtain ⟨hTrap, hCut⟩ := hModeTrap rel hTrap' ended
      have hPin := store.pinned rel
      have hExh := store.exhausted stA' ended
      simp only [externalFn, externalStep] at hTrap
      cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
      | error e =>
        simp only [hDec, trap, HostResult.Trap.injEq] at hTrap
        obtain ⟨rfl, _⟩ := hTrap
        have hNR := decodePhysicalLanes_error_not_runtime hDec
        rcases hExh with ⟨req, hEq⟩ | ⟨w, hEq⟩
        · exact (hNR _ (Option.some.inj hEq)).elim
        · exact (hNR _ (Option.some.inj hEq)).elim
      | ok lanes =>
        rw [hDec] at hTrap
        simp only [ConcreteExternalImpl.invoke] at hTrap
        cases hCall : stA.host.externals.call
            (concreteExternalRequest op .tobject lanes.toArray) stA.host.runtime with
        | ok _ =>
          rw [hCall] at hTrap
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hTrap
          split at hTrap
          · cases hTrap
          · simp only [trap, HostResult.Trap.injEq] at hTrap
            obtain ⟨rfl, _⟩ := hTrap
            simp [HostedExhausted] at hExh
        | error e =>
          simp only [hCall, trap] at hTrap
          obtain ⟨rfl, _⟩ := HostResult.Trap.inj hTrap
          have hArgU32 : ∃ w : UInt32, args = [.i32 w] ∧ lanes = [.word32 (Word32.ofUInt32 w)] := by
            rw [show op.signature.params = #[.uint32] from hSig.1] at hDec
            cases args with
            | nil => simp [decodePhysicalLanes] at hDec
            | cons v0 rest =>
              cases rest with
              | cons _ _ =>
                simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hDec
                cases h1 : decodePhysicalLane .uint32 v0 with
                | error e1 => rw [h1] at hDec; cases e1 <;> simp at hDec
                | ok _ => simp [h1] at hDec
              | nil =>
                cases v0 with
                | i32 w =>
                  simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                    Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
                  exact ⟨w, rfl, hDec.symm⟩
                | _ =>
                  simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                    Bind.bind, Except.bind] at hDec
                  cases hDec
          obtain ⟨w, rfl, rfl⟩ := hArgU32
          rw [hPin] at hCall
          simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true,
            ↓reduceIte, ExternalOracleReply, typedTarget, op, AllocNatConv.declName] at hCall
          by_cases hTC : TypedCall mod tables ``UInt32.toNat
              (#[.word32 (Word32.ofUInt32 w)].map ConcreteValue.ofLaneValue) stA.host.runtime.heap
          · simp only [hTC, ↓reduceIte] at hCall
            have hHostVal := decode_alloc_tableHostIn site.program typed (.uint32 w) w.toNat rfl
              stA.host.runtime.heap stA.host.runtime.world
            simp only [AllocNatConv.declName] at hHostVal
            have hMapEq : (#[.word32 (Word32.ofUInt32 w)].map ConcreteValue.ofLaneValue : Array ConcreteValue) = #[lane (.uint32 w)] := by
                simp [ConcreteValue.ofLaneValue, lane]
            rw [hMapEq, hHostVal] at hCall
            by_cases hLow : w.toNat < 2147483648
            · have hLe : w.toNat ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
              simp [Leaf.give, hLe, answerIn, answer] at hCall
            · have hGe : 2147483648 ≤ w.toNat := Nat.le_of_not_lt hLow
              have hLarge : maxImmediatePayload < limbPairValue w 0 := by
                rw [limbPairValue_u32]; unfold maxImmediatePayload; omega
              have hNotLe : ¬ (w.toNat ≤ maxImmediatePayload) := by unfold maxImmediatePayload; omega
              have hGive : Leaf.give w.toNat = .leaf (.natural w.toNat) := by simp [Leaf.give, hNotLe]
              rw [hGive] at hCall
              simp only [answerIn, Primitives.place, allocateLeaf] at hCall
              rcases makeNatural_helperStore_outcome store hClosed hMem32
                  hAllocCall hAllocAd hAllocRow hOneCall hOneAd hOneRow hMakeAd hMakeRow
                  rel w 0 hLarge with
                ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, hMakeOom⟩
              · rw [limbPairValue_u32] at hAllocIn; rw [hAllocIn] at hCall; cases hCall
              · rw [limbPairValue_u32] at hAllocIn; rw [hAllocIn] at hCall; cases hCall
              · obtain ⟨N, hNOom⟩ := uint32ToNat_oom (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd
                  hGe (hMakeOom [])
                exact ⟨N, _, "unreachable", hNOom N (Nat.le_refl _), hCut, (store.allocating.oom rel).2⟩
          · simp only [hTC, ↓reduceIte] at hCall; cases hCall
            simp [HostedExhausted, ConcreteError.toTrap] at hExh
  | uint64ToNat =>
    have hSingle : c (.declaration ``UInt64.toNat) = [.call (.declaration ResidentFloat.uint64ToNatFunction.name)] :=
      hCallCode
    obtain ⟨fnIdx, rfl, hFnIdx⟩ :=
      compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hSingle
    obtain ⟨allocIdx, oneIdx, makeIdx, gAlloc, gOne, gMake, gFn,
      hAllocCall, hAllocAd, hAllocRow, hOneCall, hOneAd, hOneRow,
      hMakeCall, hMakeAd, hMakeRow, hFnAd, hFnRow⟩ :=
      alloc_helpers_of_moved site.bytes site.frontier .uint64ToNat moved hFnIdx
    have hFnNotImp : n.imports[fnIdx]? = none := by rw [hClosed]; rfl
    have hFnFnd : n.funcs[fnIdx - n.imports.length]? = some gFn := by rw [hClosed]; simpa using hFnRow
    have hMakeNotImp : n.imports[makeIdx]? = none := by rw [hClosed]; rfl
    have hMakeFnd : n.funcs[makeIdx - n.imports.length]? = some gMake := by rw [hClosed]; simpa using hMakeRow
    refine operation_helper (m := hosted.adapted.wasmModule) (n := n) (env := env')
      hClosed hEmitted hFnRow at_ hEnv'At ?_ ?_
    · -- Returns branch (`UInt64.toNat`)
      intro stA stA' b args vs tail rel hInv'
      obtain ⟨hInv, hResource⟩ := hModeRet rel hInv'
      have hPin := store.pinned rel
      have hClean := store.clean rel
      simp only [externalFn, externalStep] at hInv
      cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
      | error _ => simp [hDec, trap] at hInv
      | ok lanes =>
        rw [hDec] at hInv
        simp only [ConcreteExternalImpl.invoke] at hInv
        cases hCall : stA.host.externals.call
            (concreteExternalRequest op .tobject lanes.toArray) stA.host.runtime with
        | error _ => simp [hCall, trap] at hInv
        | ok resp =>
          rw [hCall] at hInv
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hInv
          split at hInv
          · simp only [HostResult.Return.injEq] at hInv
            obtain ⟨rfl, rfl⟩ := hInv
            have hArgU64 : ∃ w : UInt64, args = [.i64 w] ∧ lanes = [.word64 w] := by
              rw [show op.signature.params = #[.uint64] from hSig.1] at hDec
              cases args with
              | nil => simp [decodePhysicalLanes] at hDec
              | cons v0 rest =>
                cases rest with
                | cons _ _ =>
                  simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hDec
                  cases h1 : decodePhysicalLane .uint64 v0 with
                  | error e1 => rw [h1] at hDec; cases e1 <;> simp at hDec
                  | ok _ => simp [h1] at hDec
                | nil =>
                  cases v0 with
                  | i64 w =>
                    simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                      Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
                    exact ⟨w, rfl, hDec.symm⟩
                  | _ =>
                    simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                      Bind.bind, Except.bind] at hDec
                    cases hDec
            obtain ⟨w, rfl, rfl⟩ := hArgU64
            rw [hPin] at hCall
            simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true,
              ↓reduceIte, ExternalOracleReply, typedTarget, op, AllocNatConv.declName] at hCall
            by_cases hTC : TypedCall mod tables ``UInt64.toNat
                (#[.word64 w].map ConcreteValue.ofLaneValue) stA.host.runtime.heap
            · simp only [hTC, ↓reduceIte] at hCall
              have hHostVal := decode_alloc_tableHostIn site.program typed (.uint64 w) w.toNat rfl
                stA.host.runtime.heap stA.host.runtime.world
              simp only [AllocNatConv.declName] at hHostVal
              have hMapEq : (#[.word64 w].map ConcreteValue.ofLaneValue : Array ConcreteValue) = #[lane (.uint64 w)] := by
                simp [ConcreteValue.ofLaneValue, lane]
              rw [hMapEq, hHostVal] at hCall
              have hObsNone : hostedServices.observe (typedTarget mod tables (tableHostIn mod))
                  ((concreteExternalRequest op .tobject #[.word64 w]).event
                    stA.host.runtime.heap stA.host.runtime.world resp.value resp.world) = none := by
                simp only [hostedServices, concreteExternalRequest, ConcreteExternalRequest.event,
                  hOrd, Bool.false_eq_true, ↓reduceIte, typedTarget, op, AllocNatConv.declName, hMapEq, hHostVal]
                exact typed_answerIn_observe_none _ _ _ _
              by_cases hLow : w.toNat < 2147483648
              · have hLe : w.toNat ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
                have hGive : Leaf.give w.toNat = .tagged w.toNat hLe := by simp [Leaf.give, hLe]
                rw [hGive] at hCall
                simp only [answerIn, answer, Except.ok.injEq] at hCall
                cases resp; cases hCall
                have hHiZero : (w >>> 32).toUInt32 = 0 := by
                  apply UInt32.toNat_inj.mp
                  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
                  change (w.toNat >>> (32 % 64)) % 4294967296 = 0
                  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (32 % 64) = 4294967296 by decide]
                  omega
                have hLoNat : w.toUInt32.toNat = w.toNat := by
                  rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
                have hMakeImm := makeNatural_immediate (b := b) (tail := []) hMakeAd hOneCall hMakeNotImp hMakeFnd
                  (low := w.toUInt32) (by omega)
                have hPosPages : 0 < b.mem.pages := by
                  obtain ⟨tm, hRelTm, hMirTm⟩ := (store.allocating.store rel).memory
                  have hLeB : heapBase ≤ b.mem.pages * wasmPageBytes := by
                    have h1 := Nat.le_trans store.allocating.startBase (store.allocating.startLe rel)
                    have h2 : stA.host.runtime.heap.heapCursor ≤ tm.memory.size := by
                      rw [← hMirTm.cursor]; exact hMirTm.frontier.cursorInBounds
                    rw [← hRelTm.size_eq]; exact Nat.le_trans h1 h2
                  unfold heapBase wasmPageBytes at hLeB; omega
                have hRun := uint64ToNat_of_makeNatural (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd
                  (by rw [hHiZero]; simpa [hLoNat] using hMakeImm) hPosPages
                refine .inl ?_
                obtain ⟨N, hN⟩ := hRun
                refine ⟨N, fun fuel hf => ?_⟩
                obtain ⟨outVs, rb, hR, rfl, hOut⟩ := hN fuel hf
                refine ⟨outVs, rb, hR, by rw [hOut, hImpResults]; rfl, ?_⟩
                exact store.silent rel hObsNone
              · have hLarge : maxImmediatePayload < limbPairValue w.toUInt32 (w >>> 32).toUInt32 := by
                  rw [limbPairValue_u64]; unfold maxImmediatePayload; omega
                have hNotLe : ¬ (w.toNat ≤ maxImmediatePayload) := by unfold maxImmediatePayload; omega
                have hGive : Leaf.give w.toNat = .leaf (.natural w.toNat) := by simp [Leaf.give, hNotLe]
                rw [hGive] at hCall
                simp only [answerIn, Primitives.place, allocateLeaf] at hCall
                rcases makeNatural_helperStore_outcome store hClosed hMem32
                    hAllocCall hAllocAd hAllocRow hOneCall hOneAd hOneRow hMakeAd hMakeRow
                    rel w.toUInt32 (w >>> 32).toUInt32 hLarge with
                  ⟨blk, rest, s', b', hAllocIn, hRelKeep, hPosPages, hMakeRun⟩ |
                  ⟨s', b', addr, hAddrVal, hAllocIn, hRelKeep, hPosPages, hMakeRun⟩ |
                  ⟨hTakeNone, hOomCond, hMakeOom⟩
                · rw [limbPairValue_u64] at hAllocIn
                  rw [hAllocIn] at hCall
                  simp only [Except.ok.injEq] at hCall
                  cases resp; cases hCall
                  have hRun := uint64ToNat_of_makeNatural (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd
                    (hMakeRun []) hPosPages
                  refine .inl ?_
                  obtain ⟨N, hN⟩ := hRun
                  refine ⟨N, fun fuel hf => ?_⟩
                  obtain ⟨outVs, rb, hR, rfl, hOut⟩ := hN fuel hf
                  refine ⟨outVs, rb, hR, by rw [hOut, hImpResults]; rfl, ?_⟩
                  exact alloc_post_rel store hRelKeep hObsNone
                · rw [limbPairValue_u64] at hAllocIn
                  rw [hAllocIn] at hCall
                  simp only [Except.ok.injEq] at hCall
                  cases resp; cases hCall
                  have hRun := uint64ToNat_of_makeNatural (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd
                    (hMakeRun []) hPosPages
                  refine .inl ?_
                  obtain ⟨N, hN⟩ := hRun
                  refine ⟨N, fun fuel hf => ?_⟩
                  obtain ⟨outVs, rb, hR, rfl, hOut⟩ := hN fuel hf
                  refine ⟨outVs, rb, hR, by rw [hOut, hImpResults]; rfl, ?_⟩
                  exact alloc_post_rel store hRelKeep hObsNone
                · cases hAl : allocateIn (allocateNatural · w.toNat)
                      stA.host.runtime.heap.released stA.host.runtime.heap with
                  | error _ =>
                    rw [hAl] at hCall; dsimp only at hCall
                    by_cases hL : wordModulus - stA.host.runtime.heap.heapCursor < cellBytes (.natural w.toNat) <;>
                      simp [hL] at hCall
                  | ok tri =>
                    obtain ⟨s', rest', addr'⟩ := tri
                    rw [hAl] at hCall
                    simp only [Except.ok.injEq] at hCall
                    cases resp; cases hCall
                    have hRestEq := allocateNatural_released_eq_of_takeNone
                      (by unfold maxImmediatePayload; omega) w.toNat_lt hTakeNone hAl
                    subst hRestEq
                    have hCut := alloc_noOomBounded store.allocating rel
                      (by unfold maxImmediatePayload; omega) w.toNat_lt
                      hTakeNone hOomCond hAl rfl hResource
                    obtain ⟨N, hNOom⟩ := uint64ToNat_oom (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd
                      (hMakeOom [])
                    exact .inr ⟨N, _, "unreachable", hNOom N (Nat.le_refl _), hCut, (store.allocating.oom rel).2⟩
            · simp only [hTC, ↓reduceIte] at hCall; cases hCall
          · simp [trap] at hInv
    · -- Traps branch (`UInt64.toNat`)
      intro stA stA' b args tail msg rel hTrap' ended
      obtain ⟨hTrap, hCut⟩ := hModeTrap rel hTrap' ended
      have hPin := store.pinned rel
      have hExh := store.exhausted stA' ended
      simp only [externalFn, externalStep] at hTrap
      cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
      | error e =>
        simp only [hDec, trap, HostResult.Trap.injEq] at hTrap
        obtain ⟨rfl, _⟩ := hTrap
        have hNR := decodePhysicalLanes_error_not_runtime hDec
        rcases hExh with ⟨req, hEq⟩ | ⟨w, hEq⟩
        · exact (hNR _ (Option.some.inj hEq)).elim
        · exact (hNR _ (Option.some.inj hEq)).elim
      | ok lanes =>
        rw [hDec] at hTrap
        simp only [ConcreteExternalImpl.invoke] at hTrap
        cases hCall : stA.host.externals.call
            (concreteExternalRequest op .tobject lanes.toArray) stA.host.runtime with
        | ok _ =>
          rw [hCall] at hTrap
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hTrap
          split at hTrap
          · cases hTrap
          · simp only [trap, HostResult.Trap.injEq] at hTrap
            obtain ⟨rfl, _⟩ := hTrap
            simp [HostedExhausted] at hExh
        | error e =>
          simp only [hCall, trap] at hTrap
          obtain ⟨rfl, _⟩ := HostResult.Trap.inj hTrap
          have hArgU64 : ∃ w : UInt64, args = [.i64 w] ∧ lanes = [.word64 w] := by
            rw [show op.signature.params = #[.uint64] from hSig.1] at hDec
            cases args with
            | nil => simp [decodePhysicalLanes] at hDec
            | cons v0 rest =>
              cases rest with
              | cons _ _ =>
                simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hDec
                cases h1 : decodePhysicalLane .uint64 v0 with
                | error e1 => rw [h1] at hDec; cases e1 <;> simp at hDec
                | ok _ => simp [h1] at hDec
              | nil =>
                cases v0 with
                | i64 w =>
                  simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                    Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
                  exact ⟨w, rfl, hDec.symm⟩
                | _ =>
                  simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                    Bind.bind, Except.bind] at hDec
                  cases hDec
          obtain ⟨w, rfl, rfl⟩ := hArgU64
          rw [hPin] at hCall
          simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true,
            ↓reduceIte, ExternalOracleReply, typedTarget, op, AllocNatConv.declName] at hCall
          by_cases hTC : TypedCall mod tables ``UInt64.toNat
              (#[.word64 w].map ConcreteValue.ofLaneValue) stA.host.runtime.heap
          · simp only [hTC, ↓reduceIte] at hCall
            have hHostVal := decode_alloc_tableHostIn site.program typed (.uint64 w) w.toNat rfl
              stA.host.runtime.heap stA.host.runtime.world
            simp only [AllocNatConv.declName] at hHostVal
            have hMapEq : (#[.word64 w].map ConcreteValue.ofLaneValue : Array ConcreteValue) = #[lane (.uint64 w)] := by
                simp [ConcreteValue.ofLaneValue, lane]
            rw [hMapEq, hHostVal] at hCall
            by_cases hLow : w.toNat < 2147483648
            · have hLe : w.toNat ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
              simp [Leaf.give, hLe, answerIn, answer] at hCall
            · have hLarge : maxImmediatePayload < limbPairValue w.toUInt32 (w >>> 32).toUInt32 := by
                rw [limbPairValue_u64]; unfold maxImmediatePayload; omega
              have hNotLe : ¬ (w.toNat ≤ maxImmediatePayload) := by unfold maxImmediatePayload; omega
              have hGive : Leaf.give w.toNat = .leaf (.natural w.toNat) := by simp [Leaf.give, hNotLe]
              rw [hGive] at hCall
              simp only [answerIn, Primitives.place, allocateLeaf] at hCall
              rcases makeNatural_helperStore_outcome store hClosed hMem32
                  hAllocCall hAllocAd hAllocRow hOneCall hOneAd hOneRow hMakeAd hMakeRow
                  rel w.toUInt32 (w >>> 32).toUInt32 hLarge with
                ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, hMakeOom⟩
              · rw [limbPairValue_u64] at hAllocIn; rw [hAllocIn] at hCall; cases hCall
              · rw [limbPairValue_u64] at hAllocIn; rw [hAllocIn] at hCall; cases hCall
              · obtain ⟨N, hNOom⟩ := uint64ToNat_oom (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd
                  (hMakeOom [])
                exact ⟨N, _, "unreachable", hNOom N (Nat.le_refl _), hCut, (store.allocating.oom rel).2⟩
          · simp only [hTC, ↓reduceIte] at hCall; cases hCall
            simp [HostedExhausted, ConcreteError.toTrap] at hExh
  | usizeToNat =>
    -- Inline `ResidentUSize.toNatCallSiteRewrite` + cold `ResidentUSize.toNatFunction`!
    obtain ⟨src, gFn, target, labels, hSrcAt, hGMem, hPlaced, hTargetAt, hTargetIn, hRowCode⟩ := hit
    have extAt : FirTalos.findImportTarget? before (.declaration ``USize.toNat) = some l := by
      have prepAt := compiled_prepared_external_import_index site.compiled srcAt key
      unfold FirTalos.findImportTarget? at prepAt ⊢
      rw [site.imports.base]; exact prepAt
    cases target_of_external_slot extAt hTargetAt
    simp only [allocCallSiteCode, AllocNatConv.declName] at hCallCode
    rw [hCallCode] at hRowCode
    obtain ⟨valIdx, resIdx, helperIdx, hValFind, hResFind, hHelperIdx, rfl⟩ :=
      decode_toNatCallSite hRowCode
    have hCleanF := clean src (Array.mem_of_getElem? hSrcAt) (teq ▸ hTargetIn)
    have hClean : LocalsApart [inlineToNatLocal, inlineToNatResultLocal] src := by
      simpa [teq, AllocNatConv.declName] using hCleanF
    obtain ⟨hValGe, hValLt⟩ := findFVar_slot_in_extra site.bytes.valid hSrcAt hGMem hPlaced
      hClean (by simp) hValFind
    obtain ⟨hResGe, hResLt⟩ := findFVar_slot_in_extra site.bytes.valid hSrcAt hGMem hPlaced
      hClean (by simp) hResFind
    obtain ⟨allocIdx, oneIdx, makeIdx, gAlloc, gOne, gMake, gUSize,
      hAllocCall, hAllocAd, hAllocRow, hOneCall, hOneAd, hOneRow,
      hMakeCall, hMakeAd, hMakeRow, hFnAd, hFnRow⟩ :=
      alloc_helpers_of_moved site.bytes site.frontier .usizeToNat moved hHelperIdx
    have hFnNotImp : n.imports[helperIdx]? = none := by rw [hClosed]; rfl
    have hFnFnd : n.funcs[helperIdx - n.imports.length]? = some gUSize := by rw [hClosed]; simpa using hFnRow
    -- Shared helper for executing the 6-step prefix up to `.call helperIdx` on `≥ 2^31`
    refine ⟨?_, ?_⟩
    · -- Returns branch (inline `USize.toNat`)
      intro stA stA' b stS stS' stT fuel rel more done
      obtain ⟨vs, hInv', rfl⟩ := execOne_host at_ hEnv'At done
      obtain ⟨hInv, hResource⟩ := hModeRet rel hInv'
      have hPin := store.pinned rel
      have hCleanA := store.clean rel
      simp only [externalFn, externalStep] at hInv
      cases hDec : decodePhysicalLanes 0 op.signature.params.toList
          (stS.values.take imp.params.length).reverse with
      | error _ => simp [hDec, trap] at hInv
      | ok lanes =>
        rw [hDec] at hInv
        simp only [ConcreteExternalImpl.invoke] at hInv
        cases hCall : stA.host.externals.call
            (concreteExternalRequest op .tobject lanes.toArray) stA.host.runtime with
        | error _ => simp [hCall, trap] at hInv
        | ok resp =>
          rw [hCall] at hInv
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hInv
          split at hInv
          · simp only [HostResult.Return.injEq] at hInv
            obtain ⟨rfl, rfl⟩ := hInv
            cases hVals : stS.values with
            | nil =>
              rw [show op.signature.params = #[.usize] from hSig.1, hVals] at hDec
              simp [decodePhysicalLanes] at hDec
            | cons v0 tail =>
              have hTake : (v0 :: tail).take imp.params.length = [v0] := by rw [hImpParams]; rfl
              have hDrop : (v0 :: tail).drop imp.params.length = tail := by rw [hImpParams]; rfl
              rw [show op.signature.params = #[.usize] from hSig.1, hVals, hTake, List.reverse_singleton] at hDec
              cases v0 with
              | i32 w =>
                simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                  Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
                subst hDec
                rw [hPin] at hCall
                simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true,
                  ↓reduceIte, ExternalOracleReply, typedTarget, op, AllocNatConv.declName] at hCall
                by_cases hTC : TypedCall mod tables ``USize.toNat
                    (#[.word32 (Word32.ofUInt32 w)].map ConcreteValue.ofLaneValue) stA.host.runtime.heap
                · simp only [hTC, ↓reduceIte] at hCall
                  have hHostVal := decode_alloc_tableHostIn site.program typed (.usize w.toBitVec) w.toNat rfl
                    stA.host.runtime.heap stA.host.runtime.world
                  simp only [AllocNatConv.declName] at hHostVal
                  have hMapEq : (#[.word32 (Word32.ofUInt32 w)].map ConcreteValue.ofLaneValue : Array ConcreteValue) = #[lane (.usize w.toBitVec)] := by
                    simp [ConcreteValue.ofLaneValue, lane]
                  rw [hMapEq, hHostVal] at hCall
                  have hObsNone : hostedServices.observe (typedTarget mod tables (tableHostIn mod))
                      ((concreteExternalRequest op .tobject #[.word32 (Word32.ofUInt32 w)]).event
                        stA.host.runtime.heap stA.host.runtime.world resp.value resp.world) = none := by
                    simp only [hostedServices, concreteExternalRequest, ConcreteExternalRequest.event,
                      hOrd, Bool.false_eq_true, ↓reduceIte, typedTarget, op, AllocNatConv.declName, hMapEq, hHostVal]
                    exact typed_answerIn_observe_none _ _ _ _
                  have hTVals : stT.values = .i32 w :: tail := by rw [more.values, hVals]
                  obtain ⟨t1, hSetVal, hGetVal1, _, hMore1⟩ :=
                    more.setExtra (idx := valIdx) (v := .i32 w) hValGe hValLt
                  have hGetVal1' (vs' : List Value) : ({ t1 with values := vs' }).get valIdx = some (.i32 w) := by
                    simpa [Locals.get] using hGetVal1
                  have hStepSetVal : execOne 1 n b stT (.localSet valIdx) {} =
                      .Fallthrough b { t1 with values := tail } := by
                    rw [execOne.eq_def]; dsimp only; rw [hTVals]; dsimp only; rw [hSetVal]
                  have hStepGetVal (vs' : List Value) : execOne 1 n b { t1 with values := vs' } (.localGet valIdx) {} =
                      .Fallthrough b { t1 with values := .i32 w :: vs' } := by
                    rw [execOne.eq_def]; dsimp only; rw [hGetVal1']
                  have hStepConst (c : UInt32) (vs' : List Value) :
                      execOne 1 n b { t1 with values := vs' } (.const c) {} =
                        .Fallthrough b { t1 with values := .i32 c :: vs' } := by
                    rw [execOne.eq_def]
                  have hStepLtU : execOne 1 n b { t1 with values := .i32 2147483648 :: .i32 w :: tail } .ltU {} =
                      .Fallthrough b { t1 with values := .i32 (if w < 2147483648 then 1 else 0) :: tail } := by
                    rw [execOne.eq_def]
                  by_cases hLow : w.toNat < 2147483648
                  · -- Fast inline immediate arm (`w < 2^31`)
                    have hLe : w.toNat ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
                    have hGive : Leaf.give w.toNat = .tagged w.toNat hLe := by simp [Leaf.give, hLe]
                    rw [hGive] at hCall
                    simp only [answerIn, answer, Except.ok.injEq] at hCall
                    cases resp; cases hCall
                    set encW : UInt32 := UInt32.ofNat (Word32.encodeImmediate w.toNat hLe).value
                    obtain ⟨t2, hSetRes, hGetRes2, _, hMore2⟩ :=
                      hMore1.setExtra (idx := resIdx) (v := .i32 encW) hResGe hResLt
                    have hSetResPush := set?_withValues (.i32 encW :: tail) hSetRes
                    have hGetRes2' (vs' : List Value) : ({ t2 with values := vs' }).get resIdx = some (.i32 encW) := by
                      simpa [Locals.get] using hGetRes2
                    have hBoxEq : UInt32.ofNat ((UInt64.ofNat ((w <<< (1 % 32)) ||| (1 : UInt32)).toNat).toNat % 2 ^ 32) =
                        encW := by
                      apply UInt32.toNat_inj.mp
                      rw [UInt32.toNat_ofNat', UInt64.toNat_ofNat_of_lt' (Nat.lt_trans ((w <<< (1 % 32)) ||| (1 : UInt32)).toNat_lt (by decide))]
                      have hLt1 := ((w <<< (1 % 32)) ||| (1 : UInt32)).toNat_lt
                      rw [Nat.mod_eq_of_lt (by change _ < 4294967296; omega),
                        Nat.mod_eq_of_lt (by change _ < 4294967296; omega)]
                      have hShl : (w <<< (1 % 32)).toNat = 2 * w.toNat := by
                        rw [show (1 % 32 : UInt32) = 1 from rfl, UInt32.toNat_shiftLeft]
                        change (w.toNat <<< 1) % 4294967296 = 2 * w.toNat
                        rw [Nat.shiftLeft_eq]; omega
                      have hOr : ((w <<< (1 % 32)) ||| (1 : UInt32)).toNat = 2 * w.toNat + 1 := by
                        rw [UInt32.toNat_or, hShl]
                        change (2 * w.toNat) ||| 1 = 2 * w.toNat + 1
                        apply Nat.eq_of_testBit_eq
                        intro idx
                        rw [Nat.testBit_or]
                        cases idx with
                        | zero =>
                          simp only [Nat.testBit_zero]
                          have hMod : (2 * w.toNat + 1) % 2 = 1 := by omega
                          rw [hMod]; simp
                        | succ idx' =>
                          have h1 : (1 : Nat).testBit (idx' + 1) = false := by
                            rw [Nat.testBit_succ]; simp
                          rw [h1, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ,
                            show (2 * w.toNat) / 2 = w.toNat by omega,
                            show (2 * w.toNat + 1) / 2 = w.toNat by omega]
                      rw [hOr]
                      simp only [encW, Word32.encodeImmediate]
                      rw [UInt32.toNat_ofNat_of_lt' (by change w.toNat * 2 + 1 < 4294967296; omega)]
                      omega
                    refine .inl ⟨b, { t2 with values := .i32 encW :: tail }, store.silent rel hObsNone, ?_, ?_⟩
                    · rw [hImpResults, List.take_one, List.head?_cons, Option.toList_some, hDrop]
                      exact hMore2.withValues (.i32 encW :: tail)
                    · intro rest frames
                      have hWLt : w < 2147483648 := UInt32.lt_iff_toNat_lt.mpr hLow
                      simp only [usizeToNatInlineProgram, List.cons_append, List.nil_append]
                      apply walk_step_before (.atomic (by trivial) hStepSetVal) rfl
                      apply walk_step_before (.atomic (by trivial) (hStepGetVal tail)) rfl
                      apply walk_step_before (.atomic (by trivial) (hStepConst 2147483648 _)) rfl
                      apply walk_step_before (.atomic (by trivial) hStepLtU) rfl
                      rw [ite_eq_left hWLt]
                      apply walk_step_before (.enterIffThen (by decide)) rfl
                      simp only [List.drop_zero]
                      apply walk_step_before (.atomic (by trivial) (hStepGetVal tail)) rfl
                      apply walk_step_before (.atomic (by trivial) (hStepConst 1 _)) rfl
                      have hShl : execOne 1 n b { t1 with values := .i32 1 :: .i32 w :: tail } .shl {} =
                          .Fallthrough b { t1 with values := .i32 (w <<< (1 % 32)) :: tail } := by
                        rw [execOne.eq_def]
                      apply walk_step_before (.atomic (by trivial) hShl) rfl
                      apply walk_step_before (.atomic (by trivial) (hStepConst 1 _)) rfl
                      have hOr : execOne 1 n b { t1 with values := .i32 1 :: .i32 (w <<< (1 % 32)) :: tail } .or {} =
                          .Fallthrough b { t1 with values := .i32 ((w <<< (1 % 32)) ||| (1 : UInt32)) :: tail } := by
                        rw [execOne.eq_def]
                      apply walk_step_before (.atomic (by trivial) hOr) rfl
                      have hExt : execOne 1 n b { t1 with values := .i32 ((w <<< (1 % 32)) ||| (1 : UInt32)) :: tail } .extendUI32 {} =
                          .Fallthrough b { t1 with values := .i64 (UInt64.ofNat ((w <<< (1 % 32)) ||| (1 : UInt32)).toNat) :: tail } := by
                        rw [execOne.eq_def]
                      apply walk_step_before (.atomic (by trivial) hExt) rfl
                      have hWrp : execOne 1 n b { t1 with values := .i64 (UInt64.ofNat ((w <<< (1 % 32)) ||| (1 : UInt32)).toNat) :: tail } .wrapI64 {} =
                          .Fallthrough b { t1 with values := .i32 encW :: tail } := by
                        rw [execOne.eq_def]; dsimp only; rw [hBoxEq]
                      apply walk_step_before (.atomic (by trivial) hWrp) rfl
                      have hSetResStep : execOne 1 n b { t1 with values := .i32 encW :: tail } (.localSet resIdx) {} =
                          .Fallthrough b { t2 with values := tail } := by
                        rw [execOne.eq_def]; dsimp only; rw [hSetResPush]
                      apply walk_step_before (.atomic (by trivial) hSetResStep) rfl
                      apply walk_step_before .leaveLabel rfl
                      have hGetResStep : execOne 1 n b { t2 with values := tail } (.localGet resIdx) {} =
                          .Fallthrough b { t2 with values := .i32 encW :: tail } := by
                        rw [execOne.eq_def]; dsimp only; rw [hGetRes2']
                      exact .one (.atomic (by trivial) hGetResStep)
                  · -- Cold allocating arm (`w ≥ 2^31`)
                    have hGe : 2147483648 ≤ w.toNat := Nat.le_of_not_lt hLow
                    have hNotLt : ¬ (w < 2147483648) := by
                      rw [UInt32.lt_iff_toNat_lt]; change ¬ (w.toNat < 2147483648); omega
                    have hLarge : maxImmediatePayload < limbPairValue w 0 := by
                      rw [limbPairValue_u32]; unfold maxImmediatePayload; omega
                    have hNotLe : ¬ (w.toNat ≤ maxImmediatePayload) := by unfold maxImmediatePayload; omega
                    have hGive : Leaf.give w.toNat = .leaf (.natural w.toNat) := by simp [Leaf.give, hNotLe]
                    rw [hGive] at hCall
                    simp only [answerIn, Primitives.place, allocateLeaf] at hCall
                    rcases makeNatural_helperStore_outcome store hClosed hMem32
                        hAllocCall hAllocAd hAllocRow hOneCall hOneAd hOneRow hMakeAd hMakeRow
                        rel w 0 hLarge with
                      ⟨blk, rest, s', b', hAllocIn, hRelKeep, _, hMakeRun⟩ |
                      ⟨s', b', addr, hAddrVal, hAllocIn, hRelKeep, _, hMakeRun⟩ |
                      ⟨hTakeNone, hOomCond, hMakeOom⟩
                    · -- Reuse
                      rw [limbPairValue_u32] at hAllocIn
                      rw [hAllocIn] at hCall
                      simp only [Except.ok.injEq] at hCall
                      cases resp; cases hCall
                      set resW : UInt32 := UInt32.ofNat blk.address.value
                      obtain ⟨t2, hSetRes, hGetRes2, _, hMore2⟩ :=
                        hMore1.setExtra (idx := resIdx) (v := .i32 resW) hResGe hResLt
                      have hSetResPush := set?_withValues (.i32 resW :: tail) hSetRes
                      have hGetRes2' (vs' : List Value) : ({ t2 with values := vs' }).get resIdx = some (.i32 resW) := by
                        simpa [Locals.get] using hGetRes2
                      have hRun := usizeToNat_high_of_makeNatural (tail := tail) hFnAd hMakeCall
                        hFnNotImp hFnFnd hGe (hMakeRun [])
                      obtain ⟨N, hN⟩ := hRun
                      obtain ⟨outVs, rb, hRunOk, hRbEq, hOutEq⟩ := hN N (Nat.le_refl _)
                      rw [hOutEq] at hRunOk
                      refine .inl ⟨b', { t2 with values := .i32 resW :: tail },
                        alloc_post_rel store hRelKeep hObsNone, ?_, ?_⟩
                      · rw [hImpResults, List.take_one, List.head?_cons, Option.toList_some, hDrop]
                        exact hMore2.withValues (.i32 resW :: tail)
                      · intro rest' frames
                        simp only [usizeToNatInlineProgram, List.cons_append, List.nil_append]
                        apply walk_step_before (.atomic (by trivial) hStepSetVal) rfl
                        apply walk_step_before (.atomic (by trivial) (hStepGetVal tail)) rfl
                        apply walk_step_before (.atomic (by trivial) (hStepConst 2147483648 _)) rfl
                        apply walk_step_before (.atomic (by trivial) hStepLtU) rfl
                        rw [ite_eq_right hNotLt]
                        apply walk_step_before .enterIffElse rfl
                        simp only [List.drop_zero]
                        apply walk_step_before (.atomic (by trivial) (hStepGetVal tail)) rfl
                        have hCW := walk_call_any (view := view)
                          (s := { t1 with values := .i32 w :: tail })
                          (rest := [.localSet resIdx])
                          (frames := .label 0 tail (.localGet resIdx :: rest') :: frames)
                          hClosed hEmitted (hRbEq ▸ hRunOk)
                        refine walk_trans_after hCW (.inr rfl) ?_
                        have hSetResStep : execOne 1 n b' { t1 with values := .i32 resW :: tail } (.localSet resIdx) {} =
                            .Fallthrough b' { t2 with values := tail } := by
                          rw [execOne.eq_def]; dsimp only; rw [hSetResPush]
                        apply walk_step_before (.atomic (by trivial) hSetResStep) rfl
                        apply walk_step_before .leaveLabel rfl
                        have hGetResStep : execOne 1 n b' { t2 with values := tail } (.localGet resIdx) {} =
                            .Fallthrough b' { t2 with values := .i32 resW :: tail } := by
                          rw [execOne.eq_def]; dsimp only; rw [hGetRes2']
                        exact .one (.atomic (by trivial) hGetResStep)
                    · -- Bump
                      rw [limbPairValue_u32] at hAllocIn
                      rw [hAllocIn] at hCall
                      simp only [Except.ok.injEq] at hCall
                      cases resp; cases hCall
                      set resW : UInt32 := UInt32.ofNat addr.value
                      obtain ⟨t2, hSetRes, hGetRes2, _, hMore2⟩ :=
                        hMore1.setExtra (idx := resIdx) (v := .i32 resW) hResGe hResLt
                      have hSetResPush := set?_withValues (.i32 resW :: tail) hSetRes
                      have hGetRes2' (vs' : List Value) : ({ t2 with values := vs' }).get resIdx = some (.i32 resW) := by
                        simpa [Locals.get] using hGetRes2
                      have hRun := usizeToNat_high_of_makeNatural (tail := tail) hFnAd hMakeCall
                        hFnNotImp hFnFnd hGe (hMakeRun [])
                      obtain ⟨N, hN⟩ := hRun
                      obtain ⟨outVs, rb, hRunOk, hRbEq, hOutEq⟩ := hN N (Nat.le_refl _)
                      rw [hOutEq] at hRunOk
                      refine .inl ⟨b', { t2 with values := .i32 resW :: tail },
                        alloc_post_rel store hRelKeep hObsNone, ?_, ?_⟩
                      · rw [hImpResults, List.take_one, List.head?_cons, Option.toList_some, hDrop]
                        exact hMore2.withValues (.i32 resW :: tail)
                      · intro rest' frames
                        simp only [usizeToNatInlineProgram, List.cons_append, List.nil_append]
                        apply walk_step_before (.atomic (by trivial) hStepSetVal) rfl
                        apply walk_step_before (.atomic (by trivial) (hStepGetVal tail)) rfl
                        apply walk_step_before (.atomic (by trivial) (hStepConst 2147483648 _)) rfl
                        apply walk_step_before (.atomic (by trivial) hStepLtU) rfl
                        rw [ite_eq_right hNotLt]
                        apply walk_step_before .enterIffElse rfl
                        simp only [List.drop_zero]
                        apply walk_step_before (.atomic (by trivial) (hStepGetVal tail)) rfl
                        have hCW := walk_call_any (view := view)
                          (s := { t1 with values := .i32 w :: tail })
                          (rest := [.localSet resIdx])
                          (frames := .label 0 tail (.localGet resIdx :: rest') :: frames)
                          hClosed hEmitted (hRbEq ▸ hRunOk)
                        refine walk_trans_after hCW (.inr rfl) ?_
                        have hSetResStep : execOne 1 n b' { t1 with values := .i32 resW :: tail } (.localSet resIdx) {} =
                            .Fallthrough b' { t2 with values := tail } := by
                          rw [execOne.eq_def]; dsimp only; rw [hSetResPush]
                        apply walk_step_before (.atomic (by trivial) hSetResStep) rfl
                        apply walk_step_before .leaveLabel rfl
                        have hGetResStep : execOne 1 n b' { t2 with values := tail } (.localGet resIdx) {} =
                            .Fallthrough b' { t2 with values := .i32 resW :: tail } := by
                          rw [execOne.eq_def]; dsimp only; rw [hGetRes2']
                        exact .one (.atomic (by trivial) hGetResStep)
                    · -- OOM (target ran out before host)
                      cases hAl : allocateIn (allocateNatural · w.toNat)
                          stA.host.runtime.heap.released stA.host.runtime.heap with
                      | error _ =>
                    rw [hAl] at hCall; dsimp only at hCall
                    by_cases hL : wordModulus - stA.host.runtime.heap.heapCursor < cellBytes (.natural w.toNat) <;>
                      simp [hL] at hCall
                      | ok tri =>
                        obtain ⟨s', rest', addr'⟩ := tri
                        rw [hAl] at hCall
                        simp only [Except.ok.injEq] at hCall
                        cases resp; cases hCall
                        have hRestEq := allocateNatural_released_eq_of_takeNone
                          (by unfold maxImmediatePayload; omega) (Nat.lt_trans w.toNat_lt (by decide))
                          hTakeNone hAl
                        subst hRestEq
                        have hCut := alloc_noOomBounded store.allocating rel
                          (by unfold maxImmediatePayload; omega) (Nat.lt_trans w.toNat_lt (by decide))
                          hTakeNone hOomCond hAl rfl hResource
                        obtain ⟨N, hNOom⟩ := usizeToNat_oom (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd
                          hGe (hMakeOom [])
                        refine .inr fun rest' frames => ?_
                        obtain ⟨last, ⟨cnt, path⟩, trap⟩ := run_traps
                          (s := { t1 with values := .i32 w :: tail })
                          (rest := [.localSet resIdx])
                          (frames := .label 0 tail (.localGet resIdx :: rest') :: frames)
                          hEmitted (hNOom N (Nat.le_refl _))
                        refine ⟨last, _, "unreachable", ⟨cnt + 6, ?_⟩, trap, hCut, (store.allocating.oom rel).2⟩
                        simp only [usizeToNatInlineProgram, List.cons_append, List.nil_append]
                        refine .cons (.atomic (by trivial) hStepSetVal)
                          (.cons (.atomic (by trivial) (hStepGetVal tail))
                          (.cons (.atomic (by trivial) (hStepConst 2147483648 _))
                          (.cons (.atomic (by trivial) hStepLtU) ?_)))
                        rw [ite_eq_right hNotLt]
                        refine .cons .enterIffElse ?_
                        simp only [List.drop_zero]
                        exact .cons (.atomic (by trivial) (hStepGetVal tail)) path
                · simp only [hTC, ↓reduceIte] at hCall; cases hCall
              | _ =>
                simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                  Bind.bind, Except.bind] at hDec
                cases hDec
          · simp [trap] at hInv
    · -- Traps branch (inline `USize.toNat`)
      intro stA stA' b stS stT fuel msg rel more done ended rest' frames
      have hTrap' := execOne_host_trap at_ hEnv'At done
      obtain ⟨hTrap, hCut⟩ := hModeTrap rel hTrap' ended
      have hPin := store.pinned rel
      have hExh := store.exhausted stA' ended
      simp only [externalFn, externalStep] at hTrap
      cases hDec : decodePhysicalLanes 0 op.signature.params.toList
          (stS.values.take imp.params.length).reverse with
      | error e =>
        simp only [hDec, trap, HostResult.Trap.injEq] at hTrap
        obtain ⟨rfl, _⟩ := hTrap
        have hNR := decodePhysicalLanes_error_not_runtime hDec
        rcases hExh with ⟨req, hEq⟩ | ⟨w, hEq⟩
        · exact (hNR _ (Option.some.inj hEq)).elim
        · exact (hNR _ (Option.some.inj hEq)).elim
      | ok lanes =>
        rw [hDec] at hTrap
        simp only [ConcreteExternalImpl.invoke] at hTrap
        cases hCall : stA.host.externals.call
            (concreteExternalRequest op .tobject lanes.toArray) stA.host.runtime with
        | ok _ =>
          rw [hCall] at hTrap
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hTrap
          split at hTrap
          · cases hTrap
          · simp only [trap, HostResult.Trap.injEq] at hTrap
            obtain ⟨rfl, _⟩ := hTrap
            simp [HostedExhausted] at hExh
        | error e =>
          simp only [hCall, trap] at hTrap
          obtain ⟨rfl, _⟩ := HostResult.Trap.inj hTrap
          cases hVals : stS.values with
          | nil =>
            rw [show op.signature.params = #[.usize] from hSig.1, hVals] at hDec
            simp [decodePhysicalLanes] at hDec
          | cons v0 tail =>
            have hTake : (v0 :: tail).take imp.params.length = [v0] := by rw [hImpParams]; rfl
            rw [show op.signature.params = #[.usize] from hSig.1, hVals, hTake, List.reverse_singleton] at hDec
            cases v0 with
            | i32 w =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              rw [hPin] at hCall
              simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true,
                ↓reduceIte, ExternalOracleReply, typedTarget, op, AllocNatConv.declName] at hCall
              by_cases hTC : TypedCall mod tables ``USize.toNat
                  (#[.word32 (Word32.ofUInt32 w)].map ConcreteValue.ofLaneValue) stA.host.runtime.heap
              · simp only [hTC, ↓reduceIte] at hCall
                have hHostVal := decode_alloc_tableHostIn site.program typed (.usize w.toBitVec) w.toNat rfl
                  stA.host.runtime.heap stA.host.runtime.world
                simp only [AllocNatConv.declName] at hHostVal
                have hMapEq : (#[.word32 (Word32.ofUInt32 w)].map ConcreteValue.ofLaneValue : Array ConcreteValue) = #[lane (.usize w.toBitVec)] := by
                    simp [ConcreteValue.ofLaneValue, lane]
                rw [hMapEq, hHostVal] at hCall
                by_cases hLow : w.toNat < 2147483648
                · have hLe : w.toNat ≤ maxImmediatePayload := by unfold maxImmediatePayload; omega
                  simp [Leaf.give, hLe, answerIn, answer] at hCall
                · have hGe : 2147483648 ≤ w.toNat := Nat.le_of_not_lt hLow
                  have hNotLt : ¬ (w < 2147483648) := by
                    rw [UInt32.lt_iff_toNat_lt]; change ¬ (w.toNat < 2147483648); omega
                  have hLarge : maxImmediatePayload < limbPairValue w 0 := by
                    rw [limbPairValue_u32]; unfold maxImmediatePayload; omega
                  have hNotLe : ¬ (w.toNat ≤ maxImmediatePayload) := by unfold maxImmediatePayload; omega
                  have hGive : Leaf.give w.toNat = .leaf (.natural w.toNat) := by simp [Leaf.give, hNotLe]
                  rw [hGive] at hCall
                  simp only [answerIn, Primitives.place, allocateLeaf] at hCall
                  rcases makeNatural_helperStore_outcome store hClosed hMem32
                      hAllocCall hAllocAd hAllocRow hOneCall hOneAd hOneRow hMakeAd hMakeRow
                      rel w 0 hLarge with
                    ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, hMakeOom⟩
                  · rw [limbPairValue_u32] at hAllocIn; rw [hAllocIn] at hCall; cases hCall
                  · rw [limbPairValue_u32] at hAllocIn; rw [hAllocIn] at hCall; cases hCall
                  · obtain ⟨N, hNOom⟩ := usizeToNat_oom (tail := tail) hFnAd hMakeCall hFnNotImp hFnFnd
                      hGe (hMakeOom [])
                    have hTVals : stT.values = .i32 w :: tail := by rw [more.values, hVals]
                    obtain ⟨t1, hSetVal, hGetVal1, _, _⟩ :=
                      more.setExtra (idx := valIdx) (v := .i32 w) hValGe hValLt
                    have hGetVal1' (vs' : List Value) : ({ t1 with values := vs' }).get valIdx = some (.i32 w) := by
                      simpa [Locals.get] using hGetVal1
                    have hStepSetVal : execOne 1 n b stT (.localSet valIdx) {} =
                        .Fallthrough b { t1 with values := tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hTVals]; dsimp only; rw [hSetVal]
                    have hStepGetVal (vs' : List Value) : execOne 1 n b { t1 with values := vs' } (.localGet valIdx) {} =
                        .Fallthrough b { t1 with values := .i32 w :: vs' } := by
                      rw [execOne.eq_def]; dsimp only; rw [hGetVal1']
                    have hStepConst (c : UInt32) (vs' : List Value) :
                        execOne 1 n b { t1 with values := vs' } (.const c) {} =
                          .Fallthrough b { t1 with values := .i32 c :: vs' } := by
                      rw [execOne.eq_def]
                    have hStepLtU : execOne 1 n b { t1 with values := .i32 2147483648 :: .i32 w :: tail } .ltU {} =
                        .Fallthrough b { t1 with values := .i32 (if w < 2147483648 then 1 else 0) :: tail } := by
                      rw [execOne.eq_def]
                    obtain ⟨last, ⟨cnt, path⟩, trap⟩ := run_traps
                      (s := { t1 with values := .i32 w :: tail })
                      (rest := [.localSet resIdx])
                      (frames := .label 0 tail (.localGet resIdx :: rest') :: frames)
                      hEmitted (hNOom N (Nat.le_refl _))
                    refine ⟨last, _, "unreachable", ⟨cnt + 6, ?_⟩, trap, hCut, (store.allocating.oom rel).2⟩
                    simp only [usizeToNatInlineProgram, List.cons_append, List.nil_append]
                    refine .cons (.atomic (by trivial) hStepSetVal)
                      (.cons (.atomic (by trivial) (hStepGetVal tail))
                      (.cons (.atomic (by trivial) (hStepConst 2147483648 _))
                      (.cons (.atomic (by trivial) hStepLtU) ?_)))
                    rw [ite_eq_right hNotLt]
                    refine .cons .enterIffElse ?_
                    simp only [List.drop_zero]
                    exact .cons (.atomic (by trivial) (hStepGetVal tail)) path
              · simp only [hTC, ↓reduceIte] at hCall; cases hCall
                simp [HostedExhausted, ConcreteError.toTrap] at hExh
            | _ =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                Bind.bind, Except.bind] at hDec
              cases hDec

/-- **Joint `HelperEntry` for ALL 3 allocating `FixedWidth → Nat` conversions**
(`UInt32.toNat`, `UInt64.toNat`, `USize.toNat` including inline call-site rewrite),
targeting `(tablePrimitives, tableHostIn)` with **ZERO extra premises**! -/
noncomputable def allocEntry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ AllocTyped m n
  owns t := ∃ n, t = .declaration n ∧ AllocOwn n
  owned := fun ⟨n, eq, a, hA, _⟩ => ⟨n, eq, a, hA⟩
  make := allocMake
  scratch t := match t with
    | .declaration n => if n == ``USize.toNat then [inlineToNatLocal, inlineToNatResultLocal] else []
    | .runtime _ => []
  reserved := alloc_reserved
  names := by rintro m n ⟨_, eq, a, rfl, _⟩; cases eq; exact a.not_flat
  ordinary := by
    rintro m n d attr ⟨_, eq, a, rfl, d', attr', _, found', ext', ok, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases ext'.symm.trans ext
    exact ok
  free := allocMake_free
  falls := allocMake_falls
  served := {
    total := by rintro m entry tables q h s am w prog ⟨_, eq, t⟩; cases eq; exact allocServed.total w prog t
    related := by rintro m entry tables q h h' s am args w v prog ⟨_, eq, t⟩; cases eq; exact allocServed.related prog t }
  installed := allocInstalled
  operates := allocOperates

/-! ### 4D. Unified 11-op / 15-op entries & live union composition with `Fixed.released` + `Decision.released` -/

/-- **Combined 11-op `HelperEntry`** (8 proof-free `ofNat`/`ofBitVec` incl. `USize.ofNat` +
3 allocating `toNat` incl. `USize.toNat`) targeting `(tablePrimitives, tableHostIn)` with
**ZERO extra premises**! -/
noncomputable def entryNoProof :
    HelperEntry tablePrimitives tableHostIn :=
  nonAllocNoProofEntry.union allocEntry (by
    intro t hNA
    obtain ⟨n, rfl, k, _, rfl⟩ := hNA
    exact nonAlloc_apart_alloc (.declaration k.declName) ⟨k.declName, rfl, k, rfl⟩)

/-- **Unified 15-op `HelperEntry`** covering ALL 15 clean `Nat ↔ FixedWidth` conversions
(12 `Nat → FixedWidth` + 3 `FixedWidth → Nat`, including both inline `USize.ofNat` and
inline `USize.toNat`) targeting `(tablePrimitives, tableHostIn)`, parameterized ONLY by
`GoneProofBridge` for the 4 proof-carrying `ofNatLT` ops! -/
noncomputable def entry (hGone : GoneProofBridge) :
    HelperEntry tablePrimitives tableHostIn :=
  (nonAllocEntry hGone).union allocEntry (by
    intro t hNA
    obtain ⟨n, rfl, k, rfl⟩ := hNA
    exact nonAlloc_apart_alloc (.declaration k.declName) ⟨k.declName, rfl, k, rfl⟩)

/-- **Live union check on `tableHostIn`:** `Fixed.released ∪ Decision.released ∪ entryNoProof`
(all pure fixed-width ops + all 6 `Nat`/`Int` decision ops + all 11 proof-free
`Nat ↔ FixedWidth` conversions including inline `USize.ofNat` and `USize.toNat`) —
**ZERO extra premises**! -/
noncomputable def withFixedAndDecisions :
    HelperEntry tablePrimitives tableHostIn :=
  (Fixed.released.union Decision.released fixed_apart_decision).union entryNoProof (by
    rintro t (hF | hD) (hNA | hAl)
    · obtain ⟨n, rfl, k, _, rfl⟩ := hNA
      exact nonAlloc_apart_fixed (.declaration k.declName) ⟨k.declName, rfl, k, rfl⟩ hF
    · exact alloc_apart_fixed t hAl hF
    · obtain ⟨n, rfl, k, _, rfl⟩ := hNA
      exact nonAlloc_apart_decision (.declaration k.declName) ⟨k.declName, rfl, k, rfl⟩ hD
    · exact alloc_apart_decision t hAl hD)

/-- **Live union check on `tableHost`:** `Fixed.entry ∪ nonAllocNoProofEntry_table` —
**ZERO extra premises**! -/
noncomputable def fixedAndNonAllocNoProof :
    HelperEntry tablePrimitives tableHost :=
  Fixed.entry.union nonAllocNoProofEntry_table (by
    intro t hFixed hNA
    simp only [nonAllocNoProofEntry_table] at hNA
    obtain ⟨n, rfl, k, _, rfl⟩ := hNA
    exact nonAlloc_apart_fixed (.declaration k.declName) ⟨k.declName, rfl, k, rfl⟩ hFixed)

end OperatesAndEntries

end FirTalos.Linking.Joint.FixedWidthNat

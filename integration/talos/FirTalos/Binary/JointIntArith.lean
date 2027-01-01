import Batteries.Tactic.OpenPrivate
import Fir.Compiler.NumberAdmission
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointOwned
import FirTalos.Binary.JointNumberCodeHas
import FirTalos.Binary.LinkerIntArith
import FirTalos.Binary.LinkerNatAddSubAlloc

/-!
# Joint table entries for `Int` arithmetic

- `entry` covers `Int.natAbs`, `Int.neg`, `Int.add` and `Int.sub`, which borrow their arguments. It is an entry over
  `tablePrimitives` and `tableHostIn`.
- `negSuccEntry` covers `Int.negSucc`, which consumes its argument. It is an entry over `callPrimitives` and `callHost`,
  for the signature that Lean declares.

`Int.ofNat` and `Int.mul` have no entry. The proof of `Int.ofNat` for numbers of any size is open. `Int.mul` can use more
intermediate memory than its charge.

Every entry handles arbitrary-precision immediate, 1-limb, and multi-limb
operands across free-list reuse, bump allocation, and marked OOM in both
observing and bounded runs, deriving validator canonicality directly from
`MemRel true` via `natural_admission` / `integer_admission`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.IntArith

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.ExecSteps FirTalos.Linking
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw
  (adapted_body_of_map terminatesWith_of_wp_closed run_trap_of_wp_closed
   wp_retypeRaw_append wp_when_eq)
open FirTalos.Linking.IntArith FirTalos.Linking.Joint FirTalos.Linking.Joint.NumberArith
open FirTalos.Resident.Reuse Headroom
open FirTalos.Concrete.ResidentNat
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction allocateName oomTrapFunction oomTrapName oomFrontierMark)
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open private allLent_of_all_borrow array_to_two exact_of_same_limb exact_of_same_validate
  exact_of_same_magnitudeLimb exact_of_same_compareAt exact_of_same_compare
  helperEntry_of_adapt same_eq_of_locals_eq
  from FirTalos.Binary.NatDecisionContract
open private externalTypes_signature_params_list
  from FirTalos.HostedGeneralExternalCall
open private integerCountProgram instructions_integerCount integerImmediateLimbProgram
  integerLimbProgram integerLimbSourceFn instructions_integerLimb
  from FirTalos.Binary.LinkerNumericWords
open FirTalos.Linking.NumericWords (validateIntegerProgram instructions_validateInteger)
open private and_eq_zero_flags_iff subLimbWordsAux_drop_step
  from FirTalos.Binary.LinkerNatAddSubAlloc
open private writeNaturalLimbs_memRel zeroMemWords_eq_of_unusedZero writeHeader32_rel_eq
  u32_add_ofNat_toNat align8_ge_and_mod growToFit_bytes_ge growToFit_frontierInvariant
  from FirTalos.Binary.LinkerLiteral

/-! ## Section 1: Catalog, `Served tablePrimitives tableHostIn`, `HelperInstalled`, and disjointness -/

/-- The 4 clean borrowed-arg `Int` arithmetic primitives in `scalarPrimitives`. -/
inductive CleanIntOp where
  | natAbs
  | neg
  | add
  | sub
  deriving DecidableEq, Repr

/-- Source Lean declaration name of each clean `Int` op. -/
def CleanIntOp.declName : CleanIntOp → Name
  | .natAbs => ``Int.natAbs
  | .neg => ``Int.neg
  | .add => ``Int.add
  | .sub => ``Int.sub

/-- Emitted `ResidentBigNumeric` helper function for each clean `Int` op. -/
def CleanIntOp.helperFn : CleanIntOp → FwFunction
  | .natAbs => ResidentBigNumeric.intNatAbsFunction
  | .neg => ResidentBigNumeric.intNegFunction
  | .add => ResidentBigNumeric.intAddFunction
  | .sub => ResidentBigNumeric.intSubFunction

/-- Whether the op takes one (`true`) or two (`false`) object arguments. -/
def CleanIntOp.isUnary : CleanIntOp → Bool
  | .natAbs | .neg => true
  | .add | .sub => false

/-- Ownership predicate for all 4 clean `Int` arithmetic ops. -/
def IsCleanIntOp (n : Name) : Prop := ∃ op : CleanIntOp, op.declName = n

theorem CleanIntOp.isIntArith (op : CleanIntOp) : IsIntArithDecl op.declName := by
  cases op <;> simp [CleanIntOp.declName, IsIntArithDecl]

theorem IsCleanIntOp.isIntArith {n : Name} (h : IsCleanIntOp n) : IsIntArithDecl n :=
  let ⟨op, eq⟩ := h; eq ▸ op.isIntArith

theorem CleanIntOp.not_read (op : CleanIntOp) : isArrayRead op.declName = false := by
  cases op <;> decide

theorem CleanIntOp.not_flat (op : CleanIntOp) : ¬ Binary.ExternalNames.Flat op.declName :=
  intArith_names op.isIntArith

theorem CleanIntOp.helper_rel (op : CleanIntOp) : IntArithHelper op.declName op.helperFn := by
  cases op <;> simp [CleanIntOp.declName, CleanIntOp.helperFn, IntArithHelper]

/-- A unary declaration taking one lent object and returning an object
(exact unary mirror of `Joint.TwoObjects`). -/
def OneObject (m : Spec.Module) (n : Name) : Prop :=
  ∃ d attr, m.program.findDecl? n = some d ∧ d.value = .extern attr ∧ Spec.isPanicCore n attr = false ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject] ∧
    d.params.toList.all (·.borrow) = true ∧ ImpureType.ofExpr? d.type = some .tobject

/-- Typed source declaration predicate for one clean `Int` op `op`. -/
def OpTyped (op : CleanIntOp) (m : Spec.Module) (n : Name) : Prop :=
  n = op.declName ∧ if op.isUnary then OneObject m n else TwoObjects m n

/-- Typed source declaration predicate for all 4 clean `Int` ops. -/
def CleanIntTyped (m : Spec.Module) (n : Name) : Prop :=
  ∃ op : CleanIntOp, OpTyped op m n

private theorem array_to_one {α : Type} {a : Array α} (h : a.size = 1) : ∃ x, a = #[x] := by
  rcases a with ⟨l⟩
  cases l with
  | nil => simp at h
  | cons x l1 =>
    cases l1 with
    | nil => exact ⟨x, rfl⟩
    | cons _ _ => simp at h

/-- The table answers a typed request of a unary primitive taking one lent object
(exact unary mirror of `Joint.two_total`). -/
theorem one_total {α γ : Type} [Leaf α] [Leaf γ] {S : Spec.ArgType} (first : Reads S α)
    {f : α → γ} {m : Spec.Module} {entry : Name} {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat)
    (p : ProgramFacts m entry) (decl : OneObject m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (row : leafTable q.name = some (fn1 f)) (none_ : isArrayRead q.name = false)
    (types : Spec.argTypes .bits32 q.name = some [S]) (owned : Spec.resultModeFor q.name = .owned)
    (object : ∀ x : γ, (build h (Leaf.give x)).2.matchesType .tobject = true) :
    ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨_, d, found, ext, params, result, pub, mode, env, bound⟩ := wf
  obtain ⟨d', _, found', ext', quiet, tys, borrow, ret⟩ := decl
  cases found.symm.trans found'
  have io : q.publicIO = false := pub.symm.trans (p.priv _ d found _ ext' quiet)
  have owned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start p.accepted).1).mode found).trans owned)
  have res : q.result = .tobject := Option.some.inj (result.symm.trans ret)
  have lent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow borrow
  have count : q.args.size = 1 := by
    have := congrArg List.length tys
    rw [← (Spec.RC.bindParams_typed bound).1, params]
    simpa using this
  obtain ⟨v₀, args⟩ := array_to_one count
  simp only [Spec.Request.typed, io, types, args, Bool.false_or, Bool.and_eq_true] at typed
  have hAdm : S.admits h v₀ = true := by simpa using typed.1.1
  obtain ⟨c₀, x, e₀, r₀⟩ := first hAdm fun l at_ => live l (.root (by simp [args]) at_)
  have got : contents h q.args = some [c₀] := by simp [contents, args, e₀]
  refine ⟨(build h (Leaf.give (f x))).2, (build h (Leaf.give (f x))).1, ?_⟩
  simp only [tablePrimitives, Contract.Primitives.select, none_, Bool.false_eq_true, ↓reduceIte]
  change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
  have run : fn1 f [c₀] = some (Leaf.give (f x)) := by simp [fn1, fn1?, r₀]
  simp [leafMeaning, lent, owned, got, row, run, res, object, Leaf.allowed,
    show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]

private theorem leafGive_nat_matches (h : Spec.Heap .bits32) (x : Nat) :
    (build h (Leaf.give x)).2.matchesType .tobject = true := by
  unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

private theorem leafGive_int_matches (h : Spec.Heap .bits32) (x : Int) :
    (build h (Leaf.give x)).2.matchesType .tobject = true := by
  unfold Leaf.give instLeafInt; dsimp only; split <;> rfl

/-- **Unconditional `Served tablePrimitives tableHostIn`** for any single `op : CleanIntOp`! -/
theorem opServed (op : CleanIntOp) : Served tablePrimitives tableHostIn (OpTyped op) :=
  .released fun w p ⟨name, decl⟩ wf typed live _ => by
    cases op with
    | natAbs =>
      exact one_total reads_int (f := Int.natAbs) w p decl wf typed live
        (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
        (leafGive_nat_matches _)
    | neg =>
      exact one_total reads_int (f := Int.neg) w p decl wf typed live
        (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
        (leafGive_int_matches _)
    | add =>
      exact two_total reads_int reads_int (f := Int.add) w p decl wf typed live
        (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
        (leafGive_int_matches _)
    | sub =>
      exact two_total reads_int reads_int (f := Int.sub) w p decl wf typed live
        (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
        (leafGive_int_matches _)

/-- **Unconditional `Served tablePrimitives tableHostIn`** for all 4 clean `Int` ops! -/
theorem served : Served tablePrimitives tableHostIn CleanIntTyped where
  total := fun w p ⟨op, t⟩ wf typed live paid mem => (opServed op).total w p t wf typed live paid mem
  related _ _ wf _ live _ mem vals ok := tableHostIn_related _ wf live mem vals ok

/-- `Number.NumberCode` for any subset `P` of `IsIntArithDecl` (delegates directly to `intArithCode`). -/
theorem subIntArithCode {P : Name → Prop} (sub : ∀ {n}, P n → IsIntArithDecl n) :
    Number.NumberCode P intArithTargetCode IntArithHelper where
  numeric h := intArithCode.numeric (sub h)
  final h := intArithCode.final (sub h)
  has h := intArithCode.has (sub h)

/-- `HelperInstalled` for one clean `Int` op `op`. -/
def opInstalled (op : CleanIntOp) :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ n = op.declName)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ n = op.declName ∧
        IntArithHelper n f ∧ p = intArithTargetCode n ∧ fs = [f]) :=
  (subIntArithCode (fun {n} (h : n = op.declName) => h ▸ op.isIntArith)).installed

/-- `HelperInstalled` for all 4 clean `Int` ops. -/
def installed :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ IsCleanIntOp n)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ IsCleanIntOp n ∧
        IntArithHelper n f ∧ p = intArithTargetCode n ∧ fs = [f]) :=
  (subIntArithCode fun {_} h => h.isIntArith).installed

/-! ### Disjointness from `Fixed`, `Decision`, and `NatArith` -/

theorem apart_fixed : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ IsCleanIntOp n) →
    ¬ Fixed.released.owns t := by
  rintro _ ⟨n, rfl, op, rfl⟩ ⟨_, eq, supp⟩
  cases eq
  have pure := supp.1
  unfold FirTalos.Binary.LinkerFixedWidth.PureFixedWidthExt at pure
  revert pure
  cases op <;> decide +kernel

theorem apart_decision : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ IsCleanIntOp n) →
    ¬ Decision.released.owns t := by
  rintro _ ⟨n, rfl, op, rfl⟩ ⟨_, eq, dec⟩
  cases eq
  rcases dec with ⟨d, hEq⟩ | ⟨d, hEq⟩ <;> cases op <;> cases d <;> exact absurd hEq (by decide)

theorem apart_natArith : ∀ (t : CallTarget), (∃ n, t = .declaration n ∧ IsCleanIntOp n) →
    ¬ (∃ n, t = .declaration n ∧ IsNatArithDecl n) := by
  rintro _ ⟨n, rfl, op, rfl⟩ ⟨_, eq, hNat⟩
  cases eq
  rcases hNat with h | h <;> cases op <;> exact absurd h (by decide)

theorem fixed_apart_decision : ∀ (t : CallTarget), Fixed.released.owns t →
    ¬ Decision.released.owns t := by
  rintro _ ⟨n, rfl, supp⟩ ⟨_, eq, dec⟩
  cases eq
  have pure := supp.1
  unfold FirTalos.Binary.LinkerFixedWidth.PureFixedWidthExt at pure
  revert pure
  rcases dec with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases k <;> decide +kernel

/-! ## Section 2: Arbitrary-precision `Integer` `ObjectWriteSpec`, `integer_allocBlock_dispatch`,
and 1-limb / multi-limb allocator helpers -/

section IntegerAlloc

/-- Write a 32-byte object header with arbitrary `aux2` (e.g. `integerSign value`),
matching `ResidentBigNumeric.allocateFunction` and `ResidentNumeric.allocateOneLimbFunction`. -/
def writeIntHeader32 (mem : Wasm.Mem) (addr kindCode aux0 aux1 aux2 allocBytes : UInt32) : Wasm.Mem :=
  let m0 := mem.write32 (addr + UInt32.ofNat headerKindOffset) kindCode
  let m1 := m0.write32 (addr + UInt32.ofNat headerFlagsOffset) liveFlag
  let m2 := m1.write32 (addr + UInt32.ofNat headerRefCountOffset) 1
  let m3 := m2.write32 (addr + UInt32.ofNat headerAllocationBytesOffset) allocBytes
  let m4 := m3.write32 (addr + UInt32.ofNat headerAux0Offset) aux0
  let m5 := m4.write32 (addr + UInt32.ofNat headerAux1Offset) aux1
  let m6 := m5.write32 (addr + UInt32.ofNat headerAux2Offset) aux2
  m6.write32 (addr + UInt32.ofNat headerAux3Offset) 0

@[simp] theorem writeIntHeader32_pages (mem : Wasm.Mem)
    (addr kindCode aux0 aux1 aux2 allocBytes : UInt32) :
    (writeIntHeader32 mem addr kindCode aux0 aux1 aux2 allocBytes).pages = mem.pages := rfl

private theorem mem_ext {m1 m2 : Wasm.Mem}
    (hp : m1.pages = m2.pages) (hb : ∀ x, m1.bytes x = m2.bytes x) : m1 = m2 := by
  cases m1; cases m2; simp only at hp; subst hp; congr; funext x; exact hb x

private theorem mem_write32_byte_outside (mem : Wasm.Mem) {addr v : UInt32} {x : Nat}
    (hOut : x < addr.toNat ∨ addr.toNat + 4 ≤ x) :
    (mem.write32 addr v).bytes x = mem.bytes x := by
  simp only [Wasm.Mem.write32]
  have h0 : x ≠ addr.toNat := by omega
  have h1 : x ≠ addr.toNat + 1 := by omega
  have h2 : x ≠ addr.toNat + 2 := by omega
  have h3 : x ≠ addr.toNat + 3 := by omega
  simp [h0, h1, h2, h3]

private theorem writeIntHeader32_eq_writeHeader32_aux2 (mem : Wasm.Mem)
    {addr kindCode aux0 aux1 aux2 allocBytes : UInt32}
    (hFit : addr.toNat + headerBytes ≤ UInt32.size) :
    writeIntHeader32 mem addr kindCode aux0 aux1 aux2 allocBytes =
      (writeHeader32 mem addr kindCode aux0 aux1 allocBytes).write32
        (addr + UInt32.ofNat headerAux2Offset) aux2 := by
  have hB : headerBytes = 32 := rfl
  have h24 : (addr + UInt32.ofNat headerAux2Offset).toNat = addr.toNat + 24 :=
    u32_add_ofNat_toNat (by unfold headerAux2Offset; omega)
  have h28 : (addr + UInt32.ofNat headerAux3Offset).toNat = addr.toNat + 28 :=
    u32_add_ofNat_toNat (by unfold headerAux3Offset; omega)
  apply mem_ext (by simp [writeIntHeader32, writeHeader32, Wasm.Mem.write32])
  intro x
  unfold writeIntHeader32 writeHeader32
  set base := (((((mem.write32 (addr + UInt32.ofNat headerKindOffset) kindCode).write32
    (addr + UInt32.ofNat headerFlagsOffset) liveFlag).write32
    (addr + UInt32.ofNat headerRefCountOffset) 1).write32
    (addr + UInt32.ofNat headerAllocationBytesOffset) allocBytes).write32
    (addr + UInt32.ofNat headerAux0Offset) aux0).write32
    (addr + UInt32.ofNat headerAux1Offset) aux1
  by_cases hIn24 : addr.toNat + 24 ≤ x ∧ x < addr.toNat + 28
  · rw [mem_write32_byte_outside _ (by rw [h28]; omega)]
    have hCases : x = addr.toNat + 24 ∨ x = addr.toNat + 25 ∨ x = addr.toNat + 26 ∨ x = addr.toNat + 27 := by omega
    rcases hCases with rfl | rfl | rfl | rfl <;> simp [Wasm.Mem.write32, h24]
  · rw [mem_write32_byte_outside (addr := addr + UInt32.ofNat headerAux2Offset) (v := aux2)
        ((base.write32 (addr + UInt32.ofNat headerAux2Offset) 0).write32 (addr + UInt32.ofNat headerAux3Offset) 0)
        (by rw [h24]; omega)]
    by_cases hIn28 : addr.toNat + 28 ≤ x ∧ x < addr.toNat + 32
    · have hCases : x = addr.toNat + 28 ∨ x = addr.toNat + 29 ∨ x = addr.toNat + 30 ∨ x = addr.toNat + 31 := by omega
      rcases hCases with rfl | rfl | rfl | rfl <;> simp [Wasm.Mem.write32, h28]
    · rw [mem_write32_byte_outside (addr := addr + UInt32.ofNat headerAux3Offset) (v := 0)
            (base.write32 (addr + UInt32.ofNat headerAux2Offset) aux2) (by rw [h28]; omega),
          mem_write32_byte_outside (addr := addr + UInt32.ofNat headerAux3Offset) (v := 0)
            (base.write32 (addr + UInt32.ofNat headerAux2Offset) 0) (by rw [h28]; omega),
          mem_write32_byte_outside (addr := addr + UInt32.ofNat headerAux2Offset) (v := aux2)
            base (by rw [h24]; omega),
          mem_write32_byte_outside (addr := addr + UInt32.ofNat headerAux2Offset) (v := 0)
            base (by rw [h24]; omega)]

theorem writeIntHeader32_outside (mem : Wasm.Mem)
    {addr kindCode aux0 aux1 aux2 allocBytes : UInt32} {n : Nat}
    (hFit : addr.toNat + headerBytes ≤ UInt32.size)
    (out : n < addr.toNat ∨ addr.toNat + headerBytes ≤ n) :
    (writeIntHeader32 mem addr kindCode aux0 aux1 aux2 allocBytes).bytes n = mem.bytes n := by
  have hB : headerBytes = 32 := rfl
  rw [writeIntHeader32_eq_writeHeader32_aux2 mem hFit]
  have h24 : (addr + UInt32.ofNat headerAux2Offset).toNat = addr.toNat + 24 :=
    u32_add_ofNat_toNat (by unfold headerAux2Offset; omega)
  rw [mem_write32_byte_outside _ (by rw [h24]; omega)]
  exact writeHeader32_outside mem hFit out

theorem writeIntHeader32_rel_eq (m1 m2 : Wasm.Mem) (a1 a2 kindCode aux0 aux1 aux2 allocBytes : UInt32)
    (off : Nat)
    (h1 : a1.toNat + headerBytes ≤ UInt32.size)
    (h2 : a2.toNat + headerBytes ≤ UInt32.size)
    (hLt : off < headerBytes) :
    (writeIntHeader32 m1 a1 kindCode aux0 aux1 aux2 allocBytes).bytes (a1.toNat + off) =
    (writeIntHeader32 m2 a2 kindCode aux0 aux1 aux2 allocBytes).bytes (a2.toNat + off) := by
  have hB : headerBytes = 32 := rfl
  rw [writeIntHeader32_eq_writeHeader32_aux2 m1 h1, writeIntHeader32_eq_writeHeader32_aux2 m2 h2]
  have h1_24 : (a1 + UInt32.ofNat headerAux2Offset).toNat = a1.toNat + 24 :=
    u32_add_ofNat_toNat (by unfold headerAux2Offset; omega)
  have h2_24 : (a2 + UInt32.ofNat headerAux2Offset).toNat = a2.toNat + 24 :=
    u32_add_ofNat_toNat (by unfold headerAux2Offset; omega)
  by_cases hIn24 : 24 ≤ off ∧ off < 28
  · simp only [Wasm.Mem.write32, h1_24, h2_24]
    have hCases : off = 24 ∨ off = 25 ∨ off = 26 ∨ off = 27 := by omega
    rcases hCases with rfl | rfl | rfl | rfl <;> simp [Nat.add_assoc]
  · rw [mem_write32_byte_outside _ (by rw [h1_24]; omega),
        mem_write32_byte_outside _ (by rw [h2_24]; omega)]
    exact writeHeader32_rel_eq m1 m2 a1 a2 kindCode aux0 aux1 allocBytes off h1 h2 hLt

/-- Full canonical Wasm memory transform for allocating a heap `Integer` at `addr`. -/
def writeIntegerBytes (mem : Wasm.Mem) (addr : UInt32) (value : Int) : Wasm.Mem :=
  let limbs := naturalLimbs (integerMagnitude value)
  let allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
  let m0 := zeroMemWords mem addr (allocSize / 4)
  let m1 := writeIntHeader32 m0 addr ObjectKind.integer.code integerSignMagnitudeMarker
    (UInt32.ofNat limbs.length) (integerSign value) (UInt32.ofNat allocSize)
  writeLimbsWasm m1 addr 0 limbs

@[simp] theorem writeIntegerBytes_pages (mem : Wasm.Mem) (addr : UInt32) (value : Int) :
    (writeIntegerBytes mem addr value).pages = mem.pages := by
  simp [writeIntegerBytes]

theorem writeIntegerBytes_outside (mem : Wasm.Mem) {addr : UInt32} {value : Int} {n : Nat}
    (hFit : addr.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) ≤ UInt32.size)
    (out : n < addr.toNat ∨
      addr.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) ≤ n) :
    (writeIntegerBytes mem addr value).bytes n = mem.bytes n := by
  unfold writeIntegerBytes
  dsimp only
  set allocSize := align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hAlign8 : allocSize = 32 + 8 * (naturalLimbs (integerMagnitude value)).length := by
    simp only [allocSize, align8, hB, hL]; omega
  have hDiv4 : 4 * (allocSize / 4) = allocSize := by omega
  have hOutLimbs : n < addr.toNat + headerBytes + naturalLimbBytes * 0 ∨
      addr.toNat + headerBytes + naturalLimbBytes * (0 + (naturalLimbs (integerMagnitude value)).length) ≤ n := by
    rw [hB, hL]; omega
  rw [writeLimbsWasm_outside _ (by rw [hB, hL]; omega) hOutLimbs,
      writeIntHeader32_outside _ (by rw [hB]; omega) (by rw [hB]; omega),
      zeroMemWords_outside _ (by omega) (by omega)]

theorem writeIntegerBytes_in_eq (m1 m2 : Wasm.Mem) {a1 a2 : UInt32} {value : Int} {off : Nat}
    (h1 : a1.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) ≤ UInt32.size)
    (h2 : a2.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) ≤ UInt32.size)
    (hLt : off < align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)) :
    (writeIntegerBytes m1 a1 value).bytes (a1.toNat + off) =
    (writeIntegerBytes m2 a2 value).bytes (a2.toNat + off) := by
  unfold writeIntegerBytes
  dsimp only
  set allocSize := align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hAlign8 : allocSize = 32 + 8 * (naturalLimbs (integerMagnitude value)).length := by
    simp only [allocSize, align8, hB, hL]; omega
  apply writeLimbsWasm_rel_eq _ _ a1 a2 0 off (naturalLimbs (integerMagnitude value))
    (by rw [hB, hL]; omega) (by rw [hB, hL]; omega)
  intro hOut
  rw [hB, hL] at hOut
  have hLtHdr : off < headerBytes := by rw [hB]; omega
  exact writeIntHeader32_rel_eq _ _ a1 a2 _ _ _ _ _ off (by rw [hB]; omega) (by rw [hB]; omega) hLtHdr

/-- Writing `writeIntHeader32` + `writeLimbsWasm` matches `writeIntegerBytes` directly
(no separate zeroing pass needed since header + limbs cover all `32 + 8 * k` bytes!). -/
theorem writeLimbsWasm_writeIntHeader32_eq_writeIntegerBytes (mem : Wasm.Mem) (addr : UInt32) (value : Int)
    (hFit : addr.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) ≤ UInt32.size) :
    let limbs := naturalLimbs (integerMagnitude value)
    let allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
    writeLimbsWasm (writeIntHeader32 mem addr ObjectKind.integer.code integerSignMagnitudeMarker
      (UInt32.ofNat limbs.length) (integerSign value) (UInt32.ofNat allocSize)) addr 0 limbs =
    writeIntegerBytes mem addr value := by
  dsimp only
  set limbs := naturalLimbs (integerMagnitude value)
  set allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hAl : allocSize = 32 + 8 * limbs.length := by simp only [allocSize, align8, hB, hL]; omega
  apply mem_ext (by simp [writeIntegerBytes])
  intro x
  unfold writeIntegerBytes; dsimp only
  by_cases hIn : addr.toNat ≤ x ∧ x < addr.toNat + allocSize
  · obtain ⟨hLo, hHi⟩ := hIn
    have hEqX : x = addr.toNat + (x - addr.toNat) := by omega
    rw [hEqX]
    apply writeLimbsWasm_rel_eq _ _ addr addr 0 (x - addr.toNat) limbs
      (by rw [hB, hL]; omega) (by rw [hB, hL]; omega)
    intro hOut
    rw [hB, hL] at hOut
    exact writeIntHeader32_rel_eq _ _ addr addr _ _ _ _ _ (x - addr.toNat)
      (by rw [hB]; omega) (by rw [hB]; omega) (by rw [hB]; omega)
  · have hOut : x < addr.toNat ∨ addr.toNat + allocSize ≤ x := by omega
    have hDiv4 : 4 * (allocSize / 4) = allocSize := by omega
    have hOutLimbs : x < addr.toNat + headerBytes + naturalLimbBytes * 0 ∨
        addr.toNat + headerBytes + naturalLimbBytes * (0 + limbs.length) ≤ x := by rw [hB, hL]; omega
    have hZeroEq : (zeroMemWords mem addr (allocSize / 4)).bytes x = mem.bytes x :=
      zeroMemWords_outside mem (by omega) (by omega)
    rw [writeLimbsWasm_outside _ (by rw [hB, hL]; omega) hOutLimbs,
        writeIntHeader32_outside _ (by rw [hB]; omega) (by rw [hB]; omega),
        writeLimbsWasm_outside _ (by rw [hB, hL]; omega) hOutLimbs,
        writeIntHeader32_outside _ (by rw [hB]; omega) (by rw [hB]; omega)]
    exact hZeroEq.symm

/-- Writing `writeIntHeader32` + `writeLimbs32` matches `writeIntegerBytes`. -/
theorem writeLimbs32_writeIntHeader32_eq_writeIntegerBytes (mem : Wasm.Mem) (addr : UInt32) (value : Int)
    (hFit : addr.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) ≤ UInt32.size) :
    let limbs := naturalLimbs (integerMagnitude value)
    let allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
    writeLimbs32 (writeIntHeader32 mem addr ObjectKind.integer.code integerSignMagnitudeMarker
      (UInt32.ofNat limbs.length) (integerSign value) (UInt32.ofNat allocSize)) addr 0 limbs =
    writeIntegerBytes mem addr value := by
  dsimp only
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hAl : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) =
      32 + 8 * (naturalLimbs (integerMagnitude value)).length := by simp only [align8, hB, hL]; omega
  rw [hAl] at hFit
  rw [writeLimbs32_eq_writeLimbsWasm _ addr 0 _ (by rw [hB, hL]; omega)]
  exact writeLimbsWasm_writeIntHeader32_eq_writeIntegerBytes mem addr value (by rw [hAl]; exact hFit)

/-- Writing a 1-limb integer header + 2 payload words matches `writeIntegerBytes`. -/
theorem writeOneLimb_eq_writeIntegerBytes (mem : Wasm.Mem) (addr : UInt32) (value : Int)
    (hLt64 : integerMagnitude value < UInt64.size)
    (hFit : addr.toNat + (headerBytes + naturalLimbBytes) ≤ UInt32.size) :
    let mHdr := writeIntHeader32 mem addr ObjectKind.integer.code integerSignMagnitudeMarker
      1 (integerSign value) (UInt32.ofNat (headerBytes + naturalLimbBytes))
    let mLo := mHdr.write32 (addr + UInt32.ofNat headerBytes) (UInt64.ofNat (integerMagnitude value)).toUInt32
    let mHi := mLo.write32 (addr + UInt32.ofNat (headerBytes + 4)) ((UInt64.ofNat (integerMagnitude value)) >>> (32 : UInt64)).toUInt32
    mHi = writeIntegerBytes mem addr value := by
  dsimp only
  have hLimbs : naturalLimbs (integerMagnitude value) = [UInt64.ofNat (integerMagnitude value)] := by
    rw [naturalLimbs]; simp [hLt64]
  have hLen : (naturalLimbs (integerMagnitude value)).length = 1 := by rw [hLimbs]; rfl
  have hAlign : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) =
      headerBytes + naturalLimbBytes := by rw [hLen]; decide
  have hEq := writeLimbs32_writeIntHeader32_eq_writeIntegerBytes mem addr value (by rw [hAlign]; exact hFit)
  dsimp only at hEq
  rw [hAlign, hLimbs] at hEq
  have hAddr0 : addr + UInt32.ofNat headerBytes + UInt32.ofNat 0 = addr + UInt32.ofNat headerBytes :=
    UInt32.add_zero _
  have hAddr4 : addr + UInt32.ofNat headerBytes + 4 = addr + UInt32.ofNat (headerBytes + 4) := by
    rw [UInt32.add_assoc]; rfl
  simp only [writeLimbs32, Nat.mul_zero, List.length_singleton, hAddr0, hAddr4] at hEq
  exact hEq

private theorem writeIntHeader_memRel {s : MemoryState} {mem : Wasm.Mem}
    {addr : Word32} {kind : ObjectKind} {allocSize : Nat} {aux0 aux1 aux2 : UInt32}
    {res : LinearMemory}
    (memRel : ResidentMemoryRel s mem)
    (hFit : addr.value + headerBytes ≤ UInt32.size)
    (hIn : addr.value + headerBytes ≤ s.memory.size)
    (hWrite : (Header.forAllocation kind allocSize false aux0 aux1 aux2 0).write s.memory addr = .ok res) :
    ResidentMemoryRel { s with memory := res }
      (writeIntHeader32 mem (UInt32.ofNat addr.value) kind.code aux0 aux1 aux2 (UInt32.ofNat allocSize)) := by
  have hFlags : (Header.forAllocation kind allocSize false aux0 aux1 aux2 0).flags = liveFlag := rfl
  have hB : headerBytes = 32 := rfl
  have h0 : UInt32.ofNat addr.value + UInt32.ofNat headerKindOffset = UInt32.ofNat addr.value := by
    apply UInt32.toNat_inj.mp
    rw [u32_add_ofNat_toNat (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; unfold headerKindOffset; omega),
        UInt32.toNat_ofNat_of_lt' (by omega)]
    rfl
  have hOff (k : Nat) (hk : k < headerBytes) :
      UInt32.ofNat addr.value + UInt32.ofNat k = UInt32.ofNat (addr.value + k) := by
    apply UInt32.toNat_inj.mp
    rw [u32_add_ofNat_toNat (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega),
        UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  have step32 {s0 : MemoryState} {m0 : Wasm.Mem} {a : Nat} {v : UInt32} {ws : List UInt32}
      (rel0 : ResidentMemoryRel s0 m0) (hA : a + 3 < s0.memory.size)
      (hw : s0.memory.writeUInt32s a (v :: ws) = .ok res) :
      ∃ m1, m1.size = s0.memory.size ∧
        m1.writeUInt32s (a + 4) ws = .ok res ∧
        ResidentMemoryRel { s0 with memory := m1 } (m0.write32 (UInt32.ofNat a) v) := by
    unfold LinearMemory.writeUInt32s at hw
    simp only [bind, Except.bind] at hw
    cases h1 : s0.memory.writeUInt32 a v with
    | error e => rw [h1] at hw; cases hw
    | ok m1 =>
      rw [h1] at hw
      have r1 := ResidentMemoryRel.writeUInt32 rel0 hA h1
      have hSz : m1.size = s0.memory.size := by
        have e1 := r1.size_eq; simp only [ResidentMemoryRel.write32_pages] at e1
        exact e1.trans rel0.size_eq.symm
      exact ⟨m1, hSz, hw, r1⟩
  unfold Header.write Header.words at hWrite
  rw [hFlags] at hWrite
  change s.memory.writeUInt32s addr.value
    [kind.code, liveFlag, 1, UInt32.ofNat allocSize, aux0, aux1, aux2, 0] = .ok res at hWrite
  obtain ⟨m0, (hs0 : m0.size = s.memory.size), hWrite, r0⟩ := step32 memRel (by omega) hWrite
  obtain ⟨m1, (hs1 : m1.size = m0.size), hWrite, r1⟩ := step32 r0 (by change addr.value + 4 + 3 < m0.size; omega) hWrite
  obtain ⟨m2, (hs2 : m2.size = m1.size), hWrite, r2⟩ := step32 r1 (by change addr.value + 4 + 4 + 3 < m1.size; omega) hWrite
  obtain ⟨m3, (hs3 : m3.size = m2.size), hWrite, r3⟩ := step32 r2 (by change addr.value + 4 + 4 + 4 + 3 < m2.size; omega) hWrite
  obtain ⟨m4, (hs4 : m4.size = m3.size), hWrite, r4⟩ := step32 r3 (by change addr.value + 4 + 4 + 4 + 4 + 3 < m3.size; omega) hWrite
  obtain ⟨m5, (hs5 : m5.size = m4.size), hWrite, r5⟩ := step32 r4 (by change addr.value + 4 + 4 + 4 + 4 + 4 + 3 < m4.size; omega) hWrite
  obtain ⟨m6, (hs6 : m6.size = m5.size), hWrite, r6⟩ := step32 r5 (by change addr.value + 4 + 4 + 4 + 4 + 4 + 4 + 3 < m5.size; omega) hWrite
  obtain ⟨m7, _, hWrite, r7⟩ := step32 r6 (by change addr.value + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 3 < m6.size; omega) hWrite
  simp only [LinearMemory.writeUInt32s, Except.ok.injEq] at hWrite
  subst hWrite
  unfold writeIntHeader32
  rw [h0, hOff headerFlagsOffset (by decide), hOff headerRefCountOffset (by decide),
      hOff headerAllocationBytesOffset (by decide), hOff headerAux0Offset (by decide),
      hOff headerAux1Offset (by decide), hOff headerAux2Offset (by decide),
      hOff headerAux3Offset (by decide)]
  simpa [headerFlagsOffset, headerRefCountOffset, headerAllocationBytesOffset,
    headerAux0Offset, headerAux1Offset, headerAux2Offset, headerAux3Offset,
    Nat.add_assoc] using r7

private theorem allocateIntObject_ok {s : MemoryState} {kind : ObjectKind} {payloadBytes : Nat}
    {aux0 aux1 aux2 : UInt32}
    (hF : s.FrontierInvariant)
    (hBase : heapBase ≤ s.heapCursor)
    (hFit : s.heapCursor + align8 (headerBytes + payloadBytes) ≤ UInt32.size) :
    let allocSize := align8 (headerBytes + payloadBytes)
    let mGrown := s.memory.growToFit (s.heapCursor + allocSize)
    let addr : Word32 := ⟨s.heapCursor, by
      have hU : UInt32.size = 4294967296 := rfl
      have hW : wordModulus = 4294967296 := rfl
      have hB : headerBytes = 32 := rfl
      have hGe := (align8_ge_and_mod (headerBytes + payloadBytes)).1
      omega⟩
    ∃ mHdr,
      (Header.forAllocation kind allocSize false aux0 aux1 aux2 0).write mGrown addr = .ok mHdr ∧
      s.allocateObject kind payloadBytes false aux0 aux1 aux2 0 =
        .ok ({ s with memory := mHdr, heapCursor := s.heapCursor + allocSize }, addr) ∧
      mHdr.size = mGrown.size ∧
      (∀ x, x < s.heapCursor ∨ s.heapCursor + headerBytes ≤ x → mHdr[x]? = mGrown[x]?) := by
  dsimp only
  set allocSize := align8 (headerBytes + payloadBytes)
  set mGrown := s.memory.growToFit (s.heapCursor + allocSize)
  have hU : UInt32.size = 4294967296 := rfl
  have hW : wordModulus = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have ⟨hGe, hMod8⟩ := align8_ge_and_mod (headerBytes + payloadBytes)
  set addr : Word32 := ⟨s.heapCursor, by omega⟩
  have hAl : align8 s.heapCursor = s.heapCursor := by
    have hCurAl := hF.cursorAligned
    have hAlign8 : target.heapAlignment = 8 := rfl
    rw [hAlign8] at hCurAl
    simp only [align8]; omega
  have hAlReq : align8 allocSize = allocSize := by simp only [align8]; omega
  have hWord : Word32.ofNat? s.heapCursor = some addr := by
    have hLt : s.heapCursor < wordModulus := by omega
    simp [Word32.ofNat?, hLt, addr]
  have hClass : addr.classify = .heap := by
    have hPos : 0 < s.heapCursor := by unfold heapBase at hBase; omega
    have hCurAl := hF.cursorAligned
    have hAlign8 : target.heapAlignment = 8 := rfl
    have hEven : s.heapCursor % 2 = 0 := by rw [hAlign8] at hCurAl; omega
    have hMod : s.heapCursor % target.heapAlignment = 0 := hF.cursorAligned
    simp [Word32.classify, addr, show s.heapCursor ≠ 0 by omega, hEven, hMod]
  have hGrownGe : s.heapCursor + allocSize ≤ mGrown.size := (growToFit_bytes_ge s.memory _).1
  have hAlloc : s.allocate allocSize =
      .ok ({ s with memory := mGrown, heapCursor := s.heapCursor + allocSize }, addr) := by
    unfold MemoryState.allocate
    have hNotLt : ¬ allocSize < headerBytes := by omega
    have hNotGt : ¬ wordModulus < s.heapCursor + allocSize := by omega
    simp only [hNotLt, ↓reduceIte, hAlReq, hAl, hNotGt, hWord, hClass, pure, Except.pure]
    rfl
  obtain ⟨m0, hw0, hs0, hf0⟩ := LinearMemory.writeUInt32_spec mGrown s.heapCursor kind.code (by omega)
  obtain ⟨m1, hw1, hs1, hf1⟩ := LinearMemory.writeUInt32_spec m0 (s.heapCursor + 4)
    (Header.forAllocation kind allocSize false aux0 aux1 aux2 0).flags (by omega)
  obtain ⟨m2, hw2, hs2, hf2⟩ := LinearMemory.writeUInt32_spec m1 (s.heapCursor + 8) 1 (by omega)
  obtain ⟨m3, hw3, hs3, hf3⟩ := LinearMemory.writeUInt32_spec m2 (s.heapCursor + 12)
    (UInt32.ofNat allocSize) (by omega)
  obtain ⟨m4, hw4, hs4, hf4⟩ := LinearMemory.writeUInt32_spec m3 (s.heapCursor + 16) aux0 (by omega)
  obtain ⟨m5, hw5, hs5, hf5⟩ := LinearMemory.writeUInt32_spec m4 (s.heapCursor + 20) aux1 (by omega)
  obtain ⟨m6, hw6, hs6, hf6⟩ := LinearMemory.writeUInt32_spec m5 (s.heapCursor + 24) aux2 (by omega)
  obtain ⟨m7, hw7, hs7, hf7⟩ := LinearMemory.writeUInt32_spec m6 (s.heapCursor + 28) 0 (by omega)
  have hHdrWrite : (Header.forAllocation kind allocSize false aux0 aux1 aux2 0).write mGrown addr = .ok m7 := by
    have stepW {ma mb mc : LinearMemory} {a : Nat} {v : UInt32} {ws : List UInt32}
        (h1 : ma.writeUInt32 a v = .ok mb) (h2 : mb.writeUInt32s (a + 4) ws = .ok mc) :
        ma.writeUInt32s a (v :: ws) = .ok mc := by
      simp [LinearMemory.writeUInt32s, bind, Except.bind, h1, h2]
    unfold Header.write Header.words
    change mGrown.writeUInt32s s.heapCursor
      [kind.code, (Header.forAllocation kind allocSize false aux0 aux1 aux2 0).flags,
       1, UInt32.ofNat allocSize, aux0, aux1, aux2, 0] = .ok m7
    refine stepW hw0 (stepW hw1 (stepW (by simpa [Nat.add_assoc] using hw2)
      (stepW (by simpa [Nat.add_assoc] using hw3)
        (stepW (by simpa [Nat.add_assoc] using hw4)
          (stepW (by simpa [Nat.add_assoc] using hw5)
            (stepW (by simpa [Nat.add_assoc] using hw6)
              (stepW (by simpa [Nat.add_assoc] using hw7) rfl)))))))
  have hSize7 : m7.size = mGrown.size := by omega
  have hFrame : ∀ x, x < s.heapCursor ∨ s.heapCursor + headerBytes ≤ x → m7[x]? = mGrown[x]? := by
    intro x hx
    have rb : ∀ (a b : LinearMemory), a.size = b.size → a.readByte x = b.readByte x → a[x]? = b[x]? := by
      intro a b hSz hRb
      by_cases hLt : x < a.size
      · have hLtB : x < b.size := by omega
        rw [Array.getElem?_eq_getElem hLt, Array.getElem?_eq_getElem hLtB]
        simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLt,
          Array.getElem?_eq_getElem hLtB, Except.ok.injEq] at hRb
        exact congrArg some hRb
      · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    apply rb m7 mGrown hSize7
    rw [hf7.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf6.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf5.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf4.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf3.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf2.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf1.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf0.2.2.2.2 x (by omega) (by omega) (by omega) (by omega)]
  refine ⟨m7, hHdrWrite, ?_, hSize7, hFrame⟩
  unfold MemoryState.allocateObject
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hAlloc]
  change (do
    let memory ← (Header.forAllocation kind allocSize false aux0 aux1 aux2 0).write mGrown addr
    return ({ s with memory := memory, heapCursor := s.heapCursor + allocSize }, addr)) = _
  rw [hHdrWrite]
  rfl

private theorem allocateInteger_cursor {s s' : MemoryState} {value : Int} {addr : Word32}
    (hF : s.FrontierInvariant) (hOk : allocateInteger s value = .ok (s', addr)) :
    s'.heapCursor = s.heapCursor +
      align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) := by
  obtain ⟨_, mid, _, hObj, _, hCurEq⟩ := allocateInteger_decompose s s' value addr hOk
  have hExt := MemoryState.allocateObject_extent hObj
  have hAddr := hF.allocateObject_address hObj
  rw [hCurEq, hExt, hAddr]

/-- **`ObjectWriteSpec` for arbitrary-precision heap `Integer`s** (any limb count `< 536870908`),
matching `allocateInteger` and `writeIntegerBytes`! -/
theorem bigInteger_objectWriteSpec {value : Int}
    (hLimbsSmall : (naturalLimbs (integerMagnitude value)).length < UInt32.size)
    (hAllocSmall : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) < UInt32.size) :
    ObjectWriteSpec
      (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length))
      (allocateInteger · value)
      (fun m a => writeIntegerBytes m a value) := by
  set limbs := naturalLimbs (integerMagnitude value)
  set allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
  have ⟨hGe, hMod8⟩ := align8_ge_and_mod (headerBytes + naturalLimbBytes * limbs.length)
  refine {
    least := by omega
    aligned := hMod8
    small := hAllocSmall
    pages := fun mem addr => writeIntegerBytes_pages mem addr value
    outside := fun mem {_ _} hFit out => writeIntegerBytes_outside mem hFit out
    in_eq := fun m1 m2 {_ _ _} h1 h2 hLt => writeIntegerBytes_in_eq m1 m2 h1 h2 hLt
    cursor := fun s hF {_ _} hOk => allocateInteger_cursor hF hOk
    alloc_ok := fun s hF hBase hFit => by
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      have hAlign8 : target.heapAlignment = 8 := rfl
      obtain ⟨mHdr, hHdrWrite, hObjAlloc, hHdrSize, hHdrFrame⟩ :=
        allocateIntObject_ok (kind := .integer) (payloadBytes := naturalLimbBytes * limbs.length)
          (aux0 := integerSignMagnitudeMarker) (aux1 := UInt32.ofNat limbs.length)
          (aux2 := integerSign value) hF hBase hFit
      have hGrownGe : s.heapCursor + allocSize ≤ (s.memory.growToFit (s.heapCursor + allocSize)).size :=
        (growToFit_bytes_ge s.memory (s.heapCursor + allocSize)).1
      have hHdrSz' : mHdr.size = (s.memory.growToFit (s.heapCursor + allocSize)).size := hHdrSize
      have hLimbFitHdr : s.heapCursor + headerBytes + naturalLimbBytes * (0 + limbs.length) ≤ mHdr.size := by
        rw [hHdrSz', Nat.zero_add, hB, hL]
        have h1 : headerBytes + naturalLimbBytes * limbs.length ≤ allocSize := hGe
        rw [hB, hL] at h1
        omega
      obtain ⟨mFinal, hLimbWrite, hLimbPost⟩ :=
        writeNaturalLimbs_spec mHdr s.heapCursor 0 limbs hLimbFitHdr
      have hCnt : uint32Field "integer limb count" limbs.length = .ok (UInt32.ofNat limbs.length) := by
        simp [uint32Field, hLimbsSmall]
      have hAllocInt : allocateInteger s value =
          .ok ({ s with memory := mFinal, heapCursor := s.heapCursor + allocSize },
               ⟨s.heapCursor, by
                 have : UInt32.size = 4294967296 := rfl
                 have : wordModulus = 4294967296 := rfl
                 omega⟩) := by
        unfold allocateInteger
        simp only [bind, Except.bind, pure, Except.pure, liftMemory]
        rw [hCnt]; dsimp only
        rw [hObjAlloc]; dsimp only
        rw [hLimbWrite]
      have hFinalSize : mFinal.size = (s.memory.growToFit (s.heapCursor + allocSize)).size :=
        hLimbPost.size.trans hHdrSz'
      have hFrame : ∀ x, x < s.heapCursor ∨ s.heapCursor + allocSize ≤ x →
          mFinal[x]? = (s.memory.growToFit (s.heapCursor + allocSize))[x]? := by
        intro x hx
        have hLimbByte := hLimbPost.byteFrame x (by
          have h1 : headerBytes + naturalLimbBytes * limbs.length ≤ allocSize := hGe
          rw [Nat.zero_add, hB, hL]
          rw [hB, hL] at h1
          omega)
        have hHdrEq := hHdrFrame x (by omega)
        by_cases hLt : x < mFinal.size
        · have hLtH : x < mHdr.size := by rw [← hLimbPost.size]; exact hLt
          rw [Array.getElem?_eq_getElem hLt, ← hHdrEq, Array.getElem?_eq_getElem hLtH]
          simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLt,
            Array.getElem?_eq_getElem hLtH, Except.ok.injEq] at hLimbByte
          exact congrArg some hLimbByte
        · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
      have hF' : ({ s with memory := mFinal, heapCursor := s.heapCursor + allocSize } : MemoryState).FrontierInvariant := by
        refine ⟨?_, ?_, fun idx hCur hLt => ?_⟩
        · have hCurAl := hF.cursorAligned; change (s.heapCursor + allocSize) % target.heapAlignment = 0
          rw [hAlign8] at hCurAl ⊢; omega
        · change s.heapCursor + allocSize ≤ mFinal.size; rw [hFinalSize]; exact hGrownGe
        · change s.heapCursor + allocSize ≤ idx at hCur
          change idx < mFinal.size at hLt
          rw [hFrame idx (Or.inr hCur)]
          exact (growToFit_frontierInvariant (n := s.heapCursor + allocSize) hF).unusedZero idx
            (by change s.heapCursor ≤ idx; omega) (by rw [← hFinalSize]; exact hLt)
      refine ⟨{ s with memory := mFinal, heapCursor := s.heapCursor + allocSize },
        hAllocInt, rfl, rfl, hFinalSize, hF', hFrame, fun mem hMemRel => ?_⟩
      have hZeroRel := zeroMemWords_eq_of_unusedZero hMemRel
        (growToFit_frontierInvariant (n := s.heapCursor + allocSize) hF) (by omega) (by omega) hFit
      have hHdrRel := writeIntHeader_memRel hZeroRel (by dsimp only; omega)
        (by dsimp only; omega) hHdrWrite
      have hLimbRel := writeNaturalLimbs_memRel hHdrRel
        (by
          have h1 : headerBytes + naturalLimbBytes * limbs.length ≤ allocSize := hGe
          rw [Nat.zero_add, hB, hL]
          rw [hB, hL] at h1
          omega)
        (by dsimp only; exact hLimbFitHdr)
        hLimbWrite
      exact ⟨hLimbRel.size_eq, hLimbRel.size_le, hLimbRel.byte_eq⟩ }

/-- Master reuse / bump / OOM allocation dispatcher for ANY heap `Integer`
with `(naturalLimbs (integerMagnitude value)).length < 536870908`
(exact mirror of `LinkerNatAddSubAlloc.natural_allocBlock_dispatch`)! -/
theorem integer_allocBlock_dispatch {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g allocFnIdx : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {value : Int}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hCountLt : (naturalLimbs (integerMagnitude value)).length < 536870908) :
    let s := a.host.runtime.heap
    let bytes := align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)
    (∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b1 : Store Unit),
      allocateIn (allocateInteger · value) s.released s = .ok (s', rest, addr) ∧
      addr.value + bytes < UInt32.size ∧
      addr.value + bytes ≤ b1.mem.pages * wasmPageBytes ∧
      b.mem.pages ≤ b1.mem.pages ∧
      b1.mem.pages * wasmPageBytes ≤ UInt32.size ∧
      (∀ y, heapBase ≤ y → y < s.heapCursor → (∀ r ∈ s.released, y < r.address.value ∨ r.address.value + r.bytes ≤ y) →
        b1.mem.bytes y = b.mem.bytes y) ∧
      (∀ r ∈ s.released, r.address.value ≠ addr.value →
        addr.value + bytes ≤ r.address.value ∨ r.address.value + r.bytes ≤ addr.value) ∧
      (s.heapCursor ≤ addr.value ∨ ∃ blk ∈ s.released, blk.address = addr ∧ blk.bytes = bytes) ∧
      Wasm.TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
        (fun st' vs => st' = b1 ∧ vs = [.i32 (UInt32.ofNat addr.value)]) ∧
      R (setHeap (clearFailure a) s' rest)
        { b1 with mem := writeIntegerBytes b1.mem (UInt32.ofNat addr.value) value }) ∨
    (ReleasedBlockIndex.takeExact s.released bytes = none ∧
      (UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))) ∧
      (∃ fuel, ∀ more ≥ fuel,
        Wasm.run more n allocFnIdx b [.i32 (UInt32.ofNat bytes)] {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") ∧
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b) := by
  set s := a.host.runtime.heap
  set bytes := align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hAl : bytes = 32 + 8 * (naturalLimbs (integerMagnitude value)).length := by
    simp only [bytes, align8, hB, hL]; omega
  have hBytesSmall : bytes < UInt32.size := by omega
  have hLimbsSmall : (naturalLimbs (integerMagnitude value)).length < UInt32.size := by omega
  have hLeast : headerBytes ≤ bytes := by omega
  have hAligned : bytes % 8 = 0 := by omega
  have sv := alloc.store rel
  have hStartLe := alloc.startLe rel
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans alloc.startBase hStartLe
  have hSF := alloc.frontier rel
  have hSpec := bigInteger_objectWriteSpec (value := value) hLimbsSmall hBytesSmall
  cases hTake : ReleasedBlockIndex.takeExact s.released bytes with
  | some pair =>
    obtain ⟨blk, rest⟩ := pair
    left
    obtain ⟨place, linkVal, hPlace, hBlkBytes', _, _, _, _, hLists1, hRuns⟩ :=
      allocBlock_storeView_reuse sv hBase allocAdapted allocNotImport allocFound hTake
    obtain ⟨s', hAllocIn, sv', hSF', hPage', hCur', hRestAbove, hZero', hReport'⟩ :=
      storeView_alloc_reuse hSpec sv alloc.startBase (alloc.releasedAbove rel) hSF
        (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hPlace hLists1
    obtain ⟨before, after, hRelEq, _, _, hBlkBytes⟩ := takeExact_split hTake
    have hBlkMem : blk ∈ s.released := by rw [hRelEq]; simp
    have hDeadBlk := sv.lists.dead blk hBlkMem
    have hLimBlk : blk.address.value + blk.bytes ≤ s.heapCursor := hDeadBlk.limit
    have hFitsCur : s.heapCursor < UInt32.size := sv.lists.fits
    obtain ⟨t, hRelT, hMirT⟩ := sv.memory
    have hCurInB : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRelT.size_eq, ← hMirT.cursor]; exact hMirT.frontier.cursorInBounds
    have hCapB : b.mem.pages * wasmPageBytes ≤ UInt32.size := by
      rw [← hRelT.size_eq]; exact hRelT.size_le
    let b1 : Store Unit := { b with mem := b.mem.write32 place linkVal }
    have hB1Pages : b1.mem.pages = b.mem.pages := rfl
    have hLiveUnchanged : ∀ y, heapBase ≤ y → y < s.heapCursor →
        (∀ r ∈ s.released, y < r.address.value ∨ r.address.value + r.bytes ≤ y) →
        b1.mem.bytes y = b.mem.bytes y := by
      intro y hLo _ hNotRel
      apply mem_write32_byte_outside
      rcases hPlace with rfl | ⟨r, hr, rfl⟩
      · have hSlotLt : slot bytes < 256 := slot_lt bytes
        have hEnt := entry_toNat hSlotLt
        have hHB : heapBase = 1024 := rfl; omega
      · have hPerm := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
        have hrMem : r ∈ s.released := hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hr)
        have hDeadR := sv.lists.dead r hrMem
        have hDeadLim : r.address.value + r.bytes ≤ s.heapCursor := hDeadR.limit
        have hLeastR := hMirT.least r hrMem
        have hAux3 : headerAux3Offset = 28 := rfl
        have hHeader : headerBytes = 32 := rfl
        have hLink : (linkAt r).toNat = r.address.value + headerAux3Offset := by
          unfold linkAt; unfold leastReusable at hLeastR; exact UInt32.toNat_ofNat_of_lt' (by omega)
        have hDisj := hNotRel r hrMem
        unfold leastReusable at hLeastR
        omega
    have hDisjRel : ∀ r ∈ s.released, r.address.value ≠ blk.address.value →
        blk.address.value + bytes ≤ r.address.value ∨ r.address.value + r.bytes ≤ blk.address.value := by
      intro r hr hNe
      have hPerm := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
      have hPW : (blk :: rest).Pairwise Apart := (hPerm.pairwise_iff Apart.symm).mp sv.lists.apart
      rcases List.mem_cons.mp (hPerm.mem_iff.mp hr) with rfl | hrRest
      · exact absurd rfl hNe
      · have hAp := (List.pairwise_cons.mp hPW).1 r hrRest
        unfold Apart at hAp; rw [← hBlkBytes]; exact hAp
    have hFront' : ({ s' with released := rest } : MemoryState).FrontierInvariant :=
      ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
    have hCap' : ({ b1 with mem := writeIntegerBytes b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).mem.pages ≤
        ({ b1 with mem := writeIntegerBytes b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).memoryCap n 0 := by
      simpa only [writeIntegerBytes_pages, hB1Pages, Wasm.Store.memoryCap] using alloc.cap rel
    have hKeep := alloc.keep rel sv' (by rw [hCur']; exact hStartLe) hRestAbove hFront' hPage' hZero'
      hCap' rfl rfl (fun _ _ => rfl) hReport'
    refine ⟨s', rest, blk.address, b1, hAllocIn, by omega, by rw [hB1Pages]; omega,
      Nat.le_refl _, by rw [hB1Pages]; exact hCapB, hLiveUnchanged, hDisjRel,
      .inr ⟨blk, hBlkMem, rfl, hBlkBytes⟩, hRuns, hKeep⟩
  | none =>
    by_cases hOom : UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))
    · right
      have hOomRun := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound
        memory32 hTake hLeast hAligned hBytesSmall hOom
      obtain ⟨hFull, hView⟩ := alloc.oom rel
      exact ⟨hTake, hOom, hOomRun, hFull, hView⟩
    · left
      have hFitCur : s.heapCursor + bytes < UInt32.size := by omega
      have hCapRoom : pagesFor (s.heapCursor + bytes) ≤ b.memoryCap n 0 := by
        have hCapOld := alloc.cap rel; omega
      obtain ⟨_, _, hCapB1, hRuns⟩ :=
        allocBlock_storeView_bump sv hBase (alloc.cap rel) allocAdapted allocNotImport allocFound
          memory32 hTake hLeast hAligned hFitCur hCapRoom
      obtain ⟨s', hCurLt, hAllocIn, sv', hSF', hPage', hCur', hZero', hReport'⟩ :=
        storeView_alloc_bump hSpec sv alloc.startBase hStartLe hSF
          (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hFitCur
      let b1 := bumped b g (s.heapCursor + bytes)
      have hB1PagesGe : b.mem.pages ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_left ..
      have hPagesForGe : pagesFor (s.heapCursor + bytes) ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_right ..
      have hEndInB1 : s.heapCursor + bytes ≤ b1.mem.pages * wasmPageBytes := by
        have hP : s.heapCursor + bytes ≤ pagesFor (s.heapCursor + bytes) * wasmPageBytes := by
          unfold pagesFor wasmPageBytes; omega
        exact Nat.le_trans hP (Nat.mul_le_mul_right _ hPagesForGe)
      have hB1CapLe : b1.mem.pages * wasmPageBytes ≤ UInt32.size := by
        have hP : pagesFor (s.heapCursor + bytes) * wasmPageBytes ≤ UInt32.size := by
          unfold pagesFor wasmPageBytes; omega
        obtain ⟨t, hRelT, _⟩ := sv.memory
        have hOldCap : b.mem.pages * wasmPageBytes ≤ UInt32.size := by
          rw [← hRelT.size_eq]; exact hRelT.size_le
        simp only [b1, bumped, setFrontierStore]
        by_cases hM : b.mem.pages ≤ pagesFor (s.heapCursor + bytes)
        · rw [Nat.max_eq_right hM]; exact hP
        · rw [Nat.max_eq_left (Nat.le_of_not_le hM)]; exact hOldCap
      have hLiveUnchanged : ∀ y, heapBase ≤ y → y < s.heapCursor →
          (∀ r ∈ s.released, y < r.address.value ∨ r.address.value + r.bytes ≤ y) →
          b1.mem.bytes y = b.mem.bytes y := fun _ _ _ _ => rfl
      have hDisjRel : ∀ r ∈ s.released, r.address.value ≠ s.heapCursor →
          s.heapCursor + bytes ≤ r.address.value ∨ r.address.value + r.bytes ≤ s.heapCursor := by
        intro r hr _
        exact .inr (sv.lists.dead r hr).limit
      have hCap' : ({ b1 with mem := writeIntegerBytes b1.mem (UInt32.ofNat s.heapCursor) value } : Store Unit).mem.pages ≤
          ({ b1 with mem := writeIntegerBytes b1.mem (UInt32.ofNat s.heapCursor) value } : Store Unit).memoryCap n 0 := by
        simpa only [writeIntegerBytes_pages, Wasm.Store.memoryCap] using hCapB1
      have hFront' : ({ s' with released := s.released } : MemoryState).FrontierInvariant :=
        ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
      obtain ⟨hBFrame, hGLen, hGOther⟩ := bumped_globals_frame b g (s.heapCursor + bytes)
        (writeIntegerBytes b1.mem (UInt32.ofNat s.heapCursor) value)
      have hKeep := alloc.keep rel sv' (by rw [hCur']; omega) (alloc.releasedAbove rel)
        hFront' hPage' hZero' hCap' hBFrame hGLen hGOther hReport'
      refine ⟨s', s.released, ⟨s.heapCursor, hCurLt⟩, b1, hAllocIn, hFitCur, hEndInB1,
        hB1PagesGe, hB1CapLe, hLiveUnchanged, hDisjRel, .inl (Nat.le_refl _), hRuns, hKeep⟩

/-- Executing `ResidentBigNumeric.allocateFunction` for a heap `Integer` (`count < 536870908`)
writes the exact 32-byte `writeIntHeader32` header! -/
theorem bigAllocate_int_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {count : Nat} {sign addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hCountLt : count < 536870908)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes * count))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hAddrIn : addr.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat count), .i32 sign, .i32 integerSignMagnitudeMarker,
        .i32 ObjectKind.integer.code] ++ tail)
      (fun b' out =>
        b' = { b1 with mem := (writeIntHeader32 b1.mem addr ObjectKind.integer.code
          integerSignMagnitudeMarker (UInt32.ofNat count) sign
          (UInt32.ofNat (headerBytes + naturalLimbBytes * count))) } ∧
        out = .i32 addr :: tail) := by
  have hBody : gf.body = [
      .localGet 3, .const 536870908, .ltU, .iff 0 0 [] [.call oomIdx],
      .localGet 3, .localGet 3, .add, .localSet 4,
      .localGet 4, .localGet 4, .add, .localSet 4,
      .localGet 4, .localGet 4, .add, .localSet 4,
      .const (UInt32.ofNat headerBytes), .localGet 4, .add, .call allocIdx, .localSet 5,
      .localGet 5, .localGet 0, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 5, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 5, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 5, .const (UInt32.ofNat headerBytes), .localGet 4, .add,
        .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 5, .localGet 1, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 5, .localGet 3, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 5, .localGet 2, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 5, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .localGet 5, .ret] ++
      FirTalos.functionTerminal sm ResidentBigNumeric.allocateFunction :=
    adapted_body_of_map [(oomTrapName, oomIdx), (allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentBigNumeric.allocateFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentBigNumeric.allocateFunction]
  have hLoc : gf.locals = [.i32, .i32] := by
    simp [hSig.2.1, ResidentBigNumeric.allocateFunction, FirTalos.abiKind, FirTalos.valueType,
      AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hLt : UInt32.ofNat count < 536870908 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]; exact hCountLt
  have hScale8 :
      ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) +
      ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) =
      UInt32.ofNat (naturalLimbBytes * count) := by
    apply UInt32.toNat_inj.mp
    rw [hL]
    simp only [UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : count < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 8 * count < UInt32.size)]
    omega
  have hAdd32 : UInt32.ofNat (naturalLimbBytes * count) + UInt32.ofNat headerBytes =
      UInt32.ofNat (headerBytes + naturalLimbBytes * count) := by
    apply UInt32.toNat_inj.mp
    rw [hB, hL]
    simp only [UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 8 * count < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 32 < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 32 + 8 * count < UInt32.size)]
    omega
  have hIn : ∀ off : Nat, off ≤ 28 →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > b1.mem.pages * 65536) := fun off ho => by
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    unfold wasmPageBytes headerBytes at hAddrIn; omega
  have hIn0 := hIn headerKindOffset (by decide)
  have hIn4 := hIn headerFlagsOffset (by decide)
  have hIn8 := hIn headerRefCountOffset (by decide)
  have hIn12 := hIn headerAllocationBytesOffset (by decide)
  have hIn16 := hIn headerAux0Offset (by decide)
  have hIn20 := hIn headerAux1Offset (by decide)
  have hIn24 := hIn headerAux2Offset (by decide)
  have hIn28 := hIn headerAux3Offset (by decide)
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat count), .i32 sign,
        .i32 integerSignMagnitudeMarker, .i32 ObjectKind.integer.code] ++ tail).take gf.numParams).reverse =
      { params := [.i32 ObjectKind.integer.code, .i32 integerSignMagnitudeMarker, .i32 sign,
          .i32 (UInt32.ofNat count)],
        locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 3 < 4 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_left hLt]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_const_cons, List.length_cons, List.length_nil,
    show 3 < 4 by decide, show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, hScale8, hAdd32]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro b1' _ ⟨hB1', rfl⟩; subst b1'
  have hWrPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_store32_cons, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide, show 3 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 2 by decide, show 5 - 4 = 1 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero,
    List.getElem?_cons_succ, hAdd32, hWrPages,
    ite_eq_right hIn0, ite_eq_right hIn4, ite_eq_right hIn8, ite_eq_right hIn12,
    ite_eq_right hIn16, ite_eq_right hIn20, ite_eq_right hIn24, ite_eq_right hIn28,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨by unfold writeIntHeader32; rfl, trivial⟩

/-- Executing `ResidentNumeric.allocateOneLimbFunction` for a 1-limb heap `Integer`
matches `writeIntegerBytes`! -/
theorem allocateOneLimb_int_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx allocIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {value : Int} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hLt64 : integerMagnitude value < UInt64.size)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hAddrFit : addr.toNat + (headerBytes + naturalLimbBytes) ≤ UInt32.size)
    (hAddrIn : addr.toNat + (headerBytes + naturalLimbBytes) ≤ b1.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 ((UInt64.ofNat (integerMagnitude value)) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat (integerMagnitude value)).toUInt32,
        .i32 (integerSign value), .i32 integerSignMagnitudeMarker, .i32 1, .i32 liveFlag,
        .i32 ObjectKind.integer.code] ++ tail)
      (fun b' out =>
        b' = { b1 with mem := writeIntegerBytes b1.mem addr value } ∧
        out = .i32 addr :: tail) := by
  have hBody : gf.body = [
      .const (UInt32.ofNat (headerBytes + naturalLimbBytes)),
      .call allocIdx, .localSet 7,
      .localGet 7, .localGet 0, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 7, .localGet 1, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 7, .localGet 2, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 7, .const (UInt32.ofNat (headerBytes + naturalLimbBytes)),
        .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 7, .localGet 3, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 7, .const 1, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 7, .localGet 4, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 7, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .localGet 7, .localGet 5, .store32 (UInt32.ofNat headerBytes),
      .localGet 7, .localGet 6, .store32 (UInt32.ofNat (headerBytes + 4)),
      .localGet 7, .ret] ++
      FirTalos.functionTerminal sm ResidentNumeric.allocateOneLimbFunction :=
    adapted_body_of_map [(allocateName, allocIdx)] hAdapt (by simp [hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 7 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.allocateOneLimbFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentNumeric.allocateOneLimbFunction]
  have hLoc : gf.locals = [.i32] := by
    simp [hSig.2.1, ResidentNumeric.allocateOneLimbFunction, FirTalos.abiKind, FirTalos.valueType,
      AbiKind.valueType]
  have hIn : ∀ off : Nat, off ≤ 36 →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > b1.mem.pages * 65536) := fun off ho => by
    have hU : UInt32.size = 4294967296 := rfl
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    unfold wasmPageBytes headerBytes naturalLimbBytes at hAddrIn; omega
  have hIn0 := hIn headerKindOffset (by decide)
  have hIn4 := hIn headerFlagsOffset (by decide)
  have hIn8 := hIn headerRefCountOffset (by decide)
  have hIn12 := hIn headerAllocationBytesOffset (by decide)
  have hIn16 := hIn headerAux0Offset (by decide)
  have hIn20 := hIn headerAux1Offset (by decide)
  have hIn24 := hIn headerAux2Offset (by decide)
  have hIn28 := hIn headerAux3Offset (by decide)
  have hIn32 := hIn headerBytes (by decide)
  have hIn36 := hIn (headerBytes + 4) (by decide)
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 ((UInt64.ofNat (integerMagnitude value)) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat (integerMagnitude value)).toUInt32,
        .i32 (integerSign value), .i32 integerSignMagnitudeMarker, .i32 1, .i32 liveFlag,
        .i32 ObjectKind.integer.code] ++ tail).take gf.numParams).reverse =
      { params := [.i32 ObjectKind.integer.code, .i32 liveFlag, .i32 1, .i32 integerSignMagnitudeMarker,
          .i32 (integerSign value), .i32 (UInt64.ofNat (integerMagnitude value)).toUInt32,
          .i32 ((UInt64.ofNat (integerMagnitude value)) >>> (32 : UInt64)).toUInt32],
        locals := [.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_const_cons]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro b1' _ ⟨hB1', rfl⟩; subst b1'
  have hWrPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_store32_cons, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil,
    show 0 < 7 by decide, show 1 < 7 by decide, show 2 < 7 by decide, show 3 < 7 by decide,
    show 4 < 7 by decide, show 5 < 7 by decide, show 6 < 7 by decide,
    show ¬ (7 < 7) by decide, show 7 < 7 + 1 by decide, show 7 - 7 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hWrPages, ite_eq_right hIn0, ite_eq_right hIn4, ite_eq_right hIn8, ite_eq_right hIn12,
    ite_eq_right hIn16, ite_eq_right hIn20, ite_eq_right hIn24, ite_eq_right hIn28,
    ite_eq_right hIn32, ite_eq_right hIn36,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  have hEqMem := writeOneLimb_eq_writeIntegerBytes b1.mem addr value hLt64 hAddrFit
  exact ⟨congrArg (fun m => { b1 with mem := m }) (by simpa only [writeIntHeader32] using hEqMem), trivial⟩

/-- Executing `ResidentNumeric.makeIntegerFunction` on a 1-limb heap `Integer`
(`isSmallInt value = false`, `integerMagnitude value < 2^64`) writes `writeIntegerBytes`! -/
theorem makeInteger_oneLimb_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oneLimbIdx allocIdx : Nat} {gf gOne : Wasm.Function}
    {b b1 : Wasm.Store Unit} {value : Int} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hOneAdapt : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gOne)
    (hOneFound : n.funcs[oneLimbIdx]? = some gOne)
    (hAdapt : FirTalos.function sm ResidentNumeric.makeIntegerFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hBig : WordSize.bits32.isSmallInt value = false)
    (hLt64 : integerMagnitude value < UInt64.size)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hAddrFit : addr.toNat + (headerBytes + naturalLimbBytes) ≤ UInt32.size)
    (hAddrIn : addr.toNat + (headerBytes + naturalLimbBytes) ≤ b1.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 ((UInt64.ofNat (integerMagnitude value)) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat (integerMagnitude value)).toUInt32,
        .i32 (integerSign value)] ++ tail)
      (fun b' out =>
        b' = { b1 with mem := writeIntegerBytes b1.mem addr value } ∧
        out = .i32 addr :: tail) := by
  have hOneRun := allocateOneLimb_int_runs (tail := []) hClosed hAllocCall hOneAdapt hOneFound
    hLt64 hAllocRun hAddrFit hAddrIn
  have hBody : gf.body = [
      .localGet 2, .const 0, .eq,
      .iff 0 0
        [.localGet 1, .const 1073741824, .localGet 0, .add, .ltU,
         .iff 0 0
           [.localGet 0,
            .iff 0 0
              [.const 1, .localGet 1, .sub, .localGet 1, .sub, .ret]
              [.localGet 1, .localGet 1, .add, .const 1, .add, .ret]]
           [.const ObjectKind.integer.code, .const liveFlag, .const 1,
            .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
            .call oneLimbIdx, .ret]]
        [.const ObjectKind.integer.code, .const liveFlag, .const 1,
         .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
         .call oneLimbIdx, .ret]] ++
      FirTalos.functionTerminal sm ResidentNumeric.makeIntegerFunction :=
    adapted_body_of_map [(ResidentNumeric.allocateOneLimbName, oneLimbIdx)] hAdapt
      (by simp [hOneCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.makeIntegerFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentNumeric.makeIntegerFunction]
  have hLoc : gf.locals = [] := by
    simp [hSig.2.1, ResidentNumeric.makeIntegerFunction]
  set lo : UInt32 := (UInt64.ofNat (integerMagnitude value)).toUInt32
  set hi : UInt32 := ((UInt64.ofNat (integerMagnitude value)) >>> (32 : UInt64)).toUInt32
  set sg : UInt32 := integerSign value
  have hNotSmall : ¬ (-(2 ^ 30 : Int) ≤ value ∧ value < 2 ^ 30) := by
    intro hS; rw [(isSmallInt_iff value).mpr hS] at hBig; cases hBig
  have hHiToNat : hi.toNat = integerMagnitude value / 4294967296 := by
    simp only [hi, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hLt64,
      UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    exact Nat.mod_eq_of_lt (by have : integerMagnitude value < 4294967296 * 4294967296 := hLt64; omega)
  have hLoToNat : lo.toNat = integerMagnitude value % 4294967296 := by
    simp only [lo, UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hLt64]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 hi, .i32 lo, .i32 sg] ++ tail).take gf.numParams).reverse =
      { params := [.i32 sg, .i32 lo, .i32 hi], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  have hAllocArm : ∀ (Q : Wasm.Assertion Unit),
      Q (.Return { b1 with mem := writeIntegerBytes b1.mem addr value } [.i32 addr]) →
      Wasm.wp n [.const ObjectKind.integer.code, .const liveFlag, .const 1,
        .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
        .call oneLimbIdx, .ret] Q
        b { params := [.i32 sg, .i32 lo, .i32 hi], locals := [], values := [] } := by
    intro Q hQ
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide,
      show 2 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hOneRun ?_
    rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons]
    exact hQ
  have hPostOk : FunctionBodyPost gf ([Wasm.Value.i32 hi, .i32 lo, .i32 sg] ++ tail)
      (fun b' out =>
        b' = { b1 with mem := writeIntegerBytes b1.mem addr value } ∧
        out = .i32 addr :: tail)
      (.Return { b1 with mem := writeIntegerBytes b1.mem addr value } [.i32 addr]) := by
    simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, List.length_cons, List.length_nil, show 2 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl
  by_cases hHiZero : hi = 0
  · rw [ite_eq_left hHiZero, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hMagEq : integerMagnitude value = lo.toNat := by
      have hDiv0 : integerMagnitude value / 4294967296 = 0 := by rw [← hHiToNat, hHiZero]; rfl
      omega
    have hNotLt : ¬ (lo < sg + 1073741824) := by
      rw [UInt32.lt_iff_toNat_lt]
      cases value with
      | ofNat m =>
        have hSg0 : sg = 0 := rfl
        rw [hSg0]; simp only [integerMagnitude_ofNat] at hMagEq
        simp only [Int.ofNat_eq_natCast] at hNotSmall
        change ¬ (lo.toNat < ((0 : UInt32) + 1073741824).toNat)
        have hLim : ((0 : UInt32) + 1073741824).toNat = 1073741824 := by decide
        rw [hLim]; omega
      | negSucc m =>
        have hSg1 : sg = 1 := rfl
        rw [hSg1]; simp only [integerMagnitude_negSucc] at hMagEq
        simp only [Int.negSucc_eq] at hNotSmall
        change ¬ (lo.toNat < ((1 : UInt32) + 1073741824).toNat)
        have hLim : ((1 : UInt32) + 1073741824).toNat = 1073741825 := by decide
        rw [hLim]; omega
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNotLt]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    exact hAllocArm _ hPostOk
  · rw [ite_eq_right hHiZero, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    exact hAllocArm _ hPostOk

/-- OOM trap propagation through `ResidentNumeric.makeIntegerFunction` on a 1-limb heap `Integer`. -/
theorem makeInteger_oneLimb_oom_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oneLimbIdx allocIdx : Nat} {gf gOne : Wasm.Function}
    {b bOom : Wasm.Store Unit} {value : Int} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hOneAdapt : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gOne)
    (hOneFound : n.funcs[oneLimbIdx]? = some gOne)
    (hAdapt : FirTalos.function sm ResidentNumeric.makeIntegerFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hBig : WordSize.bits32.isSmallInt value = false)
    (hLt64 : integerMagnitude value < UInt64.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 ((UInt64.ofNat (integerMagnitude value)) >>> (32 : UInt64)).toUInt32,
          .i32 (UInt64.ofNat (integerMagnitude value)).toUInt32,
          .i32 (integerSign value)] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hOneOom := allocateOneLimb_oom_runs (tail := [])
    (k := ObjectKind.integer.code) (f := liveFlag) (rc := 1) (mk := integerSignMagnitudeMarker)
    (a2 := integerSign value)
    (lo := (UInt64.ofNat (integerMagnitude value)).toUInt32)
    (hi := ((UInt64.ofNat (integerMagnitude value)) >>> (32 : UInt64)).toUInt32)
    hClosed hAllocCall hOneAdapt hOneFound hAllocOom
  have hBody : gf.body = [
      .localGet 2, .const 0, .eq,
      .iff 0 0
        [.localGet 1, .const 1073741824, .localGet 0, .add, .ltU,
         .iff 0 0
           [.localGet 0,
            .iff 0 0
              [.const 1, .localGet 1, .sub, .localGet 1, .sub, .ret]
              [.localGet 1, .localGet 1, .add, .const 1, .add, .ret]]
           [.const ObjectKind.integer.code, .const liveFlag, .const 1,
            .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
            .call oneLimbIdx, .ret]]
        [.const ObjectKind.integer.code, .const liveFlag, .const 1,
         .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
         .call oneLimbIdx, .ret]] ++
      FirTalos.functionTerminal sm ResidentNumeric.makeIntegerFunction :=
    adapted_body_of_map [(ResidentNumeric.allocateOneLimbName, oneLimbIdx)] hAdapt
      (by simp [hOneCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.makeIntegerFunction]
  have hLoc : gf.locals = [] := by
    simp [hSig.2.1, ResidentNumeric.makeIntegerFunction]
  set lo : UInt32 := (UInt64.ofNat (integerMagnitude value)).toUInt32
  set hi : UInt32 := ((UInt64.ofNat (integerMagnitude value)) >>> (32 : UInt64)).toUInt32
  set sg : UInt32 := integerSign value
  have hNotSmall : ¬ (-(2 ^ 30 : Int) ≤ value ∧ value < 2 ^ 30) := by
    intro hS; rw [(isSmallInt_iff value).mpr hS] at hBig; cases hBig
  have hHiToNat : hi.toNat = integerMagnitude value / 4294967296 := by
    simp only [hi, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hLt64,
      UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    exact Nat.mod_eq_of_lt (by have : integerMagnitude value < 4294967296 * 4294967296 := hLt64; omega)
  have hLoToNat : lo.toNat = integerMagnitude value % 4294967296 := by
    simp only [lo, UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hLt64]
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 hi, .i32 lo, .i32 sg] ++ tail).take gf.numParams).reverse =
      { params := [.i32 sg, .i32 lo, .i32 hi], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  have hTrapArm : ∀ (Q : Wasm.Assertion Unit), Q (.Trap bOom "unreachable") →
      Wasm.wp n [.const ObjectKind.integer.code, .const liveFlag, .const 1,
        .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
        .call oneLimbIdx, .ret] Q
        b { params := [.i32 sg, .i32 lo, .i32 hi], locals := [], values := [] } := by
    intro Q hQ
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide,
      show 2 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    exact wp_call_trap hOneOom hQ
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, List.length_cons, List.length_nil, show 2 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_iff_cons rfl
  by_cases hHiZero : hi = 0
  · rw [ite_eq_left hHiZero, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hMagEq : integerMagnitude value = lo.toNat := by
      have hDiv0 : integerMagnitude value / 4294967296 = 0 := by rw [← hHiToNat, hHiZero]; rfl
      omega
    have hNotLt : ¬ (lo < sg + 1073741824) := by
      rw [UInt32.lt_iff_toNat_lt]
      cases value with
      | ofNat m =>
        have hSg0 : sg = 0 := rfl
        rw [hSg0]; simp only [integerMagnitude_ofNat] at hMagEq
        simp only [Int.ofNat_eq_natCast] at hNotSmall
        change ¬ (lo.toNat < ((0 : UInt32) + 1073741824).toNat)
        have hLim : ((0 : UInt32) + 1073741824).toNat = 1073741824 := by decide
        rw [hLim]; omega
      | negSucc m =>
        have hSg1 : sg = 1 := rfl
        rw [hSg1]; simp only [integerMagnitude_negSucc] at hMagEq
        simp only [Int.negSucc_eq] at hNotSmall
        change ¬ (lo.toNat < ((1 : UInt32) + 1073741824).toNat)
        have hLim : ((1 : UInt32) + 1073741824).toNat = 1073741825 := by decide
        rw [hLim]; omega
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNotLt]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    exact hTrapArm _ rfl
  · rw [ite_eq_right hHiZero, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    exact hTrapArm _ rfl

/-- Executing `ResidentNumeric.integerSumFunction` when `x + y < 2^64` delegates directly
to `ResidentNumeric.makeIntegerFunction` with `(sign, low(x+y), high(x+y))`! -/
theorem integerSum_of_makeInteger_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx makeIdx : Nat} {gf gMake : Wasm.Function}
    {b bOut : Wasm.Store Unit} {sign : UInt32} {x y : Nat} {wOut : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hMakeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIdx)
    (hMakeFound : n.funcs[makeIdx]? = some gMake)
    (hAdapt : FirTalos.function sm ResidentNumeric.integerSumFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hSumLt : x + y < UInt64.size)
    (hMakeRun : Wasm.TerminatesWith {} n makeIdx b
      [.i32 ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32,
       .i32 (UInt64.ofNat (x + y)).toUInt32, .i32 sign]
      (fun st' vs => st' = bOut ∧ vs = [.i32 wOut])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32, .i32 (UInt64.ofNat y).toUInt32,
        .i32 ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32, .i32 (UInt64.ofNat x).toUInt32,
        .i32 sign] ++ tail)
      (fun b' out => b' = bOut ∧ out = .i32 wOut :: tail) := by
  have _ := hMakeFound
  have hBody : gf.body = [
      .localGet 1, .localGet 3, .add, .localSet 5,
      .localGet 5, .localGet 1, .ltU, .localSet 7,
      .localGet 2, .localGet 4, .add, .localSet 6,
      .localGet 6, .localGet 2, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 6, .localGet 7, .add, .localSet 6,
      .localGet 6, .localGet 7, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 0, .localGet 5, .localGet 6, .call makeIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentNumeric.integerSumFunction :=
    adapted_body_of_map [(ResidentNumeric.makeIntegerName, makeIdx)] hAdapt
      (by simp [hMakeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.integerSumFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentNumeric.integerSumFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    rw [hSig.2.1]; rfl
  have hXLt : x < UInt64.size := by omega
  have hYLt : y < UInt64.size := by omega
  have hLowSum : (UInt64.ofNat y).toUInt32 + (UInt64.ofNat x).toUInt32 =
      (UInt64.ofNat (x + y)).toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt64.toNat_toUInt32,
      UInt64.toNat_ofNat_of_lt' hXLt, UInt64.toNat_ofNat_of_lt' hYLt,
      UInt64.toNat_ofNat_of_lt' hSumLt]
    change (y % 4294967296 + x % 4294967296) % 4294967296 = (x + y) % 4294967296; omega
  have hCarryNat : (if (UInt64.ofNat (x + y)).toUInt32 < (UInt64.ofNat x).toUInt32 then (1 : UInt32) else 0).toNat =
      if x % 4294967296 + y % 4294967296 ≥ 4294967296 then 1 else 0 := by
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; rw [UInt32.lt_iff_toNat_lt, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
        UInt64.toNat_ofNat_of_lt' hSumLt, UInt64.toNat_ofNat_of_lt' hXLt] at h1
      change (x + y) % 4294967296 < x % 4294967296 at h1; omega
    · exfalso; rw [UInt32.lt_iff_toNat_lt, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
        UInt64.toNat_ofNat_of_lt' hSumLt, UInt64.toNat_ofNat_of_lt' hXLt] at h1
      change ¬ ((x + y) % 4294967296 < x % 4294967296) at h1; omega
    · rfl
  have hNoOv1 : ¬ (((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32 +
      ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32 < ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
      UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' hXLt, UInt64.toNat_ofNat_of_lt' hYLt]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    have hS : x + y < 4294967296 * 4294967296 := hSumLt
    change ¬ ((y / 4294967296 % 4294967296 + x / 4294967296 % 4294967296) % 4294967296 <
      x / 4294967296 % 4294967296)
    omega
  have hHighSum :
      (if (UInt64.ofNat (x + y)).toUInt32 < (UInt64.ofNat x).toUInt32 then (1 : UInt32) else 0) +
      (((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32 + ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32) =
      ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, hCarryNat, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' hXLt, UInt64.toNat_ofNat_of_lt' hYLt,
      UInt64.toNat_ofNat_of_lt' hSumLt, UInt64.reduceToNat, Nat.reduceMod,
      Nat.shiftRight_eq_div_pow, Nat.reducePow]
    have hS : x + y < 4294967296 * 4294967296 := hSumLt
    split_ifs <;> omega
  have hNoOv2 : ¬ (((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32 <
      if (UInt64.ofNat (x + y)).toUInt32 < (UInt64.ofNat x).toUInt32 then (1 : UInt32) else 0) := by
    rw [UInt32.lt_iff_toNat_lt, hCarryNat, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' hSumLt]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    have hS : x + y < 4294967296 * 4294967296 := hSumLt
    split_ifs <;> omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat y).toUInt32,
        .i32 ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat x).toUInt32, .i32 sign] ++ tail).take gf.numParams).reverse =
      { params := [.i32 sign, .i32 (UInt64.ofNat x).toUInt32,
          .i32 ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32,
          .i32 (UInt64.ofNat y).toUInt32,
          .i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show 3 < 5 by decide, show 4 < 5 by decide,
    show ¬ (5 < 5) by decide, show 5 < 5 + 3 by decide, show 5 - 5 = 0 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 3 by decide, show 6 - 5 = 1 by decide,
    show ¬ (7 < 5) by decide, show 7 < 5 + 3 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hLowSum, ite_eq_right hNoOv1]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (6 < 5) by decide, show 6 < 5 + 3 by decide, show 6 - 5 = 1 by decide,
    show ¬ (7 < 5) by decide, show 7 < 5 + 3 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hHighSum, ite_eq_right hNoOv2]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 5 by decide, show ¬ (5 < 5) by decide, show 5 < 5 + 3 by decide, show 5 - 5 = 0 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 3 by decide, show 6 - 5 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hMakeRun ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- OOM trap propagation through `ResidentNumeric.integerSumFunction`. -/
theorem integerSum_oom_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx makeIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {sign : UInt32} {x y : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hMakeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.integerSumFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hSumLt : x + y < UInt64.size)
    (hMakeOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n makeIdx b
        [.i32 ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32,
         .i32 (UInt64.ofNat (x + y)).toUInt32, .i32 sign] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32, .i32 (UInt64.ofNat y).toUInt32,
          .i32 ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32, .i32 (UInt64.ofNat x).toUInt32,
          .i32 sign] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body = [
      .localGet 1, .localGet 3, .add, .localSet 5,
      .localGet 5, .localGet 1, .ltU, .localSet 7,
      .localGet 2, .localGet 4, .add, .localSet 6,
      .localGet 6, .localGet 2, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 6, .localGet 7, .add, .localSet 6,
      .localGet 6, .localGet 7, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 0, .localGet 5, .localGet 6, .call makeIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentNumeric.integerSumFunction :=
    adapted_body_of_map [(ResidentNumeric.makeIntegerName, makeIdx)] hAdapt
      (by simp [hMakeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 5 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.integerSumFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    rw [hSig.2.1]; rfl
  have hXLt : x < UInt64.size := by omega
  have hYLt : y < UInt64.size := by omega
  have hLowSum : (UInt64.ofNat y).toUInt32 + (UInt64.ofNat x).toUInt32 =
      (UInt64.ofNat (x + y)).toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt64.toNat_toUInt32,
      UInt64.toNat_ofNat_of_lt' hXLt, UInt64.toNat_ofNat_of_lt' hYLt,
      UInt64.toNat_ofNat_of_lt' hSumLt]
    change (y % 4294967296 + x % 4294967296) % 4294967296 = (x + y) % 4294967296; omega
  have hCarryNat : (if (UInt64.ofNat (x + y)).toUInt32 < (UInt64.ofNat x).toUInt32 then (1 : UInt32) else 0).toNat =
      if x % 4294967296 + y % 4294967296 ≥ 4294967296 then 1 else 0 := by
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; rw [UInt32.lt_iff_toNat_lt, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
        UInt64.toNat_ofNat_of_lt' hSumLt, UInt64.toNat_ofNat_of_lt' hXLt] at h1
      change (x + y) % 4294967296 < x % 4294967296 at h1; omega
    · exfalso; rw [UInt32.lt_iff_toNat_lt, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
        UInt64.toNat_ofNat_of_lt' hSumLt, UInt64.toNat_ofNat_of_lt' hXLt] at h1
      change ¬ ((x + y) % 4294967296 < x % 4294967296) at h1; omega
    · rfl
  have hNoOv1 : ¬ (((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32 +
      ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32 < ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
      UInt64.toNat_shiftRight, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' hXLt, UInt64.toNat_ofNat_of_lt' hYLt]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    have hS : x + y < 4294967296 * 4294967296 := hSumLt
    change ¬ ((y / 4294967296 % 4294967296 + x / 4294967296 % 4294967296) % 4294967296 <
      x / 4294967296 % 4294967296)
    omega
  have hHighSum :
      (if (UInt64.ofNat (x + y)).toUInt32 < (UInt64.ofNat x).toUInt32 then (1 : UInt32) else 0) +
      (((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32 + ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32) =
      ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, hCarryNat, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' hXLt, UInt64.toNat_ofNat_of_lt' hYLt,
      UInt64.toNat_ofNat_of_lt' hSumLt, UInt64.reduceToNat, Nat.reduceMod,
      Nat.shiftRight_eq_div_pow, Nat.reducePow]
    have hS : x + y < 4294967296 * 4294967296 := hSumLt
    split_ifs <;> omega
  have hNoOv2 : ¬ (((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32 <
      if (UInt64.ofNat (x + y)).toUInt32 < (UInt64.ofNat x).toUInt32 then (1 : UInt32) else 0) := by
    rw [UInt32.lt_iff_toNat_lt, hCarryNat, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' hSumLt]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    have hS : x + y < 4294967296 * 4294967296 := hSumLt
    split_ifs <;> omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat y).toUInt32,
        .i32 ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat x).toUInt32, .i32 sign] ++ tail).take gf.numParams).reverse =
      { params := [.i32 sign, .i32 (UInt64.ofNat x).toUInt32,
          .i32 ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32,
          .i32 (UInt64.ofNat y).toUInt32,
          .i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show 1 < 5 by decide, show 2 < 5 by decide,
    show 3 < 5 by decide, show 4 < 5 by decide,
    show ¬ (5 < 5) by decide, show 5 < 5 + 3 by decide, show 5 - 5 = 0 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 3 by decide, show 6 - 5 = 1 by decide,
    show ¬ (7 < 5) by decide, show 7 < 5 + 3 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hLowSum, ite_eq_right hNoOv1]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (6 < 5) by decide, show 6 < 5 + 3 by decide, show 6 - 5 = 1 by decide,
    show ¬ (7 < 5) by decide, show 7 < 5 + 3 by decide, show 7 - 5 = 2 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ,
    List.getElem?_cons_zero, List.getElem?_cons_succ, hHighSum, ite_eq_right hNoOv2]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 5 by decide, show ¬ (5 < 5) by decide, show 5 < 5 + 3 by decide, show 5 - 5 = 0 by decide,
    show ¬ (6 < 5) by decide, show 6 < 5 + 3 by decide, show 6 - 5 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  exact wp_call_trap hMakeOom rfl

/-- When `takeExact bytes = none` and `allocateIn (allocateInteger · value)` succeeds,
it bumped `s.heapCursor` by `bytes` and kept `s.released` unchanged! -/
theorem allocateInteger_bump_of_takeNone {s s' : MemoryState} {rest' : ReleasedBlockIndex}
    {addr' : Word32} {value : Int}
    (hF : s.FrontierInvariant)
    (hCountLt : (naturalLimbs (integerMagnitude value)).length < 536870908)
    (hTakeNone : ReleasedBlockIndex.takeExact s.released
      (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)) = none)
    (hAl : allocateIn (allocateInteger · value) s.released s = .ok (s', rest', addr')) :
    rest' = s.released ∧
    s'.heapCursor = s.heapCursor +
      align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) := by
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) =
      32 + 8 * (naturalLimbs (integerMagnitude value)).length := by simp only [align8, hB, hL]; omega
  have hSpec := bigInteger_objectWriteSpec (value := value) (by omega) (by omega)
  have hMap : ∀ {α β : Type} (f : α → β) (x : Except ConcreteError α) (y : β),
      Except.map f x = .ok y → ∃ a, x = .ok a ∧ f a = y := by
    intro α β f x y h; cases x <;> simp [Except.map] at h; exact ⟨_, rfl, h⟩
  unfold allocateIn at hAl; dsimp only at hAl
  cases hOp0 : allocateInteger MemoryState.initial value with
  | error _ =>
    rw [hOp0] at hAl; dsimp only at hAl
    obtain ⟨⟨s1, a1⟩, hA1, hEq⟩ := hMap _ _ _ hAl
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, _⟩ := hEq
    exact ⟨rfl, hSpec.cursor s hF hA1⟩
  | ok pr0 =>
    obtain ⟨t0, a0⟩ := pr0
    rw [hOp0] at hAl; dsimp only at hAl
    have hCur0 := hSpec.cursor .initial MemoryState.initial_frontierInvariant hOp0
    rw [hCur0] at hAl
    simp only [MemoryState.initial, Nat.add_sub_cancel_left] at hAl
    rw [hTakeNone] at hAl; dsimp only at hAl
    obtain ⟨⟨s1, a1⟩, hA1, hEq⟩ := hMap _ _ _ hAl
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, _⟩ := hEq
    exact ⟨rfl, hSpec.cursor s hF hA1⟩

/-- Same bump-cursor lemma for arbitrary-precision `allocateNatural`. -/
theorem allocateNatural_bump_of_takeNone {s s' : MemoryState} {rest' : ReleasedBlockIndex}
    {addr' : Word32} {value : Nat}
    (hF : s.FrontierInvariant)
    (hLarge : maxImmediatePayload < value)
    (hCountLt : (naturalLimbs value).length < 536870908)
    (hTakeNone : ReleasedBlockIndex.takeExact s.released
      (align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) = none)
    (hAl : allocateIn (allocateNatural · value) s.released s = .ok (s', rest', addr')) :
    rest' = s.released ∧
    s'.heapCursor = s.heapCursor +
      align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) := by
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) =
      32 + 8 * (naturalLimbs value).length := by simp only [align8, hB, hL]; omega
  have hSpec := bigNatural_objectWriteSpec (value := value) hLarge (by omega) (by omega)
  have hMap : ∀ {α β : Type} (f : α → β) (x : Except ConcreteError α) (y : β),
      Except.map f x = .ok y → ∃ a, x = .ok a ∧ f a = y := by
    intro α β f x y h; cases x <;> simp [Except.map] at h; exact ⟨_, rfl, h⟩
  unfold allocateIn at hAl; dsimp only at hAl
  cases hOp0 : allocateNatural MemoryState.initial value with
  | error _ =>
    rw [hOp0] at hAl; dsimp only at hAl
    obtain ⟨⟨s1, a1⟩, hA1, hEq⟩ := hMap _ _ _ hAl
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, _⟩ := hEq
    exact ⟨rfl, hSpec.cursor s hF hA1⟩
  | ok pr0 =>
    obtain ⟨t0, a0⟩ := pr0
    rw [hOp0] at hAl; dsimp only at hAl
    have hCur0 := hSpec.cursor .initial MemoryState.initial_frontierInvariant hOp0
    rw [hCur0] at hAl
    simp only [MemoryState.initial, Nat.add_sub_cancel_left] at hAl
    rw [hTakeNone] at hAl; dsimp only at hAl
    obtain ⟨⟨s1, a1⟩, hA1, hEq⟩ := hMap _ _ _ hAl
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, _⟩ := hEq
    exact ⟨rfl, hSpec.cursor s hF hA1⟩

/-- If Wasm OOMed while the host succeeded by bumping `heapCursor + bytes < UInt32.size`,
then the bounded-mode resource disjunction forces `cut (setFrontierStore b0 g oomFrontierMark)`! -/
theorem alloc_oom_forces_cut {n : Wasm.Module} {cut : Store Unit → Prop} {g bytes : Nat}
    {a0 a' : Store Host} {b0 : Store Unit}
    (hOomCond : UInt32.size ≤ a0.host.runtime.heap.heapCursor + bytes ∨
      b0.mem.pages < pagesFor (a0.host.runtime.heap.heapCursor + bytes) ∧
        b0.memoryCap n 0 < pagesFor (a0.host.runtime.heap.heapCursor + bytes))
    (hCurMatch : a'.host.runtime.heap.heapCursor = a0.host.runtime.heap.heapCursor + bytes)
    (hRes : (a'.host.runtime.heap.heapCursor < UInt32.size ∧ b0.memoryCap n 0 = 65536) ∨
      cut (setFrontierStore b0 g oomFrontierMark)) :
    cut (setFrontierStore b0 g oomFrontierMark) := by
  rcases hRes with ⟨hPostCur, hCap65⟩ | hCut
  · exfalso
    have hEnd : a0.host.runtime.heap.heapCursor + bytes < UInt32.size := by omega
    rcases hOomCond with hGe | ⟨_, hCapLt⟩
    · omega
    · have hPagesLe : pagesFor (a0.host.runtime.heap.heapCursor + bytes) ≤ 65536 := by
        unfold pagesFor wasmPageBytes
        have hU : UInt32.size = 4294967296 := rfl
        omega
      omega
  · exact hCut

end IntegerAlloc

/-! ## Section 3: Transitive helper extraction from `Site` (`AccessCoreInstalled`, `NatAbsInstalled`,
`NegSuccInstalled`, `IntCombineAllInstalled`) -/

section TransitiveExtraction

private theorem coreCallee_trans
    {linked : FwModule} {bytes : ByteArray} {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (kept : Kept linked.functions (intArithNumericHelpers ++ intArithBigHelpers))
    (f : FwFunction) (callee : Name)
    (hMem : f ∈ intArithNumericHelpers ++ intArithBigHelpers)
    (hThere : ∃ h ∈ linked.functions, h.name = f.name)
    (hCalls : .declaration callee ∈ Linker.targets f.body) :
    ∃ g ∈ linked.functions, g.name = callee := by
  obtain ⟨k, hKMem, hSame⟩ := kept f hMem hThere
  exact FirTalos.Binary.NatDecisionContract.callee_of_mem_closed d hKMem (by rw [hSame.body]; exact hCalls)

private theorem coreEntry_of_ret
    {linked : FwModule} {bytes : ByteArray} {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (kept : Kept linked.functions (intArithNumericHelpers ++ intArithBigHelpers))
    (f : FwFunction) (hMem : f ∈ intArithNumericHelpers ++ intArithBigHelpers)
    (hRet : f.body.getLast? = some .ret)
    (hThere : ∃ h ∈ linked.functions, h.name = f.name) :
    ∃ (idx : Nat) (fn : Wasm.Function),
      FirTalos.callIndex? linked (.declaration f.name) = some idx ∧
      FirTalos.function linked f = .ok fn ∧
      (translated linked rows).imports[idx]? = none ∧
      (translated linked rows).funcs[idx - (translated linked rows).imports.length]? = some fn := by
  obtain ⟨k, hKMem, hSame⟩ := kept f hMem hThere
  exact helperEntry_of_adapt d hKMem hSame (fun gk hAd =>
    function_of_same_last_ret d.valid hKMem hSame hAd hRet)

private theorem coreEntry_of_noLocals
    {linked : FwModule} {bytes : ByteArray} {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (kept : Kept linked.functions (intArithNumericHelpers ++ intArithBigHelpers))
    (f : FwFunction) (hMem : f ∈ intArithNumericHelpers ++ intArithBigHelpers)
    (hNoLoc : f.locals = #[])
    (hThere : ∃ h ∈ linked.functions, h.name = f.name) :
    ∃ (idx : Nat) (fn : Wasm.Function),
      FirTalos.callIndex? linked (.declaration f.name) = some idx ∧
      FirTalos.function linked f = .ok fn ∧
      (translated linked rows).imports[idx]? = none ∧
      (translated linked rows).funcs[idx - (translated linked rows).imports.length]? = some fn := by
  obtain ⟨k, hKMem, hSame⟩ := kept f hMem hThere
  have hKL : k.locals = #[] := by
    have hS := hSame.locals
    rw [hNoLoc] at hS
    cases hL : k.locals.toList with
    | nil => exact Array.toList_inj.mp (by simpa using hL)
    | cons _ _ => simp [Linker.slots, hL] at hS
  have hEq : k = f := same_eq_of_locals_eq hSame (hKL.trans hNoLoc.symm)
  subst hEq
  exact helperEntry_of_adapt d hKMem (Same.refl k) (fun _ h => h)

private theorem mapM_except_getElem? {ε α β : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {a : α},
      xs.mapM f = .ok ys → xs[i]? = some a → ∃ b, ys[i]? = some b ∧ f a = .ok b
  | [], _, _, _, _, h => by simp at h
  | x :: xs, ys, i, a, hMap, hAt => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hMap
    cases hx : f x with
    | error e => simp [hx] at hMap
    | ok b =>
      simp only [hx] at hMap
      cases hxs : xs.mapM f with
      | error e => simp [hxs] at hMap
      | ok bs =>
        simp only [hxs, Except.ok.injEq] at hMap
        subst hMap
        cases i with
        | zero => simp at hAt; subst hAt; exact ⟨b, rfl, hx⟩
        | succ i' => simpa using mapM_except_getElem? hxs (by simpa using hAt)

private theorem coreEntry_of_same
    {linked : FwModule} {bytes : ByteArray} {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (kept : Kept linked.functions (intArithNumericHelpers ++ intArithBigHelpers))
    (f : FwFunction) (hMem : f ∈ intArithNumericHelpers ++ intArithBigHelpers)
    (hThere : ∃ h ∈ linked.functions, h.name = f.name) :
    ∃ (idx : Nat) (actual : FwFunction) (fn : Wasm.Function),
      FirTalos.callIndex? linked (.declaration f.name) = some idx ∧
      Same f actual ∧
      FirTalos.function linked actual = .ok fn ∧
      (translated linked rows).funcs[idx]? = some fn := by
  obtain ⟨k, hKMem, hSame⟩ := kept f hMem hThere
  obtain ⟨idx, hFind, hAt, _⟩ := Linker.find_name d.valid hKMem
  rw [hSame.name] at hFind
  have hCall : FirTalos.callIndex? linked (.declaration f.name) = some idx := by
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?,
      d.closed, hFind]
  obtain ⟨fn, hRow, hAdaptK⟩ := mapM_except_getElem? d.translated (Array.getElem?_toList.trans hAt)
  exact ⟨idx, k, fn, hCall, hSame, hAdaptK, by simpa [translated, d.closed] using hRow⟩

private theorem callIndex_of_mem_closed
    {linked : FwModule} {bytes : ByteArray} {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    {nm : Name} (hThere : ∃ g ∈ linked.functions, g.name = nm) :
    ∃ idx, FirTalos.callIndex? linked (.declaration nm) = some idx := by
  obtain ⟨g, hGMem, hGName⟩ := hThere
  obtain ⟨idx, hFind, _, _⟩ := Linker.find_name d.valid hGMem
  rw [hGName] at hFind
  exact ⟨idx, by simp [FirTalos.callIndex?, FirTalos.findImportTarget?,
    FirTalos.findFunctionTarget?, d.closed, hFind]⟩

private theorem allocEntry_of_heapStart
    {linked : FwModule} {bytes : ByteArray} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (d : Decoded linked bytes rows decoded) (frontier : Linker.HeapStart linked g) :
    ∃ (allocIdx : Nat) (allocFn : Wasm.Function),
      FirTalos.callIndex? linked (.declaration allocateName) = some allocIdx ∧
      FirTalos.function linked (allocateFunction g) = .ok allocFn ∧
      (translated linked rows).funcs[allocIdx]? = some allocFn := by
  obtain ⟨idx, fn, hCall, hAd, _, hIn⟩ :=
    helperEntry_of_adapt d frontier.allocator (Same.refl _) (fun _ h => h)
  have hImpNil : (translated linked rows).imports = [] := by simp [translated, d.closed]
  rw [hImpNil] at hIn
  exact ⟨idx, fn, hCall, hAd, by simpa using hIn⟩

/-- Shared 10-helper accessor + validation core installed by EVERY clean `Int` op
(`validateCommon`, `naturalCount/Low/High`, `integerCount/Low/High`, `magnitudeCount/Low/High`). -/
structure AccessCoreInstalled (sm : FwModule) (n : Wasm.Module) where
  validateCommonIdx : Nat
  validateCommonFn : Wasm.Function
  validateCommonAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIdx
  validateCommonAdapted : FirTalos.function sm ResidentBigNumeric.validateCommonFunction = .ok validateCommonFn
  validateCommonFound : n.funcs[validateCommonIdx]? = some validateCommonFn

  naturalCountIdx : Nat
  naturalCountFn : Wasm.Function
  naturalCountAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some naturalCountIdx
  naturalCountAdapted : FirTalos.function sm ResidentBigNumeric.naturalCountFunction = .ok naturalCountFn
  naturalCountFound : n.funcs[naturalCountIdx]? = some naturalCountFn

  naturalLowIdx : Nat
  naturalLowFn : Wasm.Function
  naturalLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIdx
  naturalLowAdapted : FirTalos.function sm ResidentBigNumeric.naturalLowFunction = .ok naturalLowFn
  naturalLowFound : n.funcs[naturalLowIdx]? = some naturalLowFn

  naturalHighIdx : Nat
  naturalHighFn : Wasm.Function
  naturalHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIdx
  naturalHighAdapted : FirTalos.function sm ResidentBigNumeric.naturalHighFunction = .ok naturalHighFn
  naturalHighFound : n.funcs[naturalHighIdx]? = some naturalHighFn

  integerCountIdx : Nat
  integerCountFn : Wasm.Function
  integerCountAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCountName) = some integerCountIdx
  integerCountAdapted : FirTalos.function sm ResidentBigNumeric.integerCountFunction = .ok integerCountFn
  integerCountFound : n.funcs[integerCountIdx]? = some integerCountFn

  integerLowIdx : Nat
  integerLowFn : Wasm.Function
  integerLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerLowName) = some integerLowIdx
  integerLowAdapted : FirTalos.function sm ResidentBigNumeric.integerLowFunction = .ok integerLowFn
  integerLowFound : n.funcs[integerLowIdx]? = some integerLowFn

  integerHighIdx : Nat
  integerHighFn : Wasm.Function
  integerHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerHighName) = some integerHighIdx
  integerHighAdapted : FirTalos.function sm ResidentBigNumeric.integerHighFunction = .ok integerHighFn
  integerHighFound : n.funcs[integerHighIdx]? = some integerHighFn

  magnitudeCountIdx : Nat
  magnitudeCountFn : Wasm.Function
  magnitudeCountAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeCountName) = some magnitudeCountIdx
  magnitudeCountAdapted : FirTalos.function sm ResidentBigNumeric.magnitudeCountFunction = .ok magnitudeCountFn
  magnitudeCountFound : n.funcs[magnitudeCountIdx]? = some magnitudeCountFn

  magnitudeLowIdx : Nat
  magnitudeLowFn : Wasm.Function
  magnitudeLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magnitudeLowIdx
  magnitudeLowAdapted : FirTalos.function sm ResidentBigNumeric.magnitudeLowFunction = .ok magnitudeLowFn
  magnitudeLowFound : n.funcs[magnitudeLowIdx]? = some magnitudeLowFn

  magnitudeHighIdx : Nat
  magnitudeHighFn : Wasm.Function
  magnitudeHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magnitudeHighIdx
  magnitudeHighAdapted : FirTalos.function sm ResidentBigNumeric.magnitudeHighFunction = .ok magnitudeHighFn
  magnitudeHighFound : n.funcs[magnitudeHighIdx]? = some magnitudeHighFn

private theorem accessCore_of_vc_ml_mh
    {linked : FwModule} {bytes : ByteArray} {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (kept : Kept linked.functions (intArithNumericHelpers ++ intArithBigHelpers))
    (hasVC : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.validateCommonName)
    (hasML : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.magnitudeLowName)
    (hasMH : ∃ h ∈ linked.functions, h.name = ResidentBigNumeric.magnitudeHighName) :
    Nonempty (AccessCoreInstalled linked (translated linked rows)) := by
  have hImpNil : (translated linked rows).imports = [] := by simp [translated, d.closed]
  have hMC := coreCallee_trans d kept ResidentBigNumeric.magnitudeLowFunction
    ResidentBigNumeric.magnitudeCountName (by simp [intArithBigHelpers]) hasML (by decide +kernel)
  have hNC := coreCallee_trans d kept ResidentBigNumeric.magnitudeCountFunction
    ResidentBigNumeric.naturalCountName (by simp [intArithBigHelpers]) hMC (by decide +kernel)
  have hIC := coreCallee_trans d kept ResidentBigNumeric.magnitudeCountFunction
    ResidentBigNumeric.integerCountName (by simp [intArithBigHelpers]) hMC (by decide +kernel)
  have hNL := coreCallee_trans d kept ResidentBigNumeric.magnitudeLowFunction
    ResidentBigNumeric.naturalLowName (by simp [intArithBigHelpers]) hasML (by decide +kernel)
  have hIL := coreCallee_trans d kept ResidentBigNumeric.magnitudeLowFunction
    ResidentBigNumeric.integerLowName (by simp [intArithBigHelpers]) hasML (by decide +kernel)
  have hNH := coreCallee_trans d kept ResidentBigNumeric.magnitudeHighFunction
    ResidentBigNumeric.naturalHighName (by simp [intArithBigHelpers]) hasMH (by decide +kernel)
  have hIH := coreCallee_trans d kept ResidentBigNumeric.magnitudeHighFunction
    ResidentBigNumeric.integerHighName (by simp [intArithBigHelpers]) hasMH (by decide +kernel)
  obtain ⟨vcI, vcF, vcAt, vcAd, _, vcIn⟩ :=
    coreEntry_of_ret d kept ResidentBigNumeric.validateCommonFunction
      (by simp [intArithBigHelpers]) rfl hasVC
  obtain ⟨ncI, ncF, ncAt, ncAd, _, ncIn⟩ :=
    coreEntry_of_noLocals d kept ResidentBigNumeric.naturalCountFunction
      (by simp [intArithBigHelpers]) rfl hNC
  obtain ⟨icI, icF, icAt, icAd, _, icIn⟩ :=
    coreEntry_of_noLocals d kept ResidentBigNumeric.integerCountFunction
      (by simp [intArithBigHelpers]) rfl hIC
  obtain ⟨mcI, mcF, mcAt, mcAd, _, mcIn⟩ :=
    coreEntry_of_noLocals d kept ResidentBigNumeric.magnitudeCountFunction
      (by simp [intArithBigHelpers]) rfl hMC
  obtain ⟨kMC, mMC, sMC⟩ := kept ResidentBigNumeric.magnitudeCountFunction
    (by simp [intArithBigHelpers]) hMC
  obtain ⟨kNL, mNL, sNL⟩ := kept ResidentBigNumeric.naturalLowFunction
    (by simp [intArithBigHelpers]) hNL
  obtain ⟨nlI, nlF, nlAt, nlAd, _, nlIn⟩ :=
    helperEntry_of_adapt d mNL sNL
      (by rw [exact_of_same_limb d.valid mNL sNL (.inl rfl)]; exact fun _ h => h)
  obtain ⟨kNH, mNH, sNH⟩ := kept ResidentBigNumeric.naturalHighFunction
    (by simp [intArithBigHelpers]) hNH
  obtain ⟨nhI, nhF, nhAt, nhAd, _, nhIn⟩ :=
    helperEntry_of_adapt d mNH sNH
      (by rw [exact_of_same_limb d.valid mNH sNH (.inr (.inl rfl))]; exact fun _ h => h)
  obtain ⟨kIL, mIL, sIL⟩ := kept ResidentBigNumeric.integerLowFunction
    (by simp [intArithBigHelpers]) hIL
  obtain ⟨ilI, ilF, ilAt, ilAd, _, ilIn⟩ :=
    helperEntry_of_adapt d mIL sIL
      (by rw [exact_of_same_limb d.valid mIL sIL (.inr (.inr (.inl rfl)))]; exact fun _ h => h)
  obtain ⟨kIH, mIH, sIH⟩ := kept ResidentBigNumeric.integerHighFunction
    (by simp [intArithBigHelpers]) hIH
  obtain ⟨ihI, ihF, ihAt, ihAd, _, ihIn⟩ :=
    helperEntry_of_adapt d mIH sIH
      (by rw [exact_of_same_limb d.valid mIH sIH (.inr (.inr (.inr rfl)))]; exact fun _ h => h)
  obtain ⟨kML, mML, sML⟩ := kept ResidentBigNumeric.magnitudeLowFunction
    (by simp [intArithBigHelpers]) hasML
  obtain ⟨mlI, mlF, mlAt, mlAd, _, mlIn⟩ :=
    helperEntry_of_adapt d mML sML
      (by rw [exact_of_same_magnitudeLimb d.valid d.closed mML sML mMC sMC (.inl rfl)]; exact fun _ h => h)
  obtain ⟨kMH, mMH, sMH⟩ := kept ResidentBigNumeric.magnitudeHighFunction
    (by simp [intArithBigHelpers]) hasMH
  obtain ⟨mhI, mhF, mhAt, mhAd, _, mhIn⟩ :=
    helperEntry_of_adapt d mMH sMH
      (by rw [exact_of_same_magnitudeLimb d.valid d.closed mMH sMH mMC sMC (.inr rfl)]; exact fun _ h => h)
  rw [hImpNil] at vcIn ncIn icIn mcIn nlIn nhIn ilIn ihIn mlIn mhIn
  exact ⟨{
    validateCommonIdx := vcI, validateCommonFn := vcF, validateCommonAt := vcAt,
    validateCommonAdapted := vcAd, validateCommonFound := by simpa using vcIn,
    naturalCountIdx := ncI, naturalCountFn := ncF, naturalCountAt := ncAt,
    naturalCountAdapted := ncAd, naturalCountFound := by simpa using ncIn,
    naturalLowIdx := nlI, naturalLowFn := nlF, naturalLowAt := nlAt,
    naturalLowAdapted := nlAd, naturalLowFound := by simpa using nlIn,
    naturalHighIdx := nhI, naturalHighFn := nhF, naturalHighAt := nhAt,
    naturalHighAdapted := nhAd, naturalHighFound := by simpa using nhIn,
    integerCountIdx := icI, integerCountFn := icF, integerCountAt := icAt,
    integerCountAdapted := icAd, integerCountFound := by simpa using icIn,
    integerLowIdx := ilI, integerLowFn := ilF, integerLowAt := ilAt,
    integerLowAdapted := ilAd, integerLowFound := by simpa using ilIn,
    integerHighIdx := ihI, integerHighFn := ihF, integerHighAt := ihAt,
    integerHighAdapted := ihAd, integerHighFound := by simpa using ihIn,
    magnitudeCountIdx := mcI, magnitudeCountFn := mcF, magnitudeCountAt := mcAt,
    magnitudeCountAdapted := mcAd, magnitudeCountFound := by simpa using mcIn,
    magnitudeLowIdx := mlI, magnitudeLowFn := mlF, magnitudeLowAt := mlAt,
    magnitudeLowAdapted := mlAd, magnitudeLowFound := by simpa using mlIn,
    magnitudeHighIdx := mhI, magnitudeHighFn := mhF, magnitudeHighAt := mhAt,
    magnitudeHighAdapted := mhAd, magnitudeHighFound := by simpa using mhIn }⟩

/-- Complete minimal transitive closure installed whenever `Int.natAbs` survives pruning. -/
structure NatAbsInstalled (sm : FwModule) (n : Wasm.Module) (g : Nat) where
  closed : n.imports = []
  memory32 : n.memIs64 = false
  access : AccessCoreInstalled sm n
  validateIntIdx : Nat
  validateIntFn : Wasm.Function
  validateIntAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateIntegerName) = some validateIntIdx
  validateIntAdapted : FirTalos.function sm ResidentBigNumeric.validateIntegerFunction = .ok validateIntFn
  validateIntFound : n.funcs[validateIntIdx]? = some validateIntFn
  allocIdx : Nat
  allocFn : Wasm.Function
  allocAt : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  allocAdapted : FirTalos.function sm (allocateFunction g) = .ok allocFn
  allocFound : n.funcs[allocIdx]? = some allocFn
  oomIdx : Nat
  oomAt : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  oneLimbIdx : Nat
  oneLimbFn : Wasm.Function
  oneLimbAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx
  oneLimbAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok oneLimbFn
  oneLimbFound : n.funcs[oneLimbIdx]? = some oneLimbFn
  makeNatIdx : Nat
  makeNatFn : Wasm.Function
  makeNatAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeNatIdx
  makeNatAdapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok makeNatFn
  makeNatFound : n.funcs[makeNatIdx]? = some makeNatFn
  bigAllocIdx : Nat
  bigAllocFn : Wasm.Function
  bigAllocAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some bigAllocIdx
  bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok bigAllocFn
  bigAllocFound : n.funcs[bigAllocIdx]? = some bigAllocFn
  copyFromIdx : Nat
  copyFromActual : FwFunction
  copyFromFn : Wasm.Function
  copyFromAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx
  copyFromSame : Same ResidentBigNumeric.copyFromFunction copyFromActual
  copyFromAdapted : FirTalos.function sm copyFromActual = .ok copyFromFn
  copyFromFound : n.funcs[copyFromIdx]? = some copyFromFn
  natAbsIdx : Nat
  natAbsActual : FwFunction
  natAbsFn : Wasm.Function
  natAbsAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.intNatAbsFunction.name) = some natAbsIdx
  natAbsSame : Same ResidentBigNumeric.intNatAbsFunction natAbsActual
  natAbsAdapted : FirTalos.function sm natAbsActual = .ok natAbsFn
  natAbsFound : n.funcs[natAbsIdx]? = some natAbsFn

theorem natAbsInstalled_of_compiled
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (there : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.intNatAbsFunction.name) :
    Nonempty (NatAbsInstalled art.linked (translated art.linked rows) g) := by
  have kept := compiled_intArithCore_ships compiled
  have hImpNil : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    simp [translated, Wasm.Module.memIs64, frontier.memory]
  have hNA : ResidentBigNumeric.intNatAbsFunction ∈ intArithNumericHelpers ++ intArithBigHelpers := by
    simp [intArithBigHelpers]
  have hVI := coreCallee_trans d kept _ ResidentBigNumeric.validateIntegerName hNA there (by decide +kernel)
  have hVC := coreCallee_trans d kept ResidentBigNumeric.validateIntegerFunction
    ResidentBigNumeric.validateCommonName (by simp [intArithBigHelpers]) hVI (by decide +kernel)
  have hML := coreCallee_trans d kept _ ResidentBigNumeric.magnitudeLowName hNA there (by decide +kernel)
  have hMH := coreCallee_trans d kept _ ResidentBigNumeric.magnitudeHighName hNA there (by decide +kernel)
  have hMN := coreCallee_trans d kept _ ResidentNumeric.makeNaturalName hNA there (by decide +kernel)
  have hOne := coreCallee_trans d kept ResidentNumeric.makeNaturalFunction
    ResidentNumeric.allocateOneLimbName (by simp [intArithNumericHelpers]) hMN (by decide +kernel)
  have hBA := coreCallee_trans d kept _ ResidentBigNumeric.allocateName hNA there (by decide +kernel)
  have hOom := coreCallee_trans d kept ResidentBigNumeric.allocateFunction
    oomTrapName (by simp [intArithBigHelpers]) hBA (by decide +kernel)
  have hCF := coreCallee_trans d kept _ ResidentBigNumeric.copyFromName hNA there (by decide +kernel)
  obtain ⟨acc⟩ := accessCore_of_vc_ml_mh d kept hVC hML hMH
  obtain ⟨kVC, mVC, sVC⟩ := kept ResidentBigNumeric.validateCommonFunction
    (by simp [intArithBigHelpers]) hVC
  obtain ⟨kVI, mVI, sVI⟩ := kept ResidentBigNumeric.validateIntegerFunction
    (by simp [intArithBigHelpers]) hVI
  obtain ⟨viI, viF, viAt, viAd, _, viIn⟩ :=
    helperEntry_of_adapt d mVI sVI
      (by rw [exact_of_same_validate d.valid d.closed mVI sVI mVC sVC (.inr rfl)]; exact fun _ h => h)
  obtain ⟨alI, alF, alAt, alAd, alIn⟩ := allocEntry_of_heapStart d frontier
  obtain ⟨oomI, oomAt⟩ := callIndex_of_mem_closed d hOom
  obtain ⟨oI, oF, oAt, oAd, _, oIn⟩ :=
    coreEntry_of_ret d kept ResidentNumeric.allocateOneLimbFunction
      (by simp [intArithNumericHelpers]) rfl hOne
  obtain ⟨mnI, mnF, mnAt, mnAd, _, mnIn⟩ :=
    coreEntry_of_noLocals d kept ResidentNumeric.makeNaturalFunction
      (by simp [intArithNumericHelpers]) rfl hMN
  obtain ⟨baI, baF, baAt, baAd, _, baIn⟩ :=
    coreEntry_of_ret d kept ResidentBigNumeric.allocateFunction
      (by simp [intArithBigHelpers]) rfl hBA
  obtain ⟨cfI, cfAct, cfF, cfAt, cfSame, cfAd, cfIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.copyFromFunction
      (by simp [intArithBigHelpers]) hCF
  obtain ⟨naI, naAct, naF, naAt, naSame, naAd, naIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.intNatAbsFunction hNA there
  rw [hImpNil] at viIn oIn mnIn baIn
  exact ⟨{
    closed := hImpNil, memory32 := hMem32, access := acc,
    validateIntIdx := viI, validateIntFn := viF, validateIntAt := viAt,
    validateIntAdapted := viAd, validateIntFound := by simpa using viIn,
    allocIdx := alI, allocFn := alF, allocAt := alAt, allocAdapted := alAd, allocFound := alIn,
    oomIdx := oomI, oomAt := oomAt,
    oneLimbIdx := oI, oneLimbFn := oF, oneLimbAt := oAt, oneLimbAdapted := oAd,
    oneLimbFound := by simpa using oIn,
    makeNatIdx := mnI, makeNatFn := mnF, makeNatAt := mnAt, makeNatAdapted := mnAd,
    makeNatFound := by simpa using mnIn,
    bigAllocIdx := baI, bigAllocFn := baF, bigAllocAt := baAt, bigAllocAdapted := baAd,
    bigAllocFound := by simpa using baIn,
    copyFromIdx := cfI, copyFromActual := cfAct, copyFromFn := cfF, copyFromAt := cfAt,
    copyFromSame := cfSame, copyFromAdapted := cfAd, copyFromFound := cfIn,
    natAbsIdx := naI, natAbsActual := naAct, natAbsFn := naF, natAbsAt := naAt,
    natAbsSame := naSame, natAbsAdapted := naAd, natAbsFound := naIn }⟩

/-- Complete minimal transitive closure installed whenever `Int.negSucc` survives pruning. -/
structure NegSuccInstalled (sm : FwModule) (n : Wasm.Module) (g : Nat) where
  closed : n.imports = []
  memory32 : n.memIs64 = false
  access : AccessCoreInstalled sm n
  validateNatIdx : Nat
  validateNatFn : Wasm.Function
  validateNatAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some validateNatIdx
  validateNatAdapted : FirTalos.function sm ResidentBigNumeric.validateNaturalFunction = .ok validateNatFn
  validateNatFound : n.funcs[validateNatIdx]? = some validateNatFn
  allocIdx : Nat
  allocFn : Wasm.Function
  allocAt : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  allocAdapted : FirTalos.function sm (allocateFunction g) = .ok allocFn
  allocFound : n.funcs[allocIdx]? = some allocFn
  oomIdx : Nat
  oomAt : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  oneLimbIdx : Nat
  oneLimbFn : Wasm.Function
  oneLimbAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx
  oneLimbAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok oneLimbFn
  oneLimbFound : n.funcs[oneLimbIdx]? = some oneLimbFn
  makeIntIdx : Nat
  makeIntFn : Wasm.Function
  makeIntAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIntIdx
  makeIntAdapted : FirTalos.function sm ResidentNumeric.makeIntegerFunction = .ok makeIntFn
  makeIntFound : n.funcs[makeIntIdx]? = some makeIntFn
  bigAllocIdx : Nat
  bigAllocFn : Wasm.Function
  bigAllocAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some bigAllocIdx
  bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok bigAllocFn
  bigAllocFound : n.funcs[bigAllocIdx]? = some bigAllocFn
  sumCarryIdx : Nat
  sumCarryActual : FwFunction
  sumCarryFn : Wasm.Function
  sumCarryAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.sumCarryFromName) = some sumCarryIdx
  sumCarrySame : Same ResidentBigNumeric.sumCarryFromFunction sumCarryActual
  sumCarryAdapted : FirTalos.function sm sumCarryActual = .ok sumCarryFn
  sumCarryFound : n.funcs[sumCarryIdx]? = some sumCarryFn
  writeSumIdx : Nat
  writeSumActual : FwFunction
  writeSumFn : Wasm.Function
  writeSumAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeSumFromName) = some writeSumIdx
  writeSumSame : Same ResidentBigNumeric.writeSumFromFunction writeSumActual
  writeSumAdapted : FirTalos.function sm writeSumActual = .ok writeSumFn
  writeSumFound : n.funcs[writeSumIdx]? = some writeSumFn
  decIdx : Nat
  decAt : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx
  negSuccIdx : Nat
  negSuccActual : FwFunction
  negSuccFn : Wasm.Function
  negSuccAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.intNegSuccFunction.name) = some negSuccIdx
  negSuccSame : Same ResidentBigNumeric.intNegSuccFunction negSuccActual
  negSuccAdapted : FirTalos.function sm negSuccActual = .ok negSuccFn
  negSuccFound : n.funcs[negSuccIdx]? = some negSuccFn

theorem negSuccInstalled_of_compiled
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (there : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.intNegSuccFunction.name) :
    Nonempty (NegSuccInstalled art.linked (translated art.linked rows) g) := by
  have kept := compiled_intArithCore_ships compiled
  have hImpNil : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    simp [translated, Wasm.Module.memIs64, frontier.memory]
  have hNS : ResidentBigNumeric.intNegSuccFunction ∈ intArithNumericHelpers ++ intArithBigHelpers := by
    simp [intArithBigHelpers]
  have hVN := coreCallee_trans d kept _ ResidentBigNumeric.validateNaturalName hNS there (by decide +kernel)
  have hVC := coreCallee_trans d kept ResidentBigNumeric.validateNaturalFunction
    ResidentBigNumeric.validateCommonName (by simp [intArithBigHelpers]) hVN (by decide +kernel)
  have hMI := coreCallee_trans d kept _ ResidentNumeric.makeIntegerName hNS there (by decide +kernel)
  have hOne := coreCallee_trans d kept ResidentNumeric.makeIntegerFunction
    ResidentNumeric.allocateOneLimbName (by simp [intArithNumericHelpers]) hMI (by decide +kernel)
  have hBA := coreCallee_trans d kept _ ResidentBigNumeric.allocateName hNS there (by decide +kernel)
  have hOom := coreCallee_trans d kept ResidentBigNumeric.allocateFunction
    oomTrapName (by simp [intArithBigHelpers]) hBA (by decide +kernel)
  have hSC := coreCallee_trans d kept _ ResidentBigNumeric.sumCarryFromName hNS there (by decide +kernel)
  have hWS := coreCallee_trans d kept _ ResidentBigNumeric.writeSumFromName hNS there (by decide +kernel)
  have hDecr := coreCallee_trans d kept _ ResidentRelease.decrementOnceName hNS there (by decide +kernel)
  have hML := coreCallee_trans d kept ResidentBigNumeric.sumCarryFromFunction
    ResidentBigNumeric.magnitudeLowName (by simp [intArithBigHelpers]) hSC (by decide +kernel)
  have hMH := coreCallee_trans d kept ResidentBigNumeric.sumCarryFromFunction
    ResidentBigNumeric.magnitudeHighName (by simp [intArithBigHelpers]) hSC (by decide +kernel)
  obtain ⟨acc⟩ := accessCore_of_vc_ml_mh d kept hVC hML hMH
  obtain ⟨kVC, mVC, sVC⟩ := kept ResidentBigNumeric.validateCommonFunction
    (by simp [intArithBigHelpers]) hVC
  obtain ⟨kVN, mVN, sVN⟩ := kept ResidentBigNumeric.validateNaturalFunction
    (by simp [intArithBigHelpers]) hVN
  obtain ⟨vnI, vnF, vnAt, vnAd, _, vnIn⟩ :=
    helperEntry_of_adapt d mVN sVN
      (by rw [exact_of_same_validate d.valid d.closed mVN sVN mVC sVC (.inl rfl)]; exact fun _ h => h)
  obtain ⟨alI, alF, alAt, alAd, alIn⟩ := allocEntry_of_heapStart d frontier
  obtain ⟨decI, decAt⟩ := callIndex_of_mem_closed d hDecr
  obtain ⟨oomI, oomAt⟩ := callIndex_of_mem_closed d hOom
  obtain ⟨oI, oF, oAt, oAd, _, oIn⟩ :=
    coreEntry_of_ret d kept ResidentNumeric.allocateOneLimbFunction
      (by simp [intArithNumericHelpers]) rfl hOne
  obtain ⟨miI, miF, miAt, miAd, _, miIn⟩ :=
    coreEntry_of_noLocals d kept ResidentNumeric.makeIntegerFunction
      (by simp [intArithNumericHelpers]) rfl hMI
  obtain ⟨baI, baF, baAt, baAd, _, baIn⟩ :=
    coreEntry_of_ret d kept ResidentBigNumeric.allocateFunction
      (by simp [intArithBigHelpers]) rfl hBA
  obtain ⟨scI, scAct, scF, scAt, scSame, scAd, scIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.sumCarryFromFunction
      (by simp [intArithBigHelpers]) hSC
  obtain ⟨wsI, wsAct, wsF, wsAt, wsSame, wsAd, wsIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.writeSumFromFunction
      (by simp [intArithBigHelpers]) hWS
  obtain ⟨nsI, nsAct, nsF, nsAt, nsSame, nsAd, nsIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.intNegSuccFunction hNS there
  rw [hImpNil] at vnIn oIn miIn baIn
  exact ⟨{
    closed := hImpNil, memory32 := hMem32, access := acc,
    validateNatIdx := vnI, validateNatFn := vnF, validateNatAt := vnAt,
    validateNatAdapted := vnAd, validateNatFound := by simpa using vnIn,
    allocIdx := alI, allocFn := alF, allocAt := alAt, allocAdapted := alAd, allocFound := alIn,
    oomIdx := oomI, oomAt := oomAt,
    oneLimbIdx := oI, oneLimbFn := oF, oneLimbAt := oAt, oneLimbAdapted := oAd,
    oneLimbFound := by simpa using oIn,
    makeIntIdx := miI, makeIntFn := miF, makeIntAt := miAt, makeIntAdapted := miAd,
    makeIntFound := by simpa using miIn,
    bigAllocIdx := baI, bigAllocFn := baF, bigAllocAt := baAt, bigAllocAdapted := baAd,
    bigAllocFound := by simpa using baIn,
    sumCarryIdx := scI, sumCarryActual := scAct, sumCarryFn := scF, sumCarryAt := scAt,
    sumCarrySame := scSame, sumCarryAdapted := scAd, sumCarryFound := scIn,
    writeSumIdx := wsI, writeSumActual := wsAct, writeSumFn := wsF, writeSumAt := wsAt,
    writeSumSame := wsSame, writeSumAdapted := wsAd, writeSumFound := wsIn,
    decIdx := decI, decAt := decAt,
    negSuccIdx := nsI, negSuccActual := nsAct, negSuccFn := nsF, negSuccAt := nsAt,
    negSuccSame := nsSame, negSuccAdapted := nsAd, negSuccFound := nsIn }⟩

/-- Complete minimal transitive closure installed whenever `ResidentBigNumeric.integerCombineFunction`
survives pruning (shared by `Int.add`, `Int.sub`, AND `Int.neg`!). -/
structure IntCombineAllInstalled (sm : FwModule) (n : Wasm.Module) (g : Nat) where
  closed : n.imports = []
  memory32 : n.memIs64 = false
  decCore : IntDecisionCoreInstalled sm n
  allocIdx : Nat
  allocFn : Wasm.Function
  allocAt : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  allocAdapted : FirTalos.function sm (allocateFunction g) = .ok allocFn
  allocFound : n.funcs[allocIdx]? = some allocFn
  oomIdx : Nat
  oomAt : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  oneLimbIdx : Nat
  oneLimbFn : Wasm.Function
  oneLimbAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx
  oneLimbAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok oneLimbFn
  oneLimbFound : n.funcs[oneLimbIdx]? = some oneLimbFn
  makeIntIdx : Nat
  makeIntFn : Wasm.Function
  makeIntAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIntIdx
  makeIntAdapted : FirTalos.function sm ResidentNumeric.makeIntegerFunction = .ok makeIntFn
  makeIntFound : n.funcs[makeIntIdx]? = some makeIntFn
  intSumIdx : Nat
  intSumFn : Wasm.Function
  intSumAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.integerSumName) = some intSumIdx
  intSumAdapted : FirTalos.function sm ResidentNumeric.integerSumFunction = .ok intSumFn
  intSumFound : n.funcs[intSumIdx]? = some intSumFn
  bigAllocIdx : Nat
  bigAllocFn : Wasm.Function
  bigAllocAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some bigAllocIdx
  bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok bigAllocFn
  bigAllocFound : n.funcs[bigAllocIdx]? = some bigAllocFn
  diffLowIdx : Nat
  diffLowFn : Wasm.Function
  diffLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.differenceLowName) = some diffLowIdx
  diffLowAdapted : FirTalos.function sm ResidentBigNumeric.differenceLowFunction = .ok diffLowFn
  diffLowFound : n.funcs[diffLowIdx]? = some diffLowFn
  diffHighIdx : Nat
  diffHighFn : Wasm.Function
  diffHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.differenceHighName) = some diffHighIdx
  diffHighAdapted : FirTalos.function sm ResidentBigNumeric.differenceHighFunction = .ok diffHighFn
  diffHighFound : n.funcs[diffHighIdx]? = some diffHighFn
  sumCarryIdx : Nat
  sumCarryActual : FwFunction
  sumCarryFn : Wasm.Function
  sumCarryAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.sumCarryFromName) = some sumCarryIdx
  sumCarrySame : Same ResidentBigNumeric.sumCarryFromFunction sumCarryActual
  sumCarryAdapted : FirTalos.function sm sumCarryActual = .ok sumCarryFn
  sumCarryFound : n.funcs[sumCarryIdx]? = some sumCarryFn
  writeSumIdx : Nat
  writeSumActual : FwFunction
  writeSumFn : Wasm.Function
  writeSumAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeSumFromName) = some writeSumIdx
  writeSumSame : Same ResidentBigNumeric.writeSumFromFunction writeSumActual
  writeSumAdapted : FirTalos.function sm writeSumActual = .ok writeSumFn
  writeSumFound : n.funcs[writeSumIdx]? = some writeSumFn
  diffScanIdx : Nat
  diffScanActual : FwFunction
  diffScanFn : Wasm.Function
  diffScanAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.differenceScanFromName) = some diffScanIdx
  diffScanSame : Same ResidentBigNumeric.differenceScanFromFunction diffScanActual
  diffScanAdapted : FirTalos.function sm diffScanActual = .ok diffScanFn
  diffScanFound : n.funcs[diffScanIdx]? = some diffScanFn
  writeDiffIdx : Nat
  writeDiffActual : FwFunction
  writeDiffFn : Wasm.Function
  writeDiffAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeDifferenceFromName) = some writeDiffIdx
  writeDiffSame : Same ResidentBigNumeric.writeDifferenceFromFunction writeDiffActual
  writeDiffAdapted : FirTalos.function sm writeDiffActual = .ok writeDiffFn
  writeDiffFound : n.funcs[writeDiffIdx]? = some writeDiffFn
  combineIdx : Nat
  combineActual : FwFunction
  combineFn : Wasm.Function
  combineAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combineIdx
  combineSame : Same ResidentBigNumeric.integerCombineFunction combineActual
  combineAdapted : FirTalos.function sm combineActual = .ok combineFn
  combineFound : n.funcs[combineIdx]? = some combineFn

theorem intCombineInstalled_of_compiled
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (there : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.integerCombineName) :
    Nonempty (IntCombineAllInstalled art.linked (translated art.linked rows) g) := by
  have kept := compiled_intArithCore_ships compiled
  have hImpNil : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    simp [translated, Wasm.Module.memIs64, frontier.memory]
  have hCB : ResidentBigNumeric.integerCombineFunction ∈ intArithNumericHelpers ++ intArithBigHelpers := by
    simp [intArithBigHelpers]
  have hVI := coreCallee_trans d kept _ ResidentBigNumeric.validateIntegerName hCB there (by decide +kernel)
  have hVC := coreCallee_trans d kept ResidentBigNumeric.validateIntegerFunction
    ResidentBigNumeric.validateCommonName (by simp [intArithBigHelpers]) hVI (by decide +kernel)
  have hIS := coreCallee_trans d kept _ ResidentBigNumeric.integerSignName hCB there (by decide +kernel)
  have hCmp := coreCallee_trans d kept _ ResidentBigNumeric.compareName hCB there (by decide +kernel)
  have hCmpAt := coreCallee_trans d kept ResidentBigNumeric.compareFunction
    ResidentBigNumeric.compareAtName (by simp [intArithBigHelpers]) hCmp (by decide +kernel)
  have hML := coreCallee_trans d kept ResidentBigNumeric.compareAtFunction
    ResidentBigNumeric.magnitudeLowName (by simp [intArithBigHelpers]) hCmpAt (by decide +kernel)
  have hMH := coreCallee_trans d kept ResidentBigNumeric.compareAtFunction
    ResidentBigNumeric.magnitudeHighName (by simp [intArithBigHelpers]) hCmpAt (by decide +kernel)
  have hMC := coreCallee_trans d kept ResidentBigNumeric.compareFunction
    ResidentBigNumeric.magnitudeCountName (by simp [intArithBigHelpers]) hCmp (by decide +kernel)
  have hMI := coreCallee_trans d kept _ ResidentNumeric.makeIntegerName hCB there (by decide +kernel)
  have hOne := coreCallee_trans d kept ResidentNumeric.makeIntegerFunction
    ResidentNumeric.allocateOneLimbName (by simp [intArithNumericHelpers]) hMI (by decide +kernel)
  have hISum := coreCallee_trans d kept _ ResidentNumeric.integerSumName hCB there (by decide +kernel)
  have hBA := coreCallee_trans d kept _ ResidentBigNumeric.allocateName hCB there (by decide +kernel)
  have hOom := coreCallee_trans d kept ResidentBigNumeric.allocateFunction
    oomTrapName (by simp [intArithBigHelpers]) hBA (by decide +kernel)
  have hDL := coreCallee_trans d kept _ ResidentBigNumeric.differenceLowName hCB there (by decide +kernel)
  have hDH := coreCallee_trans d kept _ ResidentBigNumeric.differenceHighName hCB there (by decide +kernel)
  have hSC := coreCallee_trans d kept _ ResidentBigNumeric.sumCarryFromName hCB there (by decide +kernel)
  have hWS := coreCallee_trans d kept _ ResidentBigNumeric.writeSumFromName hCB there (by decide +kernel)
  have hDS := coreCallee_trans d kept _ ResidentBigNumeric.differenceScanFromName hCB there (by decide +kernel)
  have hWD := coreCallee_trans d kept _ ResidentBigNumeric.writeDifferenceFromName hCB there (by decide +kernel)
  obtain ⟨acc⟩ := accessCore_of_vc_ml_mh d kept hVC hML hMH
  obtain ⟨kVC, mVC, sVC⟩ := kept ResidentBigNumeric.validateCommonFunction (by simp [intArithBigHelpers]) hVC
  obtain ⟨kVI, mVI, sVI⟩ := kept ResidentBigNumeric.validateIntegerFunction (by simp [intArithBigHelpers]) hVI
  obtain ⟨kMC, mMC, sMC⟩ := kept ResidentBigNumeric.magnitudeCountFunction (by simp [intArithBigHelpers]) hMC
  obtain ⟨kML, mML, sML⟩ := kept ResidentBigNumeric.magnitudeLowFunction (by simp [intArithBigHelpers]) hML
  obtain ⟨kMH, mMH, sMH⟩ := kept ResidentBigNumeric.magnitudeHighFunction (by simp [intArithBigHelpers]) hMH
  obtain ⟨kCA, mCA, sCA⟩ := kept ResidentBigNumeric.compareAtFunction (by simp [intArithBigHelpers]) hCmpAt
  obtain ⟨kCmp, mCmp, sCmp⟩ := kept ResidentBigNumeric.compareFunction (by simp [intArithBigHelpers]) hCmp
  obtain ⟨viI, viF, viAt, viAd, viNI, viIn⟩ :=
    helperEntry_of_adapt d mVI sVI
      (by rw [exact_of_same_validate d.valid d.closed mVI sVI mVC sVC (.inr rfl)]; exact fun _ h => h)
  obtain ⟨isI, isF, isAt, isAd, isNI, isIn⟩ :=
    coreEntry_of_noLocals d kept ResidentBigNumeric.integerSignFunction (by simp [intArithBigHelpers]) rfl hIS
  obtain ⟨caI, caF, caAt, caAd, caNI, caIn⟩ :=
    helperEntry_of_adapt d mCA sCA
      (by rw [exact_of_same_compareAt d.valid d.closed mCA sCA mML sML mMH sMH]; exact fun _ h => h)
  obtain ⟨cI, cF, cAt, cAd, cNI, cIn⟩ :=
    helperEntry_of_adapt d mCmp sCmp
      (by rw [exact_of_same_compare d.valid d.closed mCmp sCmp mMC sMC]; exact fun _ h => h)
  have hDecCore : IntDecisionCoreInstalled art.linked (translated art.linked rows) := {
    validateCommonIdx := acc.validateCommonIdx, validateCommonFn := acc.validateCommonFn,
    validateCommonAt := acc.validateCommonAt, validateCommonAdapted := acc.validateCommonAdapted,
    validateCommonNotImport := by rw [hImpNil]; rfl,
    validateCommonInstalled := by rw [hImpNil]; simpa using acc.validateCommonFound,
    naturalCountIdx := acc.naturalCountIdx, naturalCountFn := acc.naturalCountFn,
    naturalCountAt := acc.naturalCountAt, naturalCountAdapted := acc.naturalCountAdapted,
    naturalCountNotImport := by rw [hImpNil]; rfl,
    naturalCountInstalled := by rw [hImpNil]; simpa using acc.naturalCountFound,
    naturalLowIdx := acc.naturalLowIdx, naturalLowFn := acc.naturalLowFn,
    naturalLowAt := acc.naturalLowAt, naturalLowAdapted := acc.naturalLowAdapted,
    naturalLowNotImport := by rw [hImpNil]; rfl,
    naturalLowInstalled := by rw [hImpNil]; simpa using acc.naturalLowFound,
    naturalHighIdx := acc.naturalHighIdx, naturalHighFn := acc.naturalHighFn,
    naturalHighAt := acc.naturalHighAt, naturalHighAdapted := acc.naturalHighAdapted,
    naturalHighNotImport := by rw [hImpNil]; rfl,
    naturalHighInstalled := by rw [hImpNil]; simpa using acc.naturalHighFound,
    integerCountIdx := acc.integerCountIdx, integerCountFn := acc.integerCountFn,
    integerCountAt := acc.integerCountAt, integerCountAdapted := acc.integerCountAdapted,
    integerCountNotImport := by rw [hImpNil]; rfl,
    integerCountInstalled := by rw [hImpNil]; simpa using acc.integerCountFound,
    integerLowIdx := acc.integerLowIdx, integerLowFn := acc.integerLowFn,
    integerLowAt := acc.integerLowAt, integerLowAdapted := acc.integerLowAdapted,
    integerLowNotImport := by rw [hImpNil]; rfl,
    integerLowInstalled := by rw [hImpNil]; simpa using acc.integerLowFound,
    integerHighIdx := acc.integerHighIdx, integerHighFn := acc.integerHighFn,
    integerHighAt := acc.integerHighAt, integerHighAdapted := acc.integerHighAdapted,
    integerHighNotImport := by rw [hImpNil]; rfl,
    integerHighInstalled := by rw [hImpNil]; simpa using acc.integerHighFound,
    magnitudeCountIdx := acc.magnitudeCountIdx, magnitudeCountFn := acc.magnitudeCountFn,
    magnitudeCountAt := acc.magnitudeCountAt, magnitudeCountAdapted := acc.magnitudeCountAdapted,
    magnitudeCountNotImport := by rw [hImpNil]; rfl,
    magnitudeCountInstalled := by rw [hImpNil]; simpa using acc.magnitudeCountFound,
    magnitudeLowIdx := acc.magnitudeLowIdx, magnitudeLowFn := acc.magnitudeLowFn,
    magnitudeLowAt := acc.magnitudeLowAt, magnitudeLowAdapted := acc.magnitudeLowAdapted,
    magnitudeLowNotImport := by rw [hImpNil]; rfl,
    magnitudeLowInstalled := by rw [hImpNil]; simpa using acc.magnitudeLowFound,
    magnitudeHighIdx := acc.magnitudeHighIdx, magnitudeHighFn := acc.magnitudeHighFn,
    magnitudeHighAt := acc.magnitudeHighAt, magnitudeHighAdapted := acc.magnitudeHighAdapted,
    magnitudeHighNotImport := by rw [hImpNil]; rfl,
    magnitudeHighInstalled := by rw [hImpNil]; simpa using acc.magnitudeHighFound,
    compareAtIdx := caI, compareAtFn := caF, compareAtAt := caAt,
    compareAtAdapted := caAd, compareAtNotImport := caNI, compareAtInstalled := caIn,
    compareIdx := cI, compareFn := cF, compareAt := cAt,
    compareAdapted := cAd, compareNotImport := cNI, compareInstalled := cIn,
    integerSignIdx := isI, integerSignFn := isF, integerSignAt := isAt,
    integerSignAdapted := isAd, integerSignNotImport := isNI, integerSignInstalled := isIn,
    validateIntegerIdx := viI, validateIntegerFn := viF, validateIntegerAt := viAt,
    validateIntegerAdapted := viAd, validateIntegerNotImport := viNI, validateIntegerInstalled := viIn }
  obtain ⟨alI, alF, alAt, alAd, alIn⟩ := allocEntry_of_heapStart d frontier
  obtain ⟨oomI, oomAt⟩ := callIndex_of_mem_closed d hOom
  obtain ⟨oI, oF, oAt, oAd, _, oIn⟩ :=
    coreEntry_of_ret d kept ResidentNumeric.allocateOneLimbFunction (by simp [intArithNumericHelpers]) rfl hOne
  obtain ⟨miI, miF, miAt, miAd, _, miIn⟩ :=
    coreEntry_of_noLocals d kept ResidentNumeric.makeIntegerFunction (by simp [intArithNumericHelpers]) rfl hMI
  obtain ⟨isumI, isumF, isumAt, isumAd, _, isumIn⟩ :=
    coreEntry_of_ret d kept ResidentNumeric.integerSumFunction (by simp [intArithNumericHelpers]) rfl hISum
  obtain ⟨baI, baF, baAt, baAd, _, baIn⟩ :=
    coreEntry_of_ret d kept ResidentBigNumeric.allocateFunction (by simp [intArithBigHelpers]) rfl hBA
  obtain ⟨dlI, dlF, dlAt, dlAd, _, dlIn⟩ :=
    coreEntry_of_ret d kept ResidentBigNumeric.differenceLowFunction (by simp [intArithBigHelpers]) rfl hDL
  obtain ⟨dhI, dhF, dhAt, dhAd, _, dhIn⟩ :=
    coreEntry_of_ret d kept ResidentBigNumeric.differenceHighFunction (by simp [intArithBigHelpers]) rfl hDH
  obtain ⟨scI, scAct, scF, scAt, scSame, scAd, scIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.sumCarryFromFunction (by simp [intArithBigHelpers]) hSC
  obtain ⟨wsI, wsAct, wsF, wsAt, wsSame, wsAd, wsIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.writeSumFromFunction (by simp [intArithBigHelpers]) hWS
  obtain ⟨dsI, dsAct, dsF, dsAt, dsSame, dsAd, dsIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.differenceScanFromFunction (by simp [intArithBigHelpers]) hDS
  obtain ⟨wdI, wdAct, wdF, wdAt, wdSame, wdAd, wdIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.writeDifferenceFromFunction (by simp [intArithBigHelpers]) hWD
  obtain ⟨cbI, cbAct, cbF, cbAt, cbSame, cbAd, cbIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.integerCombineFunction hCB there
  rw [hImpNil] at oIn miIn isumIn baIn dlIn dhIn
  exact ⟨{
    closed := hImpNil, memory32 := hMem32, decCore := hDecCore,
    allocIdx := alI, allocFn := alF, allocAt := alAt, allocAdapted := alAd, allocFound := alIn,
    oomIdx := oomI, oomAt := oomAt,
    oneLimbIdx := oI, oneLimbFn := oF, oneLimbAt := oAt, oneLimbAdapted := oAd,
    oneLimbFound := by simpa using oIn,
    makeIntIdx := miI, makeIntFn := miF, makeIntAt := miAt, makeIntAdapted := miAd,
    makeIntFound := by simpa using miIn,
    intSumIdx := isumI, intSumFn := isumF, intSumAt := isumAt, intSumAdapted := isumAd,
    intSumFound := by simpa using isumIn,
    bigAllocIdx := baI, bigAllocFn := baF, bigAllocAt := baAt, bigAllocAdapted := baAd,
    bigAllocFound := by simpa using baIn,
    diffLowIdx := dlI, diffLowFn := dlF, diffLowAt := dlAt, diffLowAdapted := dlAd,
    diffLowFound := by simpa using dlIn,
    diffHighIdx := dhI, diffHighFn := dhF, diffHighAt := dhAt, diffHighAdapted := dhAd,
    diffHighFound := by simpa using dhIn,
    sumCarryIdx := scI, sumCarryActual := scAct, sumCarryFn := scF, sumCarryAt := scAt,
    sumCarrySame := scSame, sumCarryAdapted := scAd, sumCarryFound := scIn,
    writeSumIdx := wsI, writeSumActual := wsAct, writeSumFn := wsF, writeSumAt := wsAt,
    writeSumSame := wsSame, writeSumAdapted := wsAd, writeSumFound := wsIn,
    diffScanIdx := dsI, diffScanActual := dsAct, diffScanFn := dsF, diffScanAt := dsAt,
    diffScanSame := dsSame, diffScanAdapted := dsAd, diffScanFound := dsIn,
    writeDiffIdx := wdI, writeDiffActual := wdAct, writeDiffFn := wdF, writeDiffAt := wdAt,
    writeDiffSame := wdSame, writeDiffAdapted := wdAd, writeDiffFound := wdIn,
    combineIdx := cbI, combineActual := cbAct, combineFn := cbF, combineAt := cbAt,
    combineSame := cbSame, combineAdapted := cbAd, combineFound := cbIn }⟩

end TransitiveExtraction

/-! ## Section 4: Canonicality, live-block framing, standalone accessors, and flavor-general loops -/

section CanonicalAndFraming

/-- Transfer `IntegerValidatorAdmission` across any two memory states agreeing byte-for-byte
on `[w.value, w.value + hdr.allocationBytes.toNat)` with `t1.memory.size ≤ t2.memory.size`
and `t2.heapCursor = t1.heapCursor`. -/
theorem integerAdmission_of_bytes_eq {t1 t2 : MemoryState} {w : Word32} {i : Int} {hdr : Header}
    (hAdm : IntegerValidatorAdmission t1 w i hdr)
    (hSizeLe : t1.memory.size ≤ t2.memory.size)
    (hCursor : t2.heapCursor = t1.heapCursor)
    (hByteEq : ∀ x, w.value ≤ x → x < w.value + hdr.allocationBytes.toNat →
      t2.memory.readByte x = t1.memory.readByte x) :
    IntegerValidatorAdmission t2 w i hdr := by
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hPos := naturalLimbs_length_pos (integerMagnitude i)
  have hAllocEq := hAdm.allocationBytes
  have hHdrRead2 : t2.readLiveHeader w = .ok hdr :=
    readLiveHeader_of_bytes_eq hSizeLe hAdm.headerRead fun off hLo hHi =>
      hByteEq off hLo (by rw [hAllocEq, hB, hL]; omega)
  have hExact2 : Header.ExactWords t2.memory w hdr :=
    exactWords_of_bytes_eq hAdm.rawHeader fun off hLo hHi =>
      hByteEq off hLo (by rw [hAllocEq, hB, hL]; omega)
  have hLimb2 : ∀ offset limb, (naturalLimbs (integerMagnitude i))[offset]? = some limb →
      t2.memory.readUInt64 (w.value + headerBytes + naturalLimbBytes * offset) = .ok limb := by
    intro offset limb hAt
    have hOld := hAdm.limbAt offset limb hAt
    have hOffLt : offset < (naturalLimbs (integerMagnitude i)).length :=
      (List.getElem?_eq_some_iff.mp hAt).1
    have hRd32 : ∀ a, w.value ≤ a → a + 4 ≤ w.value + hdr.allocationBytes.toNat →
        t2.memory.readUInt32 a = t1.memory.readUInt32 a := fun a hLo hHi => by
      unfold LinearMemory.readUInt32
      rw [hByteEq a hLo (by omega), hByteEq (a + 1) (by omega) (by omega),
        hByteEq (a + 2) (by omega) (by omega), hByteEq (a + 3) (by omega) (by omega)]
    unfold LinearMemory.readUInt64 at hOld ⊢
    rw [hRd32 _ (by rw [hB, hL]; omega) (by rw [hB, hL] at hAllocEq ⊢; omega),
        hRd32 _ (by rw [hB, hL]; omega) (by rw [hB, hL] at hAllocEq ⊢; omega)]
    exact hOld
  exact {
    headerRead := hHdrRead2, rawHeader := hExact2, addressBase := hAdm.addressBase,
    headerKind := hAdm.headerKind, marker := hAdm.marker, limbCount := hAdm.limbCount,
    sign := hAdm.sign, reserved3 := hAdm.reserved3, allocationBytes := hAdm.allocationBytes,
    limbAt := hLimb2, heapBacked := hAdm.heapBacked, ownership := hAdm.ownership,
    extent := by rw [hCursor]; exact hAdm.extent }

/-- Transfer `NaturalValidatorAdmission` across byte agreement. -/
theorem naturalAdmission_of_bytes_eq {t1 t2 : MemoryState} {w : Word32} {n : Nat} {hdr : Header}
    (hAdm : NaturalValidatorAdmission t1 w n hdr)
    (hSizeLe : t1.memory.size ≤ t2.memory.size)
    (hCursor : t2.heapCursor = t1.heapCursor)
    (hByteEq : ∀ x, w.value ≤ x → x < w.value + hdr.allocationBytes.toNat →
      t2.memory.readByte x = t1.memory.readByte x) :
    NaturalValidatorAdmission t2 w n hdr := by
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hPos := naturalLimbs_length_pos n
  have hAllocEq := hAdm.allocationBytes
  have hHdrRead2 : t2.readLiveHeader w = .ok hdr :=
    readLiveHeader_of_bytes_eq hSizeLe hAdm.headerRead fun off hLo hHi =>
      hByteEq off hLo (by rw [hAllocEq, hB, hL]; omega)
  have hExact2 : Header.ExactWords t2.memory w hdr :=
    exactWords_of_bytes_eq hAdm.rawHeader fun off hLo hHi =>
      hByteEq off hLo (by rw [hAllocEq, hB, hL]; omega)
  have hLimb2 : ∀ offset limb, (naturalLimbs n)[offset]? = some limb →
      t2.memory.readUInt64 (w.value + headerBytes + naturalLimbBytes * offset) = .ok limb := by
    intro offset limb hAt
    have hOld := hAdm.limbAt offset limb hAt
    have hOffLt : offset < (naturalLimbs n).length := (List.getElem?_eq_some_iff.mp hAt).1
    have hRd32 : ∀ a, w.value ≤ a → a + 4 ≤ w.value + hdr.allocationBytes.toNat →
        t2.memory.readUInt32 a = t1.memory.readUInt32 a := fun a hLo hHi => by
      unfold LinearMemory.readUInt32
      rw [hByteEq a hLo (by omega), hByteEq (a + 1) (by omega) (by omega),
        hByteEq (a + 2) (by omega) (by omega), hByteEq (a + 3) (by omega) (by omega)]
    unfold LinearMemory.readUInt64 at hOld ⊢
    rw [hRd32 _ (by rw [hB, hL]; omega) (by rw [hB, hL] at hAllocEq ⊢; omega),
        hRd32 _ (by rw [hB, hL]; omega) (by rw [hB, hL] at hAllocEq ⊢; omega)]
    exact hOld
  exact {
    headerRead := hHdrRead2, rawHeader := hExact2, addressBase := hAdm.addressBase,
    headerKind := hAdm.headerKind, marker := hAdm.marker, limbCount := hAdm.limbCount,
    reserved2 := hAdm.reserved2, reserved3 := hAdm.reserved3,
    allocationBytes := hAdm.allocationBytes, limbAt := hLimb2, heapBacked := hAdm.heapBacked,
    ownership := hAdm.ownership, extent := by rw [hCursor]; exact hAdm.extent }

/-- A live integer operand `w` in the logical heap `s`: either a tagged immediate small `Int`
or a live heap-backed `Integer` block strictly below `s.heapCursor` and disjoint from every
released block in `s.released`. -/
def LiveIntBlock (s : MemoryState) (w : Word32) (i : Int) : Prop :=
  (WordSize.bits32.isSmallInt i = true ∧
    w = Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)) ∨
  (heapBase ≤ w.value ∧
   w.value + headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude i)).length ≤ s.heapCursor ∧
   ∀ r ∈ s.released,
     w.value + headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude i)).length ≤ r.address.value ∨
     r.address.value + r.bytes ≤ w.value)

theorem decodeSmallIntPayload_small (n : Nat) (h : n ≤ maxImmediatePayload) :
    WordSize.bits32.isSmallInt (WordSize.bits32.decodeSmallIntPayload n) = true ∧
    WordSize.bits32.encodeSmallIntPayload (WordSize.bits32.decodeSmallIntPayload n) = n := by
  have hLe : n < 2 ^ 31 := by unfold maxImmediatePayload at h; omega
  unfold WordSize.decodeSmallIntPayload
  by_cases hLo : n < 2 ^ 30
  · simp only [hLo, ↓reduceIte, Int.ofNat_eq_natCast]
    have hSmall : WordSize.bits32.isSmallInt (n : Int) = true :=
      (isSmallInt_iff (n : Int)).mpr (by omega)
    refine ⟨hSmall, ?_⟩
    unfold WordSize.encodeSmallIntPayload
    have hMod : ((n : Int) % (2 ^ 31 : Int)) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hMod]; rfl
  · simp only [hLo, ↓reduceIte, Int.ofNat_eq_natCast]
    have hSmall : WordSize.bits32.isSmallInt ((n : Int) - (2 ^ 31 : Int)) = true :=
      (isSmallInt_iff _).mpr (by omega)
    refine ⟨hSmall, ?_⟩
    unfold WordSize.encodeSmallIntPayload
    have hMod : (((n : Int) - (2 ^ 31 : Int)) % (2 ^ 31 : Int)) = (n : Int) := by
      have : ((n : Int) - (2 ^ 31 : Int)) = (n : Int) + (-1) * (2 ^ 31 : Int) := by ring
      rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hMod]; rfl

/-- Derive `IntWordRel`, `LiveIntBlock`, and the automatic limb-count safety bound
`≤ 536870780` directly from `MemRel true` + `Mirrors` + `ResidentMemoryRel` via
`integer_admission` (ZERO extra premises!). -/
theorem liveIntBlock_of_specValueRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {start : Nat} {w : Word32} {v : Spec.Value .bits32}
    {i : Int} {mem : Wasm.Mem}
    (view : Mirrors start s t) (hBaseStart : heapBase ≤ start)
    (hMemRel : ResidentMemoryRel t mem)
    (rel : MemRel true tables h s am)
    (hVal : SpecValueRel am (.word32 w) v)
    (hLive : LiveValue h v)
    (hDec : (∃ n hb, v = .object (.tagged n hb) ∧ i = WordSize.bits32.decodeSmallIntPayload n) ∨
      (∃ l c, v = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .integer i)) :
    IntWordRel t (UInt32.ofNat w.value) i ∧
    LiveIntBlock s w i ∧
    (naturalLimbs (integerMagnitude i)).length ≤ 536870780 := by
  rcases hDec with ⟨n, hb, rfl, rfl⟩ | ⟨l, c, rfl, hAt, hInt⟩
  · cases hVal with
    | tagged _ hFits =>
      obtain ⟨hSmall, hEnc⟩ := decodeSmallIntPayload_small n hFits
      have hW : Word32.encodeImmediate n hFits =
          Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload
            (WordSize.bits32.decodeSmallIntPayload n)) (smallInt_bound _) := by
        cases hEq : Word32.encodeImmediate n hFits
        cases hEq2 : Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload
          (WordSize.bits32.decodeSmallIntPayload n)) (smallInt_bound _)
        simp only [Word32.encodeImmediate, Word32.mk.injEq] at hEq hEq2
        simp [← hEq, ← hEq2, hEnc]
      have hLen1 : (naturalLimbs (integerMagnitude (WordSize.bits32.decodeSmallIntPayload n))).length = 1 := by
        rw [immediate_int_limbs _ hSmall]; rfl
      refine ⟨?_, .inl ⟨hSmall, hW⟩, by omega⟩
      rw [hW]; exact .immediate _ hSmall
  · cases hVal with
    | heap _ _ hMap _ =>
      have hAlive : c.live = true := by
        obtain ⟨c', hAt', hL'⟩ := hLive l rfl
        cases hAt.symm.trans hAt'; exact hL'
      obtain ⟨hdr, hRead, hWords, hKind, hMark, hCnt, hSign, hRes3, hAlloc, hLimbs, hBig, hOwn, hExt⟩ :=
        integer_admission rel.heap rel.2 hAt hAlive hMap hInt
      have hBaseW : heapBase ≤ w.value := Nat.le_trans hBaseStart (view.above hRead)
      have hAdmS : IntegerValidatorAdmission s w i hdr :=
        ⟨hRead, hWords, hBaseW, hKind, hMark, hCnt, hSign, hRes3, hAlloc, hLimbs, hBig, hOwn, hExt⟩
      have hAdmT : IntegerValidatorAdmission t w i hdr :=
        integerAdmission_of_bytes_eq hAdmS view.size view.cursor fun x hLo hHi => by
          have hOwnX := view.own rel.2.blocks hAt hAlive hMap hRead hLo hHi
          have hLtS : x < s.memory.size := by
            have := (MemoryState.PrefixExtension.readLiveHeader_facts s w hdr hRead).2.2.2.2.2
            omega
          exact readByte_of_get (view.bytes x hOwnX hLtS) hLtS
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      have hCntSafe : (naturalLimbs (integerMagnitude i)).length ≤ 536870780 := by
        have hSizeLe : t.memory.size ≤ 4294967296 := hMemRel.size_le
        have hCurLe : s.heapCursor ≤ t.memory.size := by
          rw [← view.cursor]; exact view.frontier.cursorInBounds
        have hHb : heapBase = 1024 := rfl
        rw [hB, hL] at hAlloc
        omega
      refine ⟨.heap w i hdr hAdmT, .inr ⟨hBaseW, by rw [hB, hL] at hAlloc ⊢; omega, ?_⟩, hCntSafe⟩
      intro r hr
      have hAp := rel.2.blocks.live r hr l c w hdr hAt hAlive hMap hRead
      unfold Apart at hAp; dsimp only at hAp
      rw [hB, hL] at hAlloc ⊢
      rcases hAp with h1 | h2
      · exact .inr h1
      · exact .inl (by omega)

/-- Derive `NatWordRel`, `LiveNaturalBlock`, and `≤ 536870780` directly from `MemRel true` + `Mirrors`
+ `ResidentMemoryRel` via `natural_admission` (ZERO extra premises!). -/
theorem liveNatBlock_of_specValueRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {start : Nat} {w : Word32} {v : Spec.Value .bits32}
    {n : Nat} {mem : Wasm.Mem}
    (view : Mirrors start s t) (hBaseStart : heapBase ≤ start)
    (hMemRel : ResidentMemoryRel t mem)
    (rel : MemRel true tables h s am)
    (hVal : SpecValueRel am (.word32 w) v)
    (hLive : LiveValue h v)
    (hDec : (∃ hb, v = .object (.tagged n hb)) ∨
      (∃ l c, v = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .natural n)) :
    NatWordRel t (UInt32.ofNat w.value) n ∧
    LiveNaturalBlock s w n ∧
    (naturalLimbs n).length ≤ 536870780 := by
  rcases hDec with ⟨hb, rfl⟩ | ⟨l, c, rfl, hAt, hNat⟩
  · cases hVal with
    | tagged _ hFits =>
      have hLen1 : (naturalLimbs n).length = 1 := by rw [immediate_nat_limbs n hFits]; rfl
      exact ⟨.immediate n hFits, .inl ⟨hFits, rfl⟩, by omega⟩
  · cases hVal with
    | heap _ _ hMap _ =>
      have hAlive : c.live = true := by
        obtain ⟨c', hAt', hL'⟩ := hLive l rfl
        cases hAt.symm.trans hAt'; exact hL'
      obtain ⟨hdr, hRead, _⟩ := rel.heap.at_live hAt hAlive hMap
      have hBaseW : heapBase ≤ w.value := Nat.le_trans hBaseStart (view.above hRead)
      obtain ⟨hdr', hAdmS⟩ := natural_admission rel.heap rel.2 hAt hAlive hMap hNat hBaseW
      have hAdmT : NaturalValidatorAdmission t w n hdr' :=
        naturalAdmission_of_bytes_eq hAdmS view.size view.cursor fun x hLo hHi => by
          have hOwnX := view.own rel.2.blocks hAt hAlive hMap hAdmS.headerRead hLo hHi
          have hLtS : x < s.memory.size := by
            have := (MemoryState.PrefixExtension.readLiveHeader_facts s w hdr' hAdmS.headerRead).2.2.2.2.2
            omega
          exact readByte_of_get (view.bytes x hOwnX hLtS) hLtS
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      have hAllocEq := hAdmS.allocationBytes
      have hCntSafe : (naturalLimbs n).length ≤ 536870780 := by
        have hSizeLe : t.memory.size ≤ 4294967296 := hMemRel.size_le
        have hCurLe : s.heapCursor ≤ t.memory.size := by
          rw [← view.cursor]; exact view.frontier.cursorInBounds
        have hExt := hAdmS.extent
        have hHb : heapBase = 1024 := rfl
        rw [hB, hL] at hAllocEq
        omega
      refine ⟨.heap w n hdr' hAdmT, .inr ⟨hBaseW, by rw [hB, hL] at hAllocEq ⊢; have := hAdmS.extent; omega, ?_⟩, hCntSafe⟩
      intro r hr
      have hAp := rel.2.blocks.live r hr l c w hdr' hAt hAlive hMap hAdmS.headerRead
      unfold Apart at hAp; dsimp only at hAp
      rw [hB, hL] at hAllocEq ⊢
      rcases hAp with h1 | h2
      · exact .inr h1
      · exact .inl (by omega)

/-- Frame `IntWordRel` across memory updates outside `[w.value, w.value + 32 + 8 * limbs.length)`. -/
theorem intWordRel_mem_frame {t : MemoryState} {mem1 mem2 : Wasm.Mem} {w : Word32} {i : Int}
    (hRel1 : ResidentMemoryRel t mem1)
    (hRep : IntWordRel t (UInt32.ofNat w.value) i)
    (hPages : mem1.pages ≤ mem2.pages)
    (hCap2 : mem2.pages * wasmPageBytes ≤ UInt32.size)
    (hSame : ∀ x, w.value ≤ x →
      x < w.value + headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude i)).length →
      mem2.bytes x = mem1.bytes x) :
    ResidentMemoryRel (memStateView mem2 t.heapCursor t.released) mem2 ∧
    IntWordRel (memStateView mem2 t.heapCursor t.released) (UInt32.ofNat w.value) i := by
  refine ⟨memStateView_rel mem2 t.heapCursor t.released hCap2, ?_⟩
  generalize hW : UInt32.ofNat w.value = wu at hRep ⊢
  cases hRep with
  | immediate i hSmall => exact .immediate i hSmall
  | heap addr i hdr hAdm =>
    have hEqW : addr.value = w.value := by
      have h1 := congrArg UInt32.toNat hW
      rw [UInt32.toNat_ofNat_of_lt' w.isLt, UInt32.toNat_ofNat_of_lt' addr.isLt] at h1
      exact h1.symm
    set t2 := memStateView mem2 t.heapCursor t.released
    have hSizeLe : t.memory.size ≤ t2.memory.size := by
      simp only [t2, memStateView, Array.size_ofFn]
      rw [hRel1.size_eq]; exact Nat.mul_le_mul_right _ hPages
    have hAdm2 : IntegerValidatorAdmission t2 addr i hdr :=
      integerAdmission_of_bytes_eq hAdm hSizeLe rfl fun x hLo hHi => by
        have hLt1 : x < t.memory.size := by
          have := (MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr hAdm.headerRead).2.2.2.2.2
          have := hAdm.extent
          omega
        have hLt2 : x < t2.memory.size := Nat.lt_of_lt_of_le hLt1 hSizeLe
        simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLt1, Array.getElem?_eq_getElem hLt2]
        have hB2 : t2.memory[x] = mem2.bytes x := by simp [t2, memStateView]
        have hAllocEq := hAdm.allocationBytes
        rw [hB2, hSame x (by omega) (by rw [← hEqW]; omega), hRel1.byte_eq x hLt1]
    exact .heap addr i hdr hAdm2

/-- Any live `IntWordRel` satisfying `LiveIntBlock` is preserved across allocation + writes
confined to the freshly allocated block `[addr.value, addr.value + bytes)`. -/
theorem liveIntBlock_frame_after_alloc {s t : MemoryState} {b b1 cur : Wasm.Store Unit}
    {w addr : Word32} {i : Int} {bytes : Nat}
    (hRelB : ResidentMemoryRel t b.mem)
    (hRep : IntWordRel t (UInt32.ofNat w.value) i)
    (hLive : LiveIntBlock s w i)
    (hPages1 : b.mem.pages ≤ b1.mem.pages)
    (hPagesCur : b1.mem.pages ≤ cur.mem.pages)
    (hCapCur : cur.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hLiveUnch : ∀ y, heapBase ≤ y → y < s.heapCursor →
      (∀ r ∈ s.released, y < r.address.value ∨ r.address.value + r.bytes ≤ y) →
      b1.mem.bytes y = b.mem.bytes y)
    (hAddrLoc : s.heapCursor ≤ addr.value ∨
      ∃ r ∈ s.released, r.address.value = addr.value ∧ r.bytes = bytes)
    (hCurOut : ∀ z, z < addr.value ∨ addr.value + bytes ≤ z → cur.mem.bytes z = b1.mem.bytes z) :
    ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
    IntWordRel (memStateView cur.mem t.heapCursor t.released) (UInt32.ofNat w.value) i := by
  rcases hLive with ⟨hSmall, rfl⟩ | ⟨hBaseW, hEndW, hDisjRel⟩
  · exact ⟨memStateView_rel cur.mem t.heapCursor t.released hCapCur, .immediate i hSmall⟩
  · refine intWordRel_mem_frame hRelB hRep (Nat.le_trans hPages1 hPagesCur) hCapCur ?_
    intro y hLo hHi
    have hNotInAlloc : y < addr.value ∨ addr.value + bytes ≤ y := by
      rcases hAddrLoc with hBump | ⟨r, hr, hEqA, hEqB⟩
      · exact .inl (by omega)
      · rcases hDisjRel r hr with h1 | h2
        · exact .inl (by omega)
        · exact .inr (by omega)
    rw [hCurOut y hNotInAlloc]
    exact hLiveUnch y (by omega) (by omega) (fun r hr => by
      rcases hDisjRel r hr with h1 | h2
      · exact .inl (by omega)
      · exact .inr (by omega))

/-- Frame `NatWordRel` across memory updates outside `[w.value, w.value + 32 + 8 * limbs.length)`. -/
theorem natWordRel_mem_frame {t : MemoryState} {mem1 mem2 : Wasm.Mem} {w : Word32} {n : Nat}
    (hRel1 : ResidentMemoryRel t mem1)
    (hRep : NatWordRel t (UInt32.ofNat w.value) n)
    (hPages : mem1.pages ≤ mem2.pages)
    (hCap2 : mem2.pages * wasmPageBytes ≤ UInt32.size)
    (hSame : ∀ x, w.value ≤ x →
      x < w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length →
      mem2.bytes x = mem1.bytes x) :
    ResidentMemoryRel (memStateView mem2 t.heapCursor t.released) mem2 ∧
    NatWordRel (memStateView mem2 t.heapCursor t.released) (UInt32.ofNat w.value) n := by
  refine ⟨memStateView_rel mem2 t.heapCursor t.released hCap2, ?_⟩
  generalize hW : UInt32.ofNat w.value = wu at hRep ⊢
  cases hRep with
  | immediate n hFits => exact .immediate n hFits
  | heap addr n hdr hAdm =>
    have hEqW : addr.value = w.value := by
      have h1 := congrArg UInt32.toNat hW
      rw [UInt32.toNat_ofNat_of_lt' w.isLt, UInt32.toNat_ofNat_of_lt' addr.isLt] at h1
      exact h1.symm
    set t2 := memStateView mem2 t.heapCursor t.released
    have hSizeLe : t.memory.size ≤ t2.memory.size := by
      simp only [t2, memStateView, Array.size_ofFn]
      rw [hRel1.size_eq]; exact Nat.mul_le_mul_right _ hPages
    have hAdm2 : NaturalValidatorAdmission t2 addr n hdr :=
      naturalAdmission_of_bytes_eq hAdm hSizeLe rfl fun x hLo hHi => by
        have hLt1 : x < t.memory.size := by
          have := (MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr hAdm.headerRead).2.2.2.2.2
          have := hAdm.extent
          omega
        have hLt2 : x < t2.memory.size := Nat.lt_of_lt_of_le hLt1 hSizeLe
        simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLt1, Array.getElem?_eq_getElem hLt2]
        have hB2 : t2.memory[x] = mem2.bytes x := by simp [t2, memStateView]
        have hAllocEq := hAdm.allocationBytes
        rw [hB2, hSame x (by omega) (by rw [← hEqW]; omega), hRel1.byte_eq x hLt1]
    exact .heap addr n hdr hAdm2

/-- Any live `NatWordRel` satisfying `LiveNaturalBlock` is preserved across allocation + writes
confined to `[addr.value, addr.value + bytes)`. -/
theorem liveNatWordRel_frame_after_alloc {s t : MemoryState} {b b1 cur : Wasm.Store Unit}
    {w addr : Word32} {n bytes : Nat}
    (hRelB : ResidentMemoryRel t b.mem)
    (hRep : NatWordRel t (UInt32.ofNat w.value) n)
    (hLive : LiveNaturalBlock s w n)
    (hPages1 : b.mem.pages ≤ b1.mem.pages)
    (hPagesCur : b1.mem.pages ≤ cur.mem.pages)
    (hCapCur : cur.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hLiveUnch : ∀ y, heapBase ≤ y → y < s.heapCursor →
      (∀ r ∈ s.released, y < r.address.value ∨ r.address.value + r.bytes ≤ y) →
      b1.mem.bytes y = b.mem.bytes y)
    (hAddrLoc : s.heapCursor ≤ addr.value ∨
      ∃ r ∈ s.released, r.address.value = addr.value ∧ r.bytes = bytes)
    (hCurOut : ∀ z, z < addr.value ∨ addr.value + bytes ≤ z → cur.mem.bytes z = b1.mem.bytes z) :
    ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
    NatWordRel (memStateView cur.mem t.heapCursor t.released) (UInt32.ofNat w.value) n := by
  rcases hLive with ⟨hFits, rfl⟩ | ⟨hBaseW, hEndW, hDisjRel⟩
  · exact ⟨memStateView_rel cur.mem t.heapCursor t.released hCapCur, .immediate n hFits⟩
  · refine natWordRel_mem_frame hRelB hRep (Nat.le_trans hPages1 hPagesCur) hCapCur ?_
    intro y hLo hHi
    have hNotInAlloc : y < addr.value ∨ addr.value + bytes ≤ y := by
      rcases hAddrLoc with hBump | ⟨r, hr, hEqA, hEqB⟩
      · exact .inl (by omega)
      · rcases hDisjRel r hr with h1 | h2
        · exact .inl (by omega)
        · exact .inr (by omega)
    rw [hCurOut y hNotInAlloc]
    exact hLiveUnch y (by omega) (by omega) (fun r hr => by
      rcases hDisjRel r hr with h1 | h2
      · exact .inl (by omega)
      · exact .inr (by omega))

end CanonicalAndFraming

section AccessorsAndLoops

/-- Project `AccessCoreInstalled` out of `IntCombineAllInstalled`. -/
def IntCombineAllInstalled.access {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntCombineAllInstalled sm n g) : AccessCoreInstalled sm n where
  validateCommonIdx := inst.decCore.validateCommonIdx
  validateCommonFn := inst.decCore.validateCommonFn
  validateCommonAt := inst.decCore.validateCommonAt
  validateCommonAdapted := inst.decCore.validateCommonAdapted
  validateCommonFound := by simpa [inst.closed] using inst.decCore.validateCommonInstalled
  naturalCountIdx := inst.decCore.naturalCountIdx
  naturalCountFn := inst.decCore.naturalCountFn
  naturalCountAt := inst.decCore.naturalCountAt
  naturalCountAdapted := inst.decCore.naturalCountAdapted
  naturalCountFound := by simpa [inst.closed] using inst.decCore.naturalCountInstalled
  naturalLowIdx := inst.decCore.naturalLowIdx
  naturalLowFn := inst.decCore.naturalLowFn
  naturalLowAt := inst.decCore.naturalLowAt
  naturalLowAdapted := inst.decCore.naturalLowAdapted
  naturalLowFound := by simpa [inst.closed] using inst.decCore.naturalLowInstalled
  naturalHighIdx := inst.decCore.naturalHighIdx
  naturalHighFn := inst.decCore.naturalHighFn
  naturalHighAt := inst.decCore.naturalHighAt
  naturalHighAdapted := inst.decCore.naturalHighAdapted
  naturalHighFound := by simpa [inst.closed] using inst.decCore.naturalHighInstalled
  integerCountIdx := inst.decCore.integerCountIdx
  integerCountFn := inst.decCore.integerCountFn
  integerCountAt := inst.decCore.integerCountAt
  integerCountAdapted := inst.decCore.integerCountAdapted
  integerCountFound := by simpa [inst.closed] using inst.decCore.integerCountInstalled
  integerLowIdx := inst.decCore.integerLowIdx
  integerLowFn := inst.decCore.integerLowFn
  integerLowAt := inst.decCore.integerLowAt
  integerLowAdapted := inst.decCore.integerLowAdapted
  integerLowFound := by simpa [inst.closed] using inst.decCore.integerLowInstalled
  integerHighIdx := inst.decCore.integerHighIdx
  integerHighFn := inst.decCore.integerHighFn
  integerHighAt := inst.decCore.integerHighAt
  integerHighAdapted := inst.decCore.integerHighAdapted
  integerHighFound := by simpa [inst.closed] using inst.decCore.integerHighInstalled
  magnitudeCountIdx := inst.decCore.magnitudeCountIdx
  magnitudeCountFn := inst.decCore.magnitudeCountFn
  magnitudeCountAt := inst.decCore.magnitudeCountAt
  magnitudeCountAdapted := inst.decCore.magnitudeCountAdapted
  magnitudeCountFound := by simpa [inst.closed] using inst.decCore.magnitudeCountInstalled
  magnitudeLowIdx := inst.decCore.magnitudeLowIdx
  magnitudeLowFn := inst.decCore.magnitudeLowFn
  magnitudeLowAt := inst.decCore.magnitudeLowAt
  magnitudeLowAdapted := inst.decCore.magnitudeLowAdapted
  magnitudeLowFound := by simpa [inst.closed] using inst.decCore.magnitudeLowInstalled
  magnitudeHighIdx := inst.decCore.magnitudeHighIdx
  magnitudeHighFn := inst.decCore.magnitudeHighFn
  magnitudeHighAt := inst.decCore.magnitudeHighAt
  magnitudeHighAdapted := inst.decCore.magnitudeHighAdapted
  magnitudeHighFound := by simpa [inst.closed] using inst.decCore.magnitudeHighInstalled

private theorem notImport_of_closed {n : Wasm.Module} (hClosed : n.imports = []) (i : Nat) :
    n.imports[i]? = none := by rw [hClosed]; rfl

private theorem found_of_closed {n : Wasm.Module} {i : Nat} {f : Wasm.Function}
    (hClosed : n.imports = []) (h : n.funcs[i]? = some f) :
    n.funcs[i - n.imports.length]? = some f := by simpa [hClosed] using h

theorem AccessCoreInstalled.naturalCount_runs {sm : FwModule} {n : Wasm.Module}
    (acc : AccessCoreInstalled sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {word : UInt32} {v : Nat} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : NatWordRel t word v) :
    Wasm.TerminatesWith {} n acc.naturalCountIdx b (.i32 word :: tail)
      (fun final values =>
        final = b ∧ values = .i32 (UInt32.ofNat (naturalLimbs v).length) :: tail) := by
  cases rel with
  | immediate v h =>
    have hLen : (naturalLimbs v).length = 1 := by rw [immediate_nat_limbs v h]; rfl
    rw [hLen]
    simpa using ResidentBigNumeric.terminatesWith_naturalCountImmediate_of_adapted
      (env := {}) (tail := tail) acc.naturalCountAdapted (notImport_of_closed hClosed _)
      (found_of_closed hClosed acc.naturalCountFound) (immediate_word_odd v h)
  | heap addr v hdr adm =>
    have hRun := ResidentBigNumeric.terminatesWith_naturalCount_of_liveHeader
      (env := {}) (tail := tail) acc.naturalCountAdapted (notImport_of_closed hClosed _)
      (found_of_closed hClosed acc.naturalCountFound) memRel adm.headerRead
    have hAux : hdr.aux1 = UInt32.ofNat (naturalLimbs v).length := by
      apply UInt32.toNat_inj.mp
      rw [adm.limbCount]
      exact (UInt32.toNat_ofNat_of_lt' (by rw [← adm.limbCount]; exact hdr.aux1.toBitVec.isLt)).symm
    simpa [hAux] using hRun

theorem AccessCoreInstalled.integerCount_runs {sm : FwModule} {n : Wasm.Module}
    (acc : AccessCoreInstalled sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {word : UInt32} {i : Int} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : IntWordRel t word i) :
    Wasm.TerminatesWith {} n acc.integerCountIdx b (.i32 word :: tail)
      (fun final values =>
        final = b ∧ values = .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude i)).length) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature acc.integerCountAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact
    acc.integerCountAdapted instructions_integerCount
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    (notImport_of_closed hClosed _) (found_of_closed hClosed acc.integerCountFound)
  rw [hBody]
  have hP : acc.integerCountFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : acc.integerCountFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : acc.integerCountFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [integerCountProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases rel with
  | immediate i small =>
    have hLen : (naturalLimbs (integerMagnitude i)).length = 1 := by
      rw [immediate_int_limbs i small]; rfl
    apply Wasm.wp_iff_cons rfl
    rw [immediate_word_odd _ (smallInt_bound i), ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, hLen]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr i hdr adm =>
    obtain ⟨hHeap, _, _, hMin, _, hExt⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead
    have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
      ResidentBigNumeric.heapWord_selected addr hHeap
    obtain ⟨hBnd, hRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel
      (by omega) (by decide) adm.rawHeader.readAux1
    have hAux : hdr.aux1 = UInt32.ofNat (naturalLimbs (integerMagnitude i)).length := by
      apply UInt32.toNat_inj.mp
      rw [adm.limbCount]
      exact (UInt32.toNat_ofNat_of_lt' (by rw [← adm.limbCount]; exact hdr.aux1.toBitVec.isLt)).symm
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hBnd), hRd, hAux]
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

theorem AccessCoreInstalled.naturalLimb_runs {sm : FwModule} {n : Wasm.Module}
    (acc : AccessCoreInstalled sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {word idx : UInt32} {v : Nat} {limb : UInt64}
    {part : ResidentBigNumeric.NaturalLimbPart} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : NatWordRel t word v)
    (hAt : (naturalLimbs v)[idx.toNat]? = some limb) :
    Wasm.TerminatesWith {} n
      (match part with | .low => acc.naturalLowIdx | .high => acc.naturalHighIdx) b
      (.i32 idx :: .i32 word :: tail)
      (fun final values =>
        final = b ∧ values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
  cases rel with
  | immediate v hv =>
    rw [immediate_nat_limbs v hv] at hAt
    cases hIdxN : idx.toNat with
    | succ k => simp [hIdxN] at hAt
    | zero =>
      simp only [hIdxN, List.getElem?_cons_zero, Option.some.injEq] at hAt
      subst limb
      have hIdx0 : idx = 0 := UInt32.toNat_inj.mp hIdxN
      subst hIdx0
      have hVlt32 : v < UInt32.size := by
        unfold Fir.LeanIR.Impure.maxTaggedPayload at hv; simp [UInt32.size]; omega
      have hVlt64 : v < UInt64.size := by
        unfold Fir.LeanIR.Impure.maxTaggedPayload at hv; simp [UInt64.size]; omega
      have hOdd : 1 &&& UInt32.ofNat (Word32.encodeImmediate v hv).value = 1 := immediate_word_odd v hv
      have hShr : UInt32.ofNat (Word32.encodeImmediate v hv).value >>> 1 = UInt32.ofNat v :=
        immediate_word_shr1 v hv
      cases part with
      | low =>
        have hLowEq : limbLow (UInt64.ofNat v) = UInt32.ofNat v := by
          unfold limbLow; apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hVlt64,
            UInt32.toNat_ofNat_of_lt' hVlt32, Nat.mod_eq_of_lt hVlt32]
        obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
          FirTalos.Correctness.function_preserves_signature acc.naturalLowAdapted
        have hBody := ResidentBigNumeric.adaptedSourceFunction_body (part := .low) acc.naturalLowAdapted
        apply FirTalos.Correctness.terminatesWith_of_wp_body_at
          (notImport_of_closed hClosed _) (found_of_closed hClosed acc.naturalLowFound)
        rw [hBody]
        have hP : acc.naturalLowFn.params.length = 2 := by rw [paramsEq]; rfl
        have hL : acc.naturalLowFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
        have hR : acc.naturalLowFn.results.length = 1 := by rw [resultsEq]; rfl
        simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
          List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, ResidentBigNumeric.naturalLimbProgram,
          ResidentBigNumeric.immediateLimbProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_and_cons]
        apply Wasm.wp_iff_cons rfl
        rw [hOdd, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left rfl, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
          Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
          Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
        rw [show (1 % 32 : UInt32) = 1 from rfl, hShr, hLowEq]
        simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
      | high =>
        have hHighEq : limbHigh (UInt64.ofNat v) = 0 := by
          unfold limbHigh; apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hVlt64]
          change ((v >>> (32 % 64)) % 2 ^ 32) = 0
          rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show v < 2 ^ 32 from hVlt32)]
        obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
          FirTalos.Correctness.function_preserves_signature acc.naturalHighAdapted
        have hBody := ResidentBigNumeric.adaptedSourceFunction_body (part := .high) acc.naturalHighAdapted
        apply FirTalos.Correctness.terminatesWith_of_wp_body_at
          (notImport_of_closed hClosed _) (found_of_closed hClosed acc.naturalHighFound)
        rw [hBody]
        have hP : acc.naturalHighFn.params.length = 2 := by rw [paramsEq]; rfl
        have hL : acc.naturalHighFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
        have hR : acc.naturalHighFn.results.length = 1 := by rw [resultsEq]; rfl
        simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
          List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, ResidentBigNumeric.naturalLimbProgram,
          ResidentBigNumeric.immediateLimbProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_and_cons]
        apply Wasm.wp_iff_cons rfl
        rw [hOdd, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left rfl, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, hHighEq]
        simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr v hdr adm =>
    have hRd64 := adm.limbAt idx.toNat limb hAt
    have ⟨hRdLo, hRdHi, hBnd⟩ := readUInt64_to_parts hRd64
    have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead).1
    have hLimbB : naturalLimbBytes = 8 := rfl
    rw [hLimbB] at hBnd
    cases part with
    | low =>
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .low) acc.naturalLowAdapted (notImport_of_closed hClosed _)
        (found_of_closed hClosed acc.naturalLowFound) memRel hHeap
        (by change addr.value + headerBytes + 8 * idx.toNat + 0 + 4 ≤ t.memory.size; omega)
        (by simpa [ResidentBigNumeric.byteOffset, hLimbB] using hRdLo)
    | high =>
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .high) acc.naturalHighAdapted (notImport_of_closed hClosed _)
        (found_of_closed hClosed acc.naturalHighFound) memRel hHeap
        (by change addr.value + headerBytes + 8 * idx.toNat + 4 + 4 ≤ t.memory.size; omega)
        (by simpa [ResidentBigNumeric.byteOffset, hLimbB] using hRdHi)

theorem AccessCoreInstalled.integerLimb_runs {sm : FwModule} {n : Wasm.Module}
    (acc : AccessCoreInstalled sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {word idx : UInt32} {i : Int} {limb : UInt64}
    {part : ResidentBigNumeric.NaturalLimbPart} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : IntWordRel t word i)
    (hAt : (naturalLimbs (integerMagnitude i))[idx.toNat]? = some limb) :
    Wasm.TerminatesWith {} n
      (match part with | .low => acc.integerLowIdx | .high => acc.integerHighIdx) b
      (.i32 idx :: .i32 word :: tail)
      (fun final values =>
        final = b ∧ values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
  have hCommon : ∀ (fnIdx : Nat) (fn : Wasm.Function)
      (adapted : FirTalos.function sm (integerLimbSourceFn part) = .ok fn)
      (found : n.funcs[fnIdx]? = some fn),
      Wasm.TerminatesWith {} n fnIdx b (.i32 idx :: .i32 word :: tail)
        (fun final values =>
          final = b ∧ values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
    intro fnIdx fn adapted found
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature adapted
    have hBody := ResidentPrimitives.adaptedFunction_body_of_exact adapted (instructions_integerLimb part)
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at
      (notImport_of_closed hClosed _) (found_of_closed hClosed found)
    rw [hBody]
    have hP : fn.params.length = 2 := by rw [paramsEq]; cases part <;> rfl
    have hL : fn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; cases part <;> rfl
    have hR : fn.results.length = 1 := by rw [resultsEq]; cases part <;> rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, integerLimbProgram,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
    cases rel with
    | immediate i small =>
      rw [immediate_int_limbs i small] at hAt
      cases hIdxN : idx.toNat with
      | succ k => simp [hIdxN] at hAt
      | zero =>
        simp only [hIdxN, List.getElem?_cons_zero, Option.some.injEq] at hAt
        subst limb
        have hIdx0 : idx = 0 := UInt32.toNat_inj.mp hIdxN
        subst hIdx0
        have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true small
        have hMagLt : integerMagnitude i < UInt32.size := by
          cases i with
          | ofNat m => rw [Int.ofNat_eq_natCast] at hRange; simp [integerMagnitude, UInt32.size]; omega
          | negSucc m => rw [Int.negSucc_eq] at hRange; simp [integerMagnitude, UInt32.size]; omega
        have hMagLt64 : integerMagnitude i < UInt64.size := by
          cases i with
          | ofNat m => rw [Int.ofNat_eq_natCast] at hRange; simp [integerMagnitude, UInt64.size]; omega
          | negSucc m => rw [Int.negSucc_eq] at hRange; simp [integerMagnitude, UInt64.size]; omega
        apply Wasm.wp_iff_cons rfl
        rw [immediate_word_odd _ (smallInt_bound i), ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left rfl, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        cases part with
        | low =>
          have hLowEq : limbLow (UInt64.ofNat (integerMagnitude i)) = UInt32.ofNat (integerMagnitude i) := by
            unfold limbLow; apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hMagLt64,
              UInt32.toNat_ofNat_of_lt' hMagLt, Nat.mod_eq_of_lt hMagLt]
          have hMagEq := immediate_int_magnitude i small
          dsimp only at hMagEq
          simp only [integerImmediateLimbProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.length_cons, Nat.zero_lt_succ, ite_true,
            List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
          apply Wasm.wp_iff_cons rfl
          by_cases hLt : UInt32.ofNat (Word32.encodeImmediate
              (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)).value < 2147483648
          · rw [ite_eq_left hLt] at hMagEq ⊢
            rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
            simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
              Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
              Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
            rw [show (1 % 32 : UInt32) = 1 from rfl, hMagEq, ← hLowEq]
            simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
          · rw [ite_eq_right hLt] at hMagEq ⊢
            rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
            simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
              List.length_cons, Nat.zero_lt_succ, ite_true,
              List.getElem?_cons_zero, Wasm.wp_sub_cons, Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
            rw [show (1 % 32 : UInt32) = 1 from rfl, hMagEq, ← hLowEq]
            simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
        | high =>
          have hHighEq : limbHigh (UInt64.ofNat (integerMagnitude i)) = 0 := by
            unfold limbHigh; apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hMagLt64]
            change ((integerMagnitude i >>> (32 % 64)) % 2 ^ 32) = 0
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show integerMagnitude i < 2 ^ 32 from hMagLt)]
          simp only [integerImmediateLimbProgram, Wasm.wp_const_cons, Wasm.wp_ret_cons, hHighEq]
          simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
    | heap addr i hdr adm =>
      have hRd64 := adm.limbAt idx.toNat limb hAt
      have ⟨hRdLo, hRdHi, hBnd⟩ := readUInt64_to_parts hRd64
      have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead).1
      have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
        ResidentBigNumeric.heapWord_selected addr hHeap
      let baseAddress := addr.value + headerBytes + 8 * idx.toNat
      have hBaseLt : baseAddress < UInt32.size := by
        have hSizeLe := memRel.size_le
        dsimp [baseAddress]; simp only [naturalLimbBytes] at hBnd; omega
      have hBaseWord :
          ResidentPrimitives.scale8Word idx + (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
          UInt32.ofNat baseAddress := by
        simpa [baseAddress] using ResidentBigNumeric.limbBaseAddress_eq_ofNat addr idx
      have hBaseToNat :
          (ResidentPrimitives.scale8Word idx +
            (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat = baseAddress := by
        rw [hBaseWord]; exact UInt32.toNat_ofNat_of_lt' hBaseLt
      have hMemSize : t.memory.size = b.mem.pages * 65536 := by
        simpa [wasmPageBytes] using memRel.size_eq
      have hInBnd :
          ¬((ResidentPrimitives.scale8Word idx +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat +
            (ResidentBigNumeric.byteOffset part).toNat + 4 > b.mem.pages * 65536) := by
        rw [hBaseToNat, ← hMemSize]
        dsimp [baseAddress]; simp only [naturalLimbBytes] at hBnd
        cases part <;> simp [ResidentBigNumeric.byteOffset] <;> omega
      have hTargetRd :
          b.mem.read32
            (ResidentPrimitives.scale8Word idx +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) +
              ResidentBigNumeric.byteOffset part) =
            (match part with | .low => limbLow limb | .high => limbHigh limb) := by
        let cAddr := baseAddress + (ResidentBigNumeric.byteOffset part).toNat
        have cIn : cAddr + 3 < t.memory.size := by
          dsimp [cAddr, baseAddress]; simp only [naturalLimbBytes] at hBnd
          cases part <;> simp [ResidentBigNumeric.byteOffset] <;> omega
        have hTr := memRel.readUInt32_eq_read32 cIn
        have hAddrEq : UInt32.ofNat cAddr =
            ResidentPrimitives.scale8Word idx +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) +
              ResidentBigNumeric.byteOffset part := by
          apply UInt32.toNat_inj.mp
          have hCLt : cAddr < UInt32.size := by have := memRel.size_le; omega
          rw [UInt32.toNat_ofNat_of_lt' hCLt, UInt32.toNat_add, hBaseToNat]
          exact (Nat.mod_eq_of_lt (by simpa [cAddr] using hCLt)).symm
        rw [← hAddrEq]
        cases part with
        | low =>
          have hRd : t.memory.readUInt32 cAddr = .ok (limbLow limb) := by
            simpa [cAddr, baseAddress, ResidentBigNumeric.byteOffset, naturalLimbBytes] using hRdLo
          rw [hRd] at hTr; exact (Except.ok.inj hTr).symm
        | high =>
          have hRd : t.memory.readUInt32 cAddr = .ok (limbHigh limb) := by
            simpa [cAddr, baseAddress, ResidentBigNumeric.byteOffset, naturalLimbBytes] using hRdHi
          rw [hRd] at hTr; exact (Except.ok.inj hTr).symm
      apply Wasm.wp_iff_cons rfl
      rw [hEven, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        ResidentBigNumeric.heapLimbProgram, ResidentPrimitives.scale8Program,
        List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons,
        Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons,
        List.length_cons, List.length_nil,
        show 0 < 2 by decide, show 1 < 2 by decide, show ¬ (2 < 2) by decide,
        show 2 < 2 + 1 by decide, show 2 - 2 = 0 by decide, ↓reduceIte,
        List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      change Wasm.wp n (.load32 (ResidentBigNumeric.byteOffset part) :: [.ret] ++ _) _ b
        { params := [.i32 (UInt32.ofNat addr.value), .i32 idx],
          locals := [.i32 (ResidentPrimitives.scale8Word idx)],
          values := [.i32 (ResidentPrimitives.scale8Word idx +
            (UInt32.ofNat headerBytes + UInt32.ofNat addr.value))] }
      simp only [List.cons_append, Wasm.wp_load32_cons, ite_eq_right hInBnd, hTargetRd, Wasm.wp_ret_cons]
      simp only [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append]
      exact ⟨trivial, by cases part <;> rfl⟩
  cases part with
  | low => exact hCommon acc.integerLowIdx acc.integerLowFn acc.integerLowAdapted acc.integerLowFound
  | high => exact hCommon acc.integerHighIdx acc.integerHighFn acc.integerHighAdapted acc.integerHighFound

theorem AccessCoreInstalled.magnitudeCount_runs {sm : FwModule} {n : Wasm.Module}
    (acc : AccessCoreInstalled sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {flavor word : UInt32} {mag : Nat} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : MagWordRel t flavor word mag) :
    Wasm.TerminatesWith {} n acc.magnitudeCountIdx b (.i32 flavor :: .i32 word :: tail)
      (fun final values =>
        final = b ∧ values = .i32 (UInt32.ofNat (naturalLimbs mag).length) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature acc.magnitudeCountAdapted
  have hBody := ResidentBigNumeric.adaptedMagnitudeCountSourceFunction_body
    acc.magnitudeCountAdapted acc.integerCountAt acc.naturalCountAt
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    (notImport_of_closed hClosed _) (found_of_closed hClosed acc.magnitudeCountFound)
  rw [hBody]
  have hP : acc.magnitudeCountFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : acc.magnitudeCountFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : acc.magnitudeCountFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, ResidentBigNumeric.magnitudeCountProgram,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rcases rel with ⟨rfl, hNat⟩ | ⟨rfl, i, rfl, hInt⟩
  · rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (acc.naturalCount_runs hClosed memRel hNat)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  · rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (acc.integerCount_runs hClosed memRel hInt)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- Unified `magnitudeLow`/`magnitudeHigh` on `AccessCoreInstalled`: works for BOTH
`flavor = 0` (`NatWordRel`) and `flavor = 1` (`IntWordRel`), AND for ANY `idx < UInt32.size`,
returning `(naturalLimbWordsAt mag idx).1` / `.2`! -/
theorem AccessCoreInstalled.magnitudeLimb_any_runs {sm : FwModule} {n : Wasm.Module}
    (acc : AccessCoreInstalled sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {flavor word : UInt32} {mag idx : Nat}
    {part : ResidentBigNumeric.NaturalLimbPart} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : MagWordRel t flavor word mag)
    (hIdxLt : idx < UInt32.size) :
    Wasm.TerminatesWith {} n
      (match part with | .low => acc.magnitudeLowIdx | .high => acc.magnitudeHighIdx) b
      (.i32 (UInt32.ofNat idx) :: .i32 flavor :: .i32 word :: tail)
      (fun final values =>
        final = b ∧
          values = .i32 (match part with
            | .low => (naturalLimbWordsAt mag idx).1
            | .high => (naturalLimbWordsAt mag idx).2) :: tail) := by
  have hLenLt : (naturalLimbs mag).length < UInt32.size := rel.limbs_length_lt_u32
  have hCommon : ∀ (fnIdx : Nat) (fn : Wasm.Function) (intIdx natIdx : Nat)
      (adapted : FirTalos.function sm (ResidentBigNumeric.magnitudeLimbSourceFunction part) = .ok fn)
      (hIntAt : FirTalos.callIndex? sm (ResidentBigNumeric.integerLimbCallTarget part) = some intIdx)
      (hNatAt : FirTalos.callIndex? sm (ResidentBigNumeric.naturalLimbCallTarget part) = some natIdx)
      (found : n.funcs[fnIdx]? = some fn)
      (hNatCall : ∀ (limb : UInt64), (naturalLimbs mag)[idx]? = some limb → NatWordRel t word mag →
        Wasm.TerminatesWith {} n natIdx b (.i32 (UInt32.ofNat idx) :: .i32 word :: [])
          (fun final values =>
            final = b ∧ values = [.i32 (match part with | .low => limbLow limb | .high => limbHigh limb)]))
      (hIntCall : ∀ (limb : UInt64) (i : Int), (naturalLimbs mag)[idx]? = some limb →
        integerMagnitude i = mag → IntWordRel t word i →
        Wasm.TerminatesWith {} n intIdx b (.i32 (UInt32.ofNat idx) :: .i32 word :: [])
          (fun final values =>
            final = b ∧ values = [.i32 (match part with | .low => limbLow limb | .high => limbHigh limb)])),
      Wasm.TerminatesWith {} n fnIdx b (.i32 (UInt32.ofNat idx) :: .i32 flavor :: .i32 word :: tail)
        (fun final values =>
          final = b ∧
            values = .i32 (match part with
              | .low => (naturalLimbWordsAt mag idx).1
              | .high => (naturalLimbWordsAt mag idx).2) :: tail) := by
    intro fnIdx fn intIdx natIdx adapted hIntAt hNatAt found hNatCall hIntCall
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature adapted
    have hBody := ResidentBigNumeric.adaptedMagnitudeLimbSourceFunction_body
      adapted acc.magnitudeCountAt hIntAt hNatAt
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at
      (notImport_of_closed hClosed _) (found_of_closed hClosed found)
    rw [hBody]
    have hP : fn.params.length = 3 := by rw [paramsEq]; cases part <;> rfl
    have hL : fn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; cases part <;> rfl
    have hR : fn.results.length = 1 := by rw [resultsEq]; cases part <;> rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, ResidentBigNumeric.magnitudeLimbProgram,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 3 by decide, show 1 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw (acc.magnitudeCount_runs hClosed memRel rel (tail := [])) ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
      show 2 < 3 by decide, show ¬ (3 < 3) by decide, show 3 < 3 + 1 by decide, show 3 - 3 = 0 by decide,
      ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    by_cases hIn : idx < (naturalLimbs mag).length
    · have hLtU : UInt32.ofNat idx < UInt32.ofNat (naturalLimbs mag).length := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hIdxLt, UInt32.toNat_ofNat_of_lt' hLenLt]
        exact hIn
      rw [ite_eq_left hLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      have hAt : (naturalLimbs mag)[idx]? = some ((naturalLimbs mag)[idx]'hIn) :=
        List.getElem?_eq_getElem hIn
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 1 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
      apply Wasm.wp_iff_cons rfl
      rcases rel with ⟨rfl, hNat⟩ | ⟨rfl, i, hMag, hInt⟩
      · rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw (hNatCall _ hAt hNat) ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
          hP, hR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
          List.cons_append, List.nil_append]
        exact ⟨trivial, by cases part <;> simp [limbLow, limbHigh, naturalLimbWordsAt, limbHalves,
          naturalLimbAt, List.getD_eq_getElem?_getD, hAt]⟩
      · rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw (hIntCall _ i hAt hMag hInt) ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
          hP, hR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
          List.cons_append, List.nil_append]
        exact ⟨trivial, by cases part <;> simp [limbLow, limbHigh, naturalLimbWordsAt, limbHalves,
          naturalLimbAt, List.getD_eq_getElem?_getD, hAt]⟩
    · have hNotLtU : ¬ (UInt32.ofNat idx < UInt32.ofNat (naturalLimbs mag).length) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hIdxLt, UInt32.toNat_ofNat_of_lt' hLenLt]
        exact hIn
      rw [ite_eq_right hNotLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hNone : (naturalLimbs mag)[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hIn)
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
        hP, hR, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append]
      exact ⟨trivial, by cases part <;> simp [naturalLimbWordsAt, limbHalves, naturalLimbAt,
        List.getD_eq_getElem?_getD, hNone]⟩
  have hIdxVal : (UInt32.ofNat idx).toNat = idx := UInt32.toNat_ofNat_of_lt' hIdxLt
  cases part with
  | low =>
    exact hCommon acc.magnitudeLowIdx acc.magnitudeLowFn acc.integerLowIdx acc.naturalLowIdx
      acc.magnitudeLowAdapted acc.integerLowAt acc.naturalLowAt acc.magnitudeLowFound
      (fun limb hAt hNat => acc.naturalLimb_runs hClosed (part := .low) memRel hNat (by rw [hIdxVal]; exact hAt))
      (fun limb i hAt hMag hInt => acc.integerLimb_runs hClosed (part := .low) memRel hInt (by rw [hIdxVal, hMag]; exact hAt))
  | high =>
    exact hCommon acc.magnitudeHighIdx acc.magnitudeHighFn acc.integerHighIdx acc.naturalHighIdx
      acc.magnitudeHighAdapted acc.integerHighAt acc.naturalHighAt acc.magnitudeHighFound
      (fun limb hAt hNat => acc.naturalLimb_runs hClosed (part := .high) memRel hNat (by rw [hIdxVal]; exact hAt))
      (fun limb i hAt hMag hInt => acc.integerLimb_runs hClosed (part := .high) memRel hInt (by rw [hIdxVal, hMag]; exact hAt))

theorem AccessCoreInstalled.magnitudeLow_runs {sm : FwModule} {n : Wasm.Module}
    (acc : AccessCoreInstalled sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {flavor word : UInt32} {mag idx : Nat}
    {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : MagWordRel t flavor word mag)
    (hIdxLt : idx < UInt32.size) :
    Wasm.TerminatesWith {} n acc.magnitudeLowIdx b
      (.i32 (UInt32.ofNat idx) :: .i32 flavor :: .i32 word :: tail)
      (fun final values => final = b ∧ values = .i32 (naturalLimbWordsAt mag idx).1 :: tail) :=
  acc.magnitudeLimb_any_runs hClosed (part := .low) memRel rel hIdxLt

theorem AccessCoreInstalled.magnitudeHigh_runs {sm : FwModule} {n : Wasm.Module}
    (acc : AccessCoreInstalled sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {flavor word : UInt32} {mag idx : Nat}
    {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : MagWordRel t flavor word mag)
    (hIdxLt : idx < UInt32.size) :
    Wasm.TerminatesWith {} n acc.magnitudeHighIdx b
      (.i32 (UInt32.ofNat idx) :: .i32 flavor :: .i32 word :: tail)
      (fun final values => final = b ∧ values = .i32 (naturalLimbWordsAt mag idx).2 :: tail) :=
  acc.magnitudeLimb_any_runs hClosed (part := .high) memRel rel hIdxLt

theorem NegSuccInstalled.validateNatural_runs {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : NegSuccInstalled sm n g)
    {t : MemoryState} {b : Wasm.Store Unit} {word : UInt32} {v : Nat} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : NatWordRel t word v) :
    Wasm.TerminatesWith {} n inst.validateNatIdx b (.i32 word :: tail)
      (fun final values => final = b ∧ values = tail) := by
  cases rel with
  | immediate v hv =>
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature inst.validateNatAdapted
    have hBody := ResidentBigNumeric.adaptedValidateNaturalFunction_body
      inst.validateNatAdapted inst.access.validateCommonAt inst.access.naturalLowAt inst.access.naturalHighAt
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at
      (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.validateNatFound)
    rw [hBody]
    have hP : inst.validateNatFn.params.length = 1 := by
      rw [paramsEq, ResidentBigNumeric.validateNaturalFunction_params]; rfl
    have hL : inst.validateNatFn.locals.map Wasm.ValueType.zero = [.i32 0] := by
      rw [localsEq, ResidentBigNumeric.validateNaturalFunction_locals]; rfl
    have hR : inst.validateNatFn.results.length = 0 := by
      rw [resultsEq, ResidentBigNumeric.validateNaturalFunction_results]; rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      ResidentBigNumeric.validateNaturalProgram, List.cons_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
      List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    rw [immediate_word_odd v hv, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
      Wasm.Function.numParams, hP, hR, List.take_zero, List.nil_append,
      List.drop_succ_cons, List.drop_zero, and_self]
  | heap addr v hdr adm =>
    simpa using ResidentBigNumeric.terminatesWith_validateNatural_of_naturalAdmission
      inst.validateNatAdapted inst.access.validateCommonAt inst.access.naturalLowAt inst.access.naturalHighAt
      (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.validateNatFound)
      inst.access.validateCommonAdapted (notImport_of_closed inst.closed _)
      (found_of_closed inst.closed inst.access.validateCommonFound)
      inst.access.naturalLowAdapted (notImport_of_closed inst.closed _)
      (found_of_closed inst.closed inst.access.naturalLowFound)
      inst.access.naturalHighAdapted (notImport_of_closed inst.closed _)
      (found_of_closed inst.closed inst.access.naturalHighFound)
      memRel adm

theorem NatAbsInstalled.validateInteger_runs {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : NatAbsInstalled sm n g)
    {t : MemoryState} {b : Wasm.Store Unit} {word : UInt32} {i : Int} {tail : List Wasm.Value}
    (memRel : ResidentMemoryRel t b.mem) (rel : IntWordRel t word i) :
    Wasm.TerminatesWith {} n inst.validateIntIdx b (.i32 word :: tail)
      (fun final values => final = b ∧ values = tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature inst.validateIntAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact inst.validateIntAdapted
    (instructions_validateInteger inst.access.validateCommonAt inst.access.naturalLowAt inst.access.naturalHighAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.validateIntFound)
  rw [hBody]
  have hP : inst.validateIntFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : inst.validateIntFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have hR : inst.validateIntFn.results.length = 0 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    validateIntegerProgram, List.cons_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases rel with
  | immediate i small =>
    apply Wasm.wp_iff_cons rfl
    rw [immediate_word_odd _ (smallInt_bound i), ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr i hdr adm =>
    obtain ⟨hHeap, _, hLive, hMin, _, hExt⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts t addr hdr adm.headerRead
    have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
      ResidentBigNumeric.heapWord_selected addr hHeap
    have hHdrIn : addr.value + headerBytes ≤ t.memory.size := by omega
    obtain ⟨hKindBnd, hKindRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readKind
    obtain ⟨hFlagsBnd, hFlagsRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readFlags
    obtain ⟨hRcBnd, hRcRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readRefCount
    obtain ⟨hAllocBnd, hAllocRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAllocationBytes
    obtain ⟨hAux0Bnd, hAux0Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux0
    obtain ⟨hAux1Bnd, hAux1Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux1
    obtain ⟨hAux2Bnd, hAux2Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux2
    obtain ⟨hAux3Bnd, hAux3Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux3
    have hAddrGe : ¬ UInt32.ofNat addr.value < UInt32.ofNat heapBase := by
      have hAddrLt : addr.value < UInt32.size := by simpa [wordModulus] using addr.isLt
      have hBaseLt : heapBase < UInt32.size := by decide
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hAddrLt, UInt32.toNat_ofNat_of_lt' hBaseLt]
      exact Nat.not_lt.mpr adm.addressBase
    have hAddrAlign : UInt32.ofNat addr.value &&& UInt32.ofNat (target.heapAlignment - 1) = 0 :=
      (heapWord_checks (bits := UInt32.ofNat addr.value) (by simpa using hHeap)).2.2
    have hLiveFlag : hdr.flags &&& liveFlag ≠ 0 := by
      cases hp : hdr.persistent <;> simp [Header.flags, hLive, hp, liveFlag]
    have hCountPos : hdr.aux1 ≠ 0 := by
      intro h0
      have hLen0 : (naturalLimbs (integerMagnitude i)).length = 0 := by
        rw [← adm.limbCount, h0]; rfl
      exact naturalLimbs_ne_nil (integerMagnitude i) (List.eq_nil_of_length_eq_zero hLen0)
    have hCountFits : hdr.aux1 < 536870908 := by
      have hSizeLe := memRel.size_le
      have hAlloc := adm.allocationBytes
      have hLen := adm.limbCount
      have hBase := adm.addressBase
      rw [UInt32.lt_iff_toNat_lt]
      change hdr.aux1.toNat < 536870908
      simp only [headerBytes, naturalLimbBytes, heapBase, UInt32.size] at hAlloc hBase hExt hSizeLe
      omega
    have hAllocExact : hdr.allocationBytes = UInt32.ofNat headerBytes +
        ResidentBigNumericAllocator.scale8Word hdr.aux1 := by
      apply UInt32.toNat_inj.mp
      have hCF : hdr.aux1.toNat < 536870908 := by simpa [UInt32.lt_iff_toNat_lt] using hCountFits
      have hS8 : (ResidentBigNumericAllocator.scale8Word hdr.aux1).toNat = 8 * hdr.aux1.toNat := by
        simp only [ResidentBigNumericAllocator.scale8Word, UInt32.toNat_add]; omega
      rw [UInt32.toNat_add, hS8, UInt32.toNat_ofNat_of_lt' (by decide), adm.allocationBytes, ← adm.limbCount]
      simp only [headerBytes, naturalLimbBytes]; omega
    have hCommonCall :
        Wasm.TerminatesWith {} n inst.access.validateCommonIdx b [.i32 (UInt32.ofNat addr.value)]
          (fun final values => final = b ∧ values = [.i32 hdr.aux1]) := by
      simpa using ResidentBigNumeric.terminatesWith_validateCommon_of_adapted
        (tail := []) inst.access.validateCommonAdapted (notImport_of_closed inst.closed _)
        (found_of_closed inst.closed inst.access.validateCommonFound)
        hAddrGe hAddrAlign hFlagsBnd hAux1Bnd hAllocBnd
        hFlagsRd hAux1Rd hAllocRd hLiveFlag hCountPos hCountFits hAllocExact
    obtain ⟨topLimb, hTopAt, hTopNz, hTopRd64⟩ := adm.topLimb
    have ⟨hTopLo, hTopHi, hTopBnd⟩ := readUInt64_to_parts hTopRd64
    have hLimbB : naturalLimbBytes = 8 := rfl
    rw [hLimbB] at hTopBnd
    have hSubNat : (hdr.aux1 - 1).toNat = hdr.aux1.toNat - 1 := by
      have hPos : 0 < hdr.aux1.toNat := by
        by_contra h0; exact hCountPos (UInt32.toNat_inj.mp (by change hdr.aux1.toNat = 0; omega))
      have hGe : (1 : UInt32) ≤ hdr.aux1 := by
        rw [UInt32.le_iff_toNat_le]; change 1 ≤ hdr.aux1.toNat; omega
      rw [UInt32.toNat_sub_of_le hdr.aux1 1 hGe]; rfl
    have hTopLowCall : ∀ (vs : List Wasm.Value),
        Wasm.TerminatesWith {} n inst.access.naturalLowIdx b
          (.i32 (hdr.aux1 - 1) :: .i32 (UInt32.ofNat addr.value) :: vs)
          (fun final values => final = b ∧ values = .i32 (limbLow topLimb) :: vs) := by
      intro vs
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .low) (tail := vs) inst.access.naturalLowAdapted (notImport_of_closed inst.closed _)
        (found_of_closed inst.closed inst.access.naturalLowFound) memRel hHeap
        (by rw [hSubNat]; change addr.value + headerBytes + 8 * (hdr.aux1.toNat - 1) + 0 + 4 ≤ t.memory.size; omega)
        (by rw [hSubNat]; simpa [ResidentBigNumeric.byteOffset, hLimbB] using hTopLo)
    have hTopHighCall : ∀ (vs : List Wasm.Value),
        Wasm.TerminatesWith {} n inst.access.naturalHighIdx b
          (.i32 (hdr.aux1 - 1) :: .i32 (UInt32.ofNat addr.value) :: vs)
          (fun final values => final = b ∧ values = .i32 (limbHigh topLimb) :: vs) := by
      intro vs
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .high) (tail := vs) inst.access.naturalHighAdapted (notImport_of_closed inst.closed _)
        (found_of_closed inst.closed inst.access.naturalHighFound) memRel hHeap
        (by rw [hSubNat]; change addr.value + headerBytes + 8 * (hdr.aux1.toNat - 1) + 4 + 4 ≤ t.memory.size; omega)
        (by rw [hSubNat]; simpa [ResidentBigNumeric.byteOffset, hLimbB] using hTopHi)
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw hCommonCall
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
      Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, show (1 : Nat) < 2 by decide, Nat.sub_self,
      List.set_cons_zero]
    simp only [ResidentBigNumericAllocator.trapUnlessTrueProgram,
      ResidentAllocator.trapWhenTrueProgram, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
      List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hKindBnd), hKindRd, adm.headerKind]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true,
      ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    have hOwn : (hdr.flags = liveFlag + persistentFlag ∧ hdr.refCount = 0) ∨
        (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) := by
      cases hp : hdr.persistent with
      | true => left; exact ⟨by simp [Header.flags, hp, hLive, liveFlag, persistentFlag], by simpa [hp] using adm.ownership⟩
      | false => right; exact ⟨by simp [Header.flags, hp, hLive, liveFlag], by simpa [hp] using adm.ownership⟩
    apply ResidentBigNumeric.wp_requireOrdinaryOrPersistentProgram
      (locals := ⟨[.i32 (UInt32.ofNat addr.value)], [.i32 hdr.aux1], []⟩)
      (word := UInt32.ofNat addr.value) (flags := hdr.flags) (refCount := hdr.refCount)
      (tail := []) rfl (by simpa [wasmPageBytes] using hFlagsBnd)
      (by simpa [wasmPageBytes] using hRcBnd) hFlagsRd hRcRd hOwn
    simp only [List.append_eq, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hAux0Bnd), hAux0Rd, adm.marker]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true,
      ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hAux2Bnd), hAux2Rd, adm.sign]
    simp only [Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_left (integerSign_lt_two i),
      Wasm.wp_eq_cons, ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ite_eq_right (by simpa [wasmPageBytes] using hAux3Bnd), hAux3Rd, adm.reserved3]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte,
      Nat.sub_self, Wasm.wp_const_cons, Wasm.wp_sub_cons]
    apply Wasm.wp_call_tw (hTopLowCall [])
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self,
      Wasm.wp_sub_cons]
    apply Wasm.wp_call_tw (hTopHighCall [_])
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
    have hTopPairNz :
        ((if limbHigh topLimb = 0 then (1 : UInt32) else 0) &&&
          (if limbLow topLimb = 0 then (1 : UInt32) else 0)) = 0 := by
      by_cases hH : limbHigh topLimb = 0
      · by_cases hL : limbLow topLimb = 0
        · exfalso; exact hTopNz ((limb_eq_iff_parts topLimb 0).mpr ⟨hH, hL⟩)
        · simp [hH, hL]
      · simp [hH]
    rw [hTopPairNz, ite_eq_left rfl, ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
      Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hOne : hdr.aux1 = 1
    · rw [ite_eq_left hOne, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
        List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self,
        Wasm.wp_const_cons, Wasm.wp_sub_cons]
      apply Wasm.wp_call_tw (hTopHighCall [])
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hH0 : limbHigh topLimb = 0
      · rw [ite_eq_left hH0, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self,
          Wasm.wp_const_cons, Wasm.wp_sub_cons]
        apply Wasm.wp_call_tw (hTopLowCall [])
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero,
          Wasm.wp_load32_cons]
        rw [ite_eq_right (by simpa [wasmPageBytes] using hAux2Bnd), hAux2Rd, adm.sign]
        simp only [Wasm.wp_add_cons, Wasm.wp_ltU_cons]
        have hNotSmall : ¬ limbLow topLimb < integerSign i + 1073741824 := by
          obtain ⟨l1, hL1, hBound⟩ := adm.oneLimb_exceeds_smallInt (by rw [hOne]; rfl)
          have hEqTop : topLimb = l1 := by
            rw [hOne, hL1] at hTopAt; simpa using hTopAt.symm
          rw [hEqTop] at hH0 ⊢
          rw [UInt32.add_comm]
          exact hBound hH0
        rw [ite_eq_right hNotSmall]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
      · rw [ite_eq_right hH0, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
    · rw [ite_eq_right hOne, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

set_option maxRecDepth 8192 in
/-- `ResidentBigNumeric.copyFromFunction` (under `Same`) copies `count = (naturalLimbs mag).length`
limbs from a magnitude operand of arbitrary `flavor : UInt32` into `[addr + 32, addr + 32 + 8 * count)`. -/
theorem copyFrom_mag_runs {sm : FwModule} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : FwFunction} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {w flavor addr : UInt32} {mag : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.copyFromFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hCntMax : (naturalLimbs mag).length < 536870908)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs mag).length ≤ UInt32.size)
    (hInMem : addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs mag).length ≤ b.mem.pages * wasmPageBytes)
    (hLow : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs mag).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs mag).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magLowIdx cur [.i32 (UInt32.ofNat j), .i32 flavor, .i32 w]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt mag j).1]))
    (hHigh : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs mag).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs mag).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magHighIdx cur [.i32 (UInt32.ofNat j), .i32 flavor, .i32 w]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt mag j).2])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat (naturalLimbs mag).length), .i32 0, .i32 addr,
        .i32 flavor, .i32 w] ++ tail)
      (fun b' out =>
        b' = { b with mem := writeLimbs32 b.mem addr 0 (naturalLimbs mag) } ∧
        out = tail) := by
  set count := (naturalLimbs mag).length
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.magnitudeLowName, magLowIdx),
     (ResidentBigNumeric.magnitudeHighName, magHighIdx)]
    hSame hAdapt (by simp [hMagLowCall, hMagHighCall])
    (prog := [.loop 0 0 [
      .localGet 3, .localGet 4, .eq,
      .iff 0 0 [.ret] [],
      .localGet 0, .localGet 1, .localGet 3, .call magLowIdx, .localSet 5,
      .localGet 0, .localGet 1, .localGet 3, .call magHighIdx, .localSet 6,
      .localGet 3, .localGet 3, .add, .localSet 7,
      .localGet 7, .localGet 7, .add, .localSet 7,
      .localGet 7, .localGet 7, .add, .localSet 7,
      .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 7, .add,
      .localGet 5, .store32 0,
      .localGet 3, .localGet 3, .add, .localSet 7,
      .localGet 7, .localGet 7, .add, .localSet 7,
      .localGet 7, .localGet 7, .add, .localSet 7,
      .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 7, .add,
      .localGet 6, .store32 4,
      .localGet 3, .const 1, .add, .localSet 3,
      .br 0]]) rfl
  have hNP : gf.numParams = 5 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 0 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32] := by rw [hDec.2.1]; rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hFit' : addr.toNat + 32 + 8 * count ≤ 4294967296 := by simpa only [hB, hL, hU] using hFit
  have hInMem' : addr.toNat + 32 + 8 * count ≤ b.mem.pages * 65536 := by
    simpa only [hB, hL, wasmPageBytes] using hInMem
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat count), .i32 0, .i32 addr,
        .i32 flavor, .i32 w] ++ tail).take gf.numParams).reverse =
      { params := [.i32 w, .i32 flavor, .i32 addr, .i32 0, .i32 (UInt32.ofNat count)],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  let Inv : Wasm.Store Unit → Wasm.Locals → Prop := fun st ls =>
    ∃ (k : Nat) (v0 v1 v2 : Wasm.Value),
      k ≤ count ∧
      st = { b with mem := writeLimbs32 b.mem addr 0 ((naturalLimbs mag).take k) } ∧
      ls = { params := [.i32 w, .i32 flavor, .i32 addr, .i32 (UInt32.ofNat k), .i32 (UInt32.ofNat count)],
             locals := [v0, v1, v2], values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ ls =>
    match ls.params[3]? with
    | some (Wasm.Value.i32 v) => count - v.toNat
    | _ => 0
  simp only [List.cons_append]
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · exact ⟨0, .i32 0, .i32 0, .i32 0, Nat.zero_le _, by simp [writeLimbs32], rfl⟩
  · rintro st ls ⟨k, v0, v1, v2, hKLe, hStEq, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_eq_cons,
      List.length_cons, List.length_nil, show 3 < 5 by decide, show 4 < 5 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    by_cases hDone : k = count
    · subst hDone
      rw [ite_eq_left rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      have hTakeAll : (naturalLimbs mag).take count = naturalLimbs mag :=
        List.take_of_length_le (Nat.le_refl _)
      rw [hTakeAll] at hStEq
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons,
        FunctionBodyPost, hNP, hNR, List.drop_succ_cons, hStEq]
      exact ⟨trivial, trivial⟩
    · have hkLt : k < count := by omega
      have hNeU : UInt32.ofNat k ≠ UInt32.ofNat count := by
        intro h; apply hDone
        have := congrArg UInt32.toNat h
        rwa [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this
      rw [ite_eq_right hNeU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hStPages : st.mem.pages = b.mem.pages := by
        rw [hStEq]; exact writeLimbs32_pages _ _ _ _
      have hStOut : ∀ z, z < addr.toNat + headerBytes ∨
          addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
          st.mem.bytes z = b.mem.bytes z := by
        intro z hz
        rw [hStEq]
        have hLenLe : ((naturalLimbs mag).take k).length ≤ count := by
          rw [List.length_take]; omega
        rw [writeLimbs32_eq_writeLimbsWasm _ _ 0 _ (by rw [hB, hL, hU]; omega)]
        exact writeLimbsWasm_outside b.mem (by rw [hB, hL, hU]; omega) (by rw [hB, hL] at hz ⊢; omega)
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 5 by decide, show 1 < 5 by decide, show 3 < 5 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hLow k st hkLt hStPages hStOut) ?_
      rintro st1 _ ⟨hEq1, rfl⟩; subst st1
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 0 < 5 by decide, show 1 < 5 by decide, show 3 < 5 by decide,
        show ¬ (5 < 5) by decide, show 5 < 5 + 3 by decide, show 5 - 5 = 0 by decide,
        ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hHigh k st hkLt hStPages hStOut) ?_
      rintro st2 _ ⟨hEq2, rfl⟩; subst st2
      have hScale8 :
          ((UInt32.ofNat k + UInt32.ofNat k) + (UInt32.ofNat k + UInt32.ofNat k)) +
          ((UInt32.ofNat k + UInt32.ofNat k) + (UInt32.ofNat k + UInt32.ofNat k)) =
          UInt32.ofNat (naturalLimbBytes * k) := by
        apply UInt32.toNat_inj.mp
        rw [hL]
        simp only [UInt32.toNat_add,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : 8 * k < UInt32.size)]
        omega
      have hAddrEq : UInt32.ofNat (naturalLimbBytes * k) + (UInt32.ofNat headerBytes + addr) =
          addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k) := by ac_rfl
      have hAddrToNat : (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)).toNat =
          addr.toNat + headerBytes + naturalLimbBytes * k := by
        rw [UInt32.toNat_add, UInt32.toNat_add,
          UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega),
          UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
        rw [hB, hL, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hIn0 : ¬ ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)).toNat +
          (0 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
        have hP : wasmPageBytes = 65536 := rfl
        have hIM : addr.toNat + 32 + 8 * count ≤ b.mem.pages * 65536 := by
          simpa only [hB, hL, hP] using hInMem
        rw [hAddrToNat, hStPages, hB, hL]; simp only [UInt32.toNat_zero]; omega
      have hIn4 : ¬ ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)).toNat +
          (4 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
        have hP : wasmPageBytes = 65536 := rfl
        have hIM : addr.toNat + 32 + 8 * count ≤ b.mem.pages * 65536 := by
          simpa only [hB, hL, hP] using hInMem
        rw [hAddrToNat, hStPages, hB, hL]
        change ¬ (addr.toNat + 32 + 8 * k + 4 + 4 > b.mem.pages * 65536)
        have hKLt : k < count := hkLt
        exact Nat.not_lt.mpr (by omega)
      have hKSucc : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega),
          UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
        simp only [UInt32.reduceToNat]; omega
      have hWrPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, Wasm.wp_add_cons,
        List.length_cons, List.length_nil,
        show 2 < 5 by decide, show 3 < 5 by decide,
        show ¬ (5 < 5) by decide, show 5 < 5 + 3 by decide, show 5 - 5 = 0 by decide,
        show ¬ (6 < 5) by decide, show 6 < 5 + 3 by decide, show 6 - 5 = 1 by decide,
        show ¬ (7 < 5) by decide, show 7 < 5 + 3 by decide, show 7 - 5 = 2 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hScale8, hAddrEq]
      simp only [Wasm.wp_store32_cons, Wasm.wp_br_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        List.length_cons, List.length_nil,
        show 2 < 5 by decide, show 3 < 5 by decide,
        show ¬ (6 < 5) by decide, show 6 < 5 + 3 by decide, show 6 - 5 = 1 by decide,
        show ¬ (7 < 5) by decide, show 7 < 5 + 3 by decide, show 7 - 5 = 2 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hScale8, hAddrEq, hWrPages, ite_eq_right hIn0, ite_eq_right hIn4, UInt32.add_zero, hKSucc]
      have hNewMem :
          { st with mem := ((st.mem.write32 (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k))
              (naturalLimbWordsAt mag k).1).write32
              (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k) + 4)
              (naturalLimbWordsAt mag k).2) } =
          { b with mem := writeLimbs32 b.mem addr 0 ((naturalLimbs mag).take (k + 1)) } := by
        rw [List.take_succ_eq_append_getElem hkLt, writeLimbs32_append, Nat.zero_add,
          List.length_take, Nat.min_eq_left (by omega), hStEq]
        have hAt : (naturalLimbs mag)[k]? = some ((naturalLimbs mag)[k]'hkLt) := List.getElem?_eq_getElem hkLt
        have hW1 : (naturalLimbWordsAt mag k).1 = ((naturalLimbs mag)[k]'hkLt).toUInt32 := by
          simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, List.getD_eq_getElem?_getD, hAt]
        have hW2 : (naturalLimbWordsAt mag k).2 = (((naturalLimbs mag)[k]'hkLt) >>> (32 : UInt64)).toUInt32 := by
          simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, List.getD_eq_getElem?_getD, hAt]
        simp only [writeLimbs32, hW1, hW2]
      refine ⟨⟨k + 1, _, _, _, by omega, hNewMem, rfl⟩, ?_⟩
      simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
        UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
        UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
      omega

/-- Flavor-general `ResidentBigNumeric.sumCarryFromFunction` (under `Same`) for arbitrary
`lf rf : UInt32`! -/
theorem sumCarryFrom_mag_runs {sm : FwModule} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : FwFunction} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR lf rf : UInt32} {x y count : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.sumCarryFromFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hCntLt : count < UInt32.size)
    (hLLow : ∀ j < count, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 lf, .i32 wL]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).1]))
    (hLHigh : ∀ j < count, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 lf, .i32 wL]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).2]))
    (hRLow : ∀ j < count, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 rf, .i32 wR]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).1]))
    (hRHigh : ∀ j < count, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 rf, .i32 wR]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).2])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 rf, .i32 wR, .i32 lf, .i32 wL] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2 :: tail) := by
  have hInst : FirTalos.instructions sm ResidentBigNumeric.sumCarryFromFunction []
      ResidentBigNumeric.sumCarryFromFunction.body =
      .ok (ResidentNat.sumCarryLoopProgram magLowIdx magHighIdx) :=
    ResidentNat.instructions_sumCarryFromFunction hMagLowCall hMagHighCall
  have hDec := function_decomp_of_same hSame hAdapt hInst
  have hNP : gf.numParams = 7 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 rf,
        .i32 wR, .i32 lf, .i32 wL] ++ tail).take gf.numParams).reverse =
      ResidentNat.sumCarryArithmeticLocals wL lf wR rf
        0 (UInt32.ofNat count) 0 0 0 0 0 0 0 0 0 0 [] := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero,
      ResidentNat.sumCarryArithmeticLocals]
  rw [hInitEq]
  have hCntVal : (UInt32.ofNat count).toNat = count := UInt32.toNat_ofNat_of_lt' hCntLt
  have hRetPost : FunctionBodyPost gf
      ([.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 rf, .i32 wR, .i32 lf, .i32 wL] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2 :: tail)
      (.Return b [.i32 (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2]) := by
    simp [FunctionBodyPost, hNP, hNR]
  refine ResidentNat.wp_sumCarryLoopProgram_of_limbWords
    (leftWords := paddedLimbWords x count) (rightWords := paddedLimbWords y count)
    (by simp [hCntVal]) (by simp [hCntVal]) ?_ ?_ ?_ ?_ hRetPost
  · intro j hj
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    simpa [hOf, paddedLimbWords, hj'] using hLLow j.toNat hj'
  · intro j hj
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    simpa [hOf, paddedLimbWords, hj'] using hLHigh j.toNat hj'
  · intro j hj
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    simpa [hOf, paddedLimbWords, hj'] using hRLow j.toNat hj'
  · intro j hj
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    simpa [hOf, paddedLimbWords, hj'] using hRHigh j.toNat hj'

/-- Flavor-general `ResidentBigNumeric.writeSumFromFunction` (under `Same`) for arbitrary
`lf rf : UInt32`! -/
theorem writeSumFrom_mag_runs {sm : FwModule} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : FwFunction} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR lf rf addr : UInt32} {x y count : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.writeSumFromFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hCntMax : count < 536870908)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * count ≤ UInt32.size)
    (hInMem : addr.toNat + headerBytes + naturalLimbBytes * count ≤ b.mem.pages * wasmPageBytes)
    (hLLow : ∀ (j : Nat) (cur : Wasm.Store Unit), j < count →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magLowIdx cur [.i32 (UInt32.ofNat j), .i32 lf, .i32 wL]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt x j).1]))
    (hLHigh : ∀ (j : Nat) (cur : Wasm.Store Unit), j < count →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magHighIdx cur [.i32 (UInt32.ofNat j), .i32 lf, .i32 wL]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt x j).2]))
    (hRLow : ∀ (j : Nat) (cur : Wasm.Store Unit), j < count →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magLowIdx cur [.i32 (UInt32.ofNat j), .i32 rf, .i32 wR]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt y j).1]))
    (hRHigh : ∀ (j : Nat) (cur : Wasm.Store Unit), j < count →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magHighIdx cur [.i32 (UInt32.ofNat j), .i32 rf, .i32 wR]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt y j).2])) :
    let res := addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 addr,
        .i32 rf, .i32 wR, .i32 lf, .i32 wL] ++ tail)
      (fun b' out =>
        b' = { b with mem := writeLimbs32 b.mem addr 0 (res.1.map limbUInt64OfWords) } ∧
        out = .i32 res.2 :: tail) := by
  dsimp only
  set res := addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hFit' : addr.toNat + 32 + 8 * count ≤ 4294967296 := by simpa only [hB, hL, hU] using hFit
  have hInMem' : addr.toNat + 32 + 8 * count ≤ b.mem.pages * 65536 := by
    simpa only [hB, hL, wasmPageBytes] using hInMem
  have hCntLt : count < UInt32.size := by omega
  have hCntVal : (UInt32.ofNat count).toNat = count := UInt32.toNat_ofNat_of_lt' hCntLt
  have hInst : FirTalos.instructions sm ResidentBigNumeric.writeSumFromFunction []
      ResidentBigNumeric.writeSumFromFunction.body =
      .ok (ResidentNat.writeSumLoopProgram magLowIdx magHighIdx) :=
    ResidentNat.instructions_writeSumFromFunction hMagLowCall hMagHighCall
  have hDec := function_decomp_of_same hSame hAdapt hInst
  have hNP : gf.numParams = 8 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 addr,
        .i32 rf, .i32 wR, .i32 lf, .i32 wL] ++ tail).take gf.numParams).reverse =
      ResidentNat.writeSumArithmeticLocals wL lf wR rf
        addr 0 (UInt32.ofNat count) 0 0 0 0 0 0 0 0 0 0 [] := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero,
      ResidentNat.writeSumArithmeticLocals]
  rw [hInitEq]
  have hResLen : res.1.length = count := by
    have := (addLimbWords_value (paddedLimbWords x count) (paddedLimbWords y count) 0
      (by simp) (.inl rfl)).1
    simpa [res] using this
  have hPrefixOut : ∀ (j : UInt32) (cur : Wasm.Store Unit), j.toNat < count →
      ResidentNat.WrittenLimbPrefix b addr res.1 j.toNat cur →
      cur.mem.pages = b.mem.pages ∧
      ∀ z, z < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
        cur.mem.bytes z = b.mem.bytes z := by
    intro j cur hj hPre
    have hEqCur := writtenLimbPrefix_eq_writeLimbs32 hPre (by omega)
    refine ⟨by rw [hEqCur]; exact writeLimbs32_pages _ _ _ _, fun z hz => ?_⟩
    exact writtenLimbPrefix_bytes_outside hPre (by omega)
      (by rw [hB, hL, hU]; omega) z (by rw [hB, hL] at hz ⊢; omega)
  refine ResidentNat.wp_writeSumLoopProgram_of_exactPrefix
    (leftWords := paddedLimbWords x count) (rightWords := paddedLimbWords y count)
    (by simp [hCntVal]) (by simp [hCntVal]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    have hO := hPrefixOut j cur hj' hPre
    simpa [hOf, paddedLimbWords, hj'] using hLLow j.toNat cur hj' hO.1 hO.2
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    have hO := hPrefixOut j cur hj' hPre
    simpa [hOf, paddedLimbWords, hj'] using hLHigh j.toNat cur hj' hO.1 hO.2
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    have hO := hPrefixOut j cur hj' hPre
    simpa [hOf, paddedLimbWords, hj'] using hRLow j.toNat cur hj' hO.1 hO.2
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    have hO := hPrefixOut j cur hj' hPre
    simpa [hOf, paddedLimbWords, hj'] using hRHigh j.toNat cur hj' hO.1 hO.2
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hO := hPrefixOut j cur hj' hPre
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    have hBase : (ResidentNat.checkedLimbBase addr j).toNat = addr.toNat + 32 + 8 * j.toNat := by
      conv_lhs => rw [← hOf]
      rw [checkedLimbBase_eq addr j.toNat (by omega), UInt32.toNat_add, UInt32.toNat_add,
        UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega),
        UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
      rw [hB, hL, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hO.1, hBase]
    exact ⟨by omega, by omega⟩
  · intro final hPre
    have hEqCur := writtenLimbPrefix_eq_writeLimbs32 hPre (by rw [hCntVal]; exact hCntMax)
    rw [hCntVal, show res.1.take count = res.1 from List.take_of_length_le (by omega)] at hEqCur
    simp [FunctionBodyPost, hNP, hNR, hEqCur, res]

set_option maxRecDepth 2048 in
/-- Flavor-general `ResidentBigNumeric.differenceScanFromFunction` (under `Same`) for arbitrary
`lf rf : UInt32`! -/
theorem differenceScanFrom_mag_runs {sm : FwModule} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : FwFunction} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR lf rf : UInt32} {x y : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.differenceScanFromFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hLt : y < x)
    (hCntLt : (naturalLimbs x).length < 536870908)
    (hLLow : ∀ j < (naturalLimbs x).length, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 lf, .i32 wL]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).1]))
    (hLHigh : ∀ j < (naturalLimbs x).length, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 lf, .i32 wL]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).2]))
    (hRLow : ∀ j < (naturalLimbs x).length, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 rf, .i32 wR]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).1]))
    (hRHigh : ∀ j < (naturalLimbs x).length, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 rf, .i32 wR]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).2])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 0, .i32 (UInt32.ofNat (naturalLimbs x).length), .i32 0,
        .i32 rf, .i32 wR, .i32 lf, .i32 wL] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (naturalLimbs (x - y)).length) :: tail) := by
  set count := (naturalLimbs x).length
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.magnitudeLowName, magLowIdx),
     (ResidentBigNumeric.magnitudeHighName, magHighIdx)]
    hSame hAdapt (by simp [hMagLowCall, hMagHighCall])
    (prog := [.loop 0 0 [
      .localGet 4, .localGet 5, .eq,
      .iff 0 0 [.localGet 6, .iff 0 0 [.unreachable] [], .localGet 7, .ret] [],
      .localGet 0, .localGet 1, .localGet 4, .call magLowIdx, .localSet 8,
      .localGet 0, .localGet 1, .localGet 4, .call magHighIdx, .localSet 9,
      .localGet 2, .localGet 3, .localGet 4, .call magLowIdx, .localSet 10,
      .localGet 2, .localGet 3, .localGet 4, .call magHighIdx, .localSet 11,
      .localGet 8, .localGet 10, .sub, .localSet 12,
      .localGet 8, .localGet 10, .ltU, .localSet 17,
      .localGet 12, .localGet 6, .ltU, .localSet 18,
      .localGet 12, .localGet 6, .sub, .localSet 12,
      .localGet 17, .localGet 18, .add, .localSet 17,
      .localGet 9, .localGet 11, .sub, .localSet 13,
      .localGet 9, .localGet 11, .ltU, .localSet 18,
      .localGet 13, .localGet 17, .ltU, .localSet 15,
      .localGet 13, .localGet 17, .sub, .localSet 13,
      .localGet 18, .localGet 15, .add, .localSet 17,
      .localGet 12, .const 0, .eq, .localGet 13, .const 0, .eq, .and,
      .iff 0 0
        [.localGet 7, .localSet 19]
        [.localGet 4, .const 1, .add, .localSet 19],
      .localGet 19, .localSet 7,
      .localGet 17, .localSet 6,
      .localGet 4, .const 1, .add, .localSet 4,
      .br 0]]) rfl
  have hNP : gf.numParams = 8 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  have hCanon := subLimbWords_padded_canonical hLt
  dsimp only at hCanon
  have hU : UInt32.size = 4294967296 := rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 0, .i32 (UInt32.ofNat count), .i32 0,
        .i32 rf, .i32 wR, .i32 lf, .i32 wL] ++ tail).take gf.numParams).reverse =
      { params := [.i32 wL, .i32 lf, .i32 wR, .i32 rf,
          .i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 0],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  let Inv : Wasm.Store Unit → Wasm.Locals → Prop := fun st ls =>
    st = b ∧ ∃ (k last : Nat) (borrow : UInt32) (sLoc : List Wasm.Value),
      k ≤ count ∧ last ≤ k ∧
      (subLimbWordsAux ((paddedLimbWords x count).drop k) ((paddedLimbWords y count).drop k)
        borrow k last).2 = (0, (naturalLimbs (x - y)).length) ∧
      sLoc.length = 12 ∧
      ls = { params := [.i32 wL, .i32 lf, .i32 wR, .i32 rf,
               .i32 (UInt32.ofNat k), .i32 (UInt32.ofNat count), .i32 borrow, .i32 (UInt32.ofNat last)],
             locals := sLoc, values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ ls =>
    match ls.params[4]? with
    | some (Wasm.Value.i32 v) => count - v.toNat
    | _ => 0
  simp only [List.cons_append]
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · refine ⟨rfl, 0, 0, 0, _, Nat.zero_le _, Nat.le_refl _, ?_, rfl, rfl⟩
    exact Prod.ext hCanon.2.1 hCanon.2.2.1
  · rintro st ls ⟨rfl, k, last, borrow, sLoc, hKLe, hLastLe, hSubEq, hSLen, rfl⟩
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩ :
        ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11,
          sLoc = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := by
      match sLoc, hSLen with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11], _ =>
        exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_eq_cons,
      List.length_cons, List.length_nil, show 4 < 8 by decide, show 5 < 8 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    by_cases hDone : k = count
    · subst hDone
      rw [ite_eq_left rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      have hDropX : (paddedLimbWords x count).drop count = [] := List.drop_of_length_le (by simp)
      have hDropY : (paddedLimbWords y count).drop count = [] := List.drop_of_length_le (by simp)
      rw [hDropX, hDropY] at hSubEq
      simp only [subLimbWordsAux, Prod.mk.injEq] at hSubEq
      rcases hSubEq with ⟨rfl, hLastEq⟩
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 6 < 8 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine wp_when_eq ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ret_cons,
        List.length_cons, List.length_nil, show 7 < 8 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, hLastEq,
        FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact ⟨trivial, trivial⟩
    · have hkLt : k < count := by omega
      have hNeU : UInt32.ofNat k ≠ UInt32.ofNat count := by
        intro h; apply hDone
        have := congrArg UInt32.toNat h
        rwa [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this
      rw [ite_eq_right hNeU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 8 by decide, show 1 < 8 by decide, show 4 < 8 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hLLow k hkLt) ?_
      rintro st' _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 0 < 8 by decide, show 1 < 8 by decide, show 4 < 8 by decide,
        show ¬ (8 < 8) by decide, show 8 < 8 + 12 by decide, show 8 - 8 = 0 by decide,
        ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hLHigh k hkLt) ?_
      rintro st' _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 2 < 8 by decide, show 3 < 8 by decide, show 4 < 8 by decide,
        show ¬ (9 < 8) by decide, show 9 < 8 + 12 by decide, show 9 - 8 = 1 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hRLow k hkLt) ?_
      rintro st' _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 2 < 8 by decide, show 3 < 8 by decide, show 4 < 8 by decide,
        show ¬ (10 < 8) by decide, show 10 < 8 + 12 by decide, show 10 - 8 = 2 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hRHigh k hkLt) ?_
      rintro st' _ ⟨rfl, rfl⟩
      have hStep := subLimbWordsAux_drop_step x y count k last borrow hkLt
      dsimp only at hStep
      rw [hStep] at hSubEq
      set lx := naturalLimbWordsAt x k
      set ly := naturalLimbWordsAt y k
      set lo := limbDiffLow lx.1 ly.1 borrow
      set hi := limbDiffHigh lx.1 lx.2 ly.1 ly.2 borrow
      set bOut := limbDiffBorrowOut lx.1 lx.2 ly.1 ly.2 borrow
      have hMidComm : (if lx.1 - ly.1 < borrow then (1 : UInt32) else 0) +
          (if lx.1 < ly.1 then 1 else 0) = limbDiffMiddleBorrow lx.1 ly.1 borrow := by
        unfold limbDiffMiddleBorrow; ac_rfl
      have hBOutComm : (if lx.2 - ly.2 < limbDiffMiddleBorrow lx.1 ly.1 borrow then (1 : UInt32) else 0) +
          (if lx.2 < ly.2 then 1 else 0) = bOut := by
        unfold bOut limbDiffBorrowOut; ac_rfl
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_sub_cons, Wasm.wp_ltU_cons, Wasm.wp_add_cons, Wasm.wp_const_cons,
        Wasm.wp_eq_cons, Wasm.wp_and_cons, List.length_cons, List.length_nil,
        show 6 < 8 by decide,
        show ¬ (8 < 8) by decide, show 8 < 8 + 12 by decide, show 8 - 8 = 0 by decide,
        show ¬ (9 < 8) by decide, show 9 < 8 + 12 by decide, show 9 - 8 = 1 by decide,
        show ¬ (10 < 8) by decide, show 10 < 8 + 12 by decide, show 10 - 8 = 2 by decide,
        show ¬ (11 < 8) by decide, show 11 < 8 + 12 by decide, show 11 - 8 = 3 by decide,
        show ¬ (12 < 8) by decide, show 12 < 8 + 12 by decide, show 12 - 8 = 4 by decide,
        show ¬ (13 < 8) by decide, show 13 < 8 + 12 by decide, show 13 - 8 = 5 by decide,
        show ¬ (15 < 8) by decide, show 15 < 8 + 12 by decide, show 15 - 8 = 7 by decide,
        show ¬ (17 < 8) by decide, show 17 < 8 + 12 by decide, show 17 - 8 = 9 by decide,
        show ¬ (18 < 8) by decide, show 18 < 8 + 12 by decide, show 18 - 8 = 10 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hMidComm, hBOutComm]
      have hLoEq : lx.1 - ly.1 - borrow = lo := rfl
      have hHiEq : lx.2 - ly.2 - limbDiffMiddleBorrow lx.1 ly.1 borrow = hi := rfl
      rw [hLoEq, hHiEq]
      have hKSucc : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega),
          UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
        simp only [UInt32.reduceToNat]; omega
      by_cases hZero : lo = 0 ∧ hi = 0
      · have hCond : (if hi = 0 then (1 : UInt32) else 0) &&& (if lo = 0 then 1 else 0) ≠ 0 := by
          rw [and_eq_zero_flags_iff]; exact ⟨hZero.2, hZero.1⟩
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left hCond]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_br_cons,
          List.length_cons, List.length_nil,
          show 4 < 8 by decide, show 6 < 8 by decide, show 7 < 8 by decide,
          show ¬ (17 < 8) by decide, show 17 < 8 + 12 by decide, show 17 - 8 = 9 by decide,
          show ¬ (19 < 8) by decide, show 19 < 8 + 12 by decide, show 19 - 8 = 11 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hKSucc]
        rw [ite_eq_left hZero] at hSubEq
        refine ⟨⟨rfl, k + 1, last, bOut, _, by omega, by omega, hSubEq, rfl, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
        omega
      · have hNotCond : ¬ ((if hi = 0 then (1 : UInt32) else 0) &&& (if lo = 0 then 1 else 0) ≠ 0) := by
          rw [and_eq_zero_flags_iff]; exact fun ⟨h2, h1⟩ => hZero ⟨h1, h2⟩
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right hNotCond]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_br_cons,
          List.length_cons, List.length_nil,
          show 4 < 8 by decide, show 6 < 8 by decide, show 7 < 8 by decide,
          show ¬ (17 < 8) by decide, show 17 < 8 + 12 by decide, show 17 - 8 = 9 by decide,
          show ¬ (19 < 8) by decide, show 19 < 8 + 12 by decide, show 19 - 8 = 11 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hKSucc]
        rw [ite_eq_right hZero] at hSubEq
        refine ⟨⟨rfl, k + 1, k + 1, bOut, _, by omega, Nat.le_refl _, hSubEq, rfl, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
        omega

set_option maxRecDepth 2048 in
/-- Flavor-general `ResidentBigNumeric.writeDifferenceFromFunction` (under `Same`) for arbitrary
`lf rf : UInt32`! -/
theorem writeDifferenceFrom_mag_runs {sm : FwModule} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : FwFunction} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR lf rf addr : UInt32} {x y : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.writeDifferenceFromFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hLt : y < x)
    (hCntLt : (naturalLimbs x).length < 536870908)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ UInt32.size)
    (hInMem : addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤
      b.mem.pages * wasmPageBytes)
    (hLLow : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs x).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magLowIdx cur [.i32 (UInt32.ofNat j), .i32 lf, .i32 wL]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt x j).1]))
    (hLHigh : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs x).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magHighIdx cur [.i32 (UInt32.ofNat j), .i32 lf, .i32 wL]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt x j).2]))
    (hRLow : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs x).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magLowIdx cur [.i32 (UInt32.ofNat j), .i32 rf, .i32 wR]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt y j).1]))
    (hRHigh : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs x).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magHighIdx cur [.i32 (UInt32.ofNat j), .i32 rf, .i32 wR]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt y j).2])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat (naturalLimbs (x - y)).length),
        .i32 (UInt32.ofNat (naturalLimbs x).length), .i32 0, .i32 addr,
        .i32 rf, .i32 wR, .i32 lf, .i32 wL] ++ tail)
      (fun b' out =>
        b' = { b with mem := writeLimbs32 b.mem addr 0 (naturalLimbs (x - y)) } ∧
        out = tail) := by
  set count := (naturalLimbs x).length
  set storeCount := (naturalLimbs (x - y)).length
  set res := subLimbWordsAux (paddedLimbWords x count) (paddedLimbWords y count) 0 0 0
  have hCanon := subLimbWords_padded_canonical hLt
  dsimp only at hCanon
  have hStoreLe : storeCount ≤ count := by
    have h1 := hCanon.2.2.1
    have h2 := hCanon.2.2.2.2.1
    change res.2.2 = storeCount at h1
    change res.2.2 ≤ count at h2
    omega
  have hResLimbs : (res.1.take storeCount).map limbUInt64OfWords = naturalLimbs (x - y) := by
    have h1 := hCanon.2.2.1
    have h2 := hCanon.2.2.2.2.2
    change res.2.2 = storeCount at h1
    change (res.1.take res.2.2).map limbUInt64OfWords = naturalLimbs (x - y) at h2
    rwa [← h1]
  have hResLen : res.1.length = count := by
    have := (subLimbWordsAux_spec (paddedLimbWords x count) (paddedLimbWords y count) 0 0 0
      (by simp) (.inl rfl) (Nat.le_refl _)).1
    simpa [res] using this
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.magnitudeLowName, magLowIdx),
     (ResidentBigNumeric.magnitudeHighName, magHighIdx)]
    hSame hAdapt (by simp [hMagLowCall, hMagHighCall])
    (prog := [.loop 0 0 [
      .localGet 5, .localGet 6, .eq,
      .iff 0 0 [.localGet 8, .iff 0 0 [.unreachable] [], .ret] [],
      .localGet 0, .localGet 1, .localGet 5, .call magLowIdx, .localSet 9,
      .localGet 0, .localGet 1, .localGet 5, .call magHighIdx, .localSet 10,
      .localGet 2, .localGet 3, .localGet 5, .call magLowIdx, .localSet 11,
      .localGet 2, .localGet 3, .localGet 5, .call magHighIdx, .localSet 12,
      .localGet 9, .localGet 11, .sub, .localSet 13,
      .localGet 9, .localGet 11, .ltU, .localSet 18,
      .localGet 13, .localGet 8, .ltU, .localSet 19,
      .localGet 13, .localGet 8, .sub, .localSet 13,
      .localGet 18, .localGet 19, .add, .localSet 18,
      .localGet 10, .localGet 12, .sub, .localSet 14,
      .localGet 10, .localGet 12, .ltU, .localSet 19,
      .localGet 14, .localGet 18, .ltU, .localSet 16,
      .localGet 14, .localGet 18, .sub, .localSet 14,
      .localGet 19, .localGet 16, .add, .localSet 18,
      .localGet 5, .localGet 7, .ltU,
      .iff 0 0
        [.localGet 5, .localGet 5, .add, .localSet 17,
         .localGet 17, .localGet 17, .add, .localSet 17,
         .localGet 17, .localGet 17, .add, .localSet 17,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
         .localGet 13, .store32 0,
         .localGet 5, .localGet 5, .add, .localSet 17,
         .localGet 17, .localGet 17, .add, .localSet 17,
         .localGet 17, .localGet 17, .add, .localSet 17,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
         .localGet 14, .store32 4]
        [],
      .localGet 18, .localSet 8,
      .localGet 5, .const 1, .add, .localSet 5,
      .br 0]]) rfl
  have hNP : gf.numParams = 9 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 0 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hFit' : addr.toNat + 32 + 8 * storeCount ≤ 4294967296 := by simpa only [hB, hL, hU] using hFit
  have hInMem' : addr.toNat + 32 + 8 * storeCount ≤ b.mem.pages * 65536 := by
    simpa only [hB, hL, wasmPageBytes] using hInMem
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat storeCount),
        .i32 (UInt32.ofNat count), .i32 0, .i32 addr,
        .i32 rf, .i32 wR, .i32 lf, .i32 wL] ++ tail).take gf.numParams).reverse =
      { params := [.i32 wL, .i32 lf, .i32 wR, .i32 rf,
          .i32 addr, .i32 0, .i32 (UInt32.ofNat count), .i32 (UInt32.ofNat storeCount), .i32 0],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  let Inv : Wasm.Store Unit → Wasm.Locals → Prop := fun st ls =>
    ∃ (k : Nat) (borrow : UInt32) (sLoc : List Wasm.Value),
      k ≤ count ∧
      st = { b with mem := (writeLimbs32 b.mem addr 0
        ((res.1.take (min k storeCount)).map limbUInt64OfWords)) } ∧
      (subLimbWordsAux ((paddedLimbWords x count).drop k) ((paddedLimbWords y count).drop k)
        borrow k 0).1 = res.1.drop k ∧
      (subLimbWordsAux ((paddedLimbWords x count).drop k) ((paddedLimbWords y count).drop k)
        borrow k 0).2.1 = 0 ∧
      sLoc.length = 12 ∧
      ls = { params := [.i32 wL, .i32 lf, .i32 wR, .i32 rf,
               .i32 addr, .i32 (UInt32.ofNat k), .i32 (UInt32.ofNat count),
               .i32 (UInt32.ofNat storeCount), .i32 borrow],
             locals := sLoc, values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ ls =>
    match ls.params[5]? with
    | some (Wasm.Value.i32 v) => count - v.toNat
    | _ => 0
  simp only [List.cons_append]
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · refine ⟨0, 0, _, Nat.zero_le _, by simp [writeLimbs32], by simp [res], hCanon.2.1, rfl, rfl⟩
  · rintro st ls ⟨k, borrow, sLoc, hKLe, hStEq, hRemList, hRemBr, hSLen, rfl⟩
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩ :
        ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11,
          sLoc = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := by
      match sLoc, hSLen with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11], _ =>
        exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_eq_cons,
      List.length_cons, List.length_nil, show 5 < 9 by decide, show 6 < 9 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    by_cases hDone : k = count
    · subst hDone
      rw [ite_eq_left rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      have hDropX : (paddedLimbWords x count).drop count = [] := List.drop_of_length_le (by simp)
      have hDropY : (paddedLimbWords y count).drop count = [] := List.drop_of_length_le (by simp)
      rw [hDropX, hDropY] at hRemBr
      simp only [subLimbWordsAux] at hRemBr
      subst hRemBr
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 8 < 9 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine wp_when_eq ?_
      have hMinEq : min count storeCount = storeCount := Nat.min_eq_right hStoreLe
      rw [hMinEq, hResLimbs] at hStEq
      simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_zero, List.nil_append, hStEq]
      exact ⟨trivial, trivial⟩
    · have hkLt : k < count := by omega
      have hNeU : UInt32.ofNat k ≠ UInt32.ofNat count := by
        intro h; apply hDone
        have := congrArg UInt32.toNat h
        rwa [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this
      rw [ite_eq_right hNeU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hStPages : st.mem.pages = b.mem.pages := by
        rw [hStEq]; exact writeLimbs32_pages _ _ _ _
      have hStOut : ∀ z, z < addr.toNat + headerBytes ∨
          addr.toNat + headerBytes + naturalLimbBytes * storeCount ≤ z →
          st.mem.bytes z = b.mem.bytes z := by
        intro z hz
        rw [hStEq]
        have hLenLe : ((res.1.take (min k storeCount)).map limbUInt64OfWords).length ≤ storeCount := by
          rw [List.length_map, List.length_take]; omega
        rw [writeLimbs32_eq_writeLimbsWasm _ _ 0 _ (by rw [hB, hL, hU]; omega)]
        exact writeLimbsWasm_outside b.mem (by rw [hB, hL, hU]; omega) (by rw [hB, hL] at hz ⊢; omega)
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 9 by decide, show 1 < 9 by decide, show 5 < 9 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hLLow k st hkLt hStPages hStOut) ?_
      rintro st1 _ ⟨hEq1, rfl⟩; subst st1
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 0 < 9 by decide, show 1 < 9 by decide, show 5 < 9 by decide,
        show ¬ (9 < 9) by decide, show 9 < 9 + 12 by decide, show 9 - 9 = 0 by decide,
        ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hLHigh k st hkLt hStPages hStOut) ?_
      rintro st2 _ ⟨hEq2, rfl⟩; subst st2
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 2 < 9 by decide, show 3 < 9 by decide, show 5 < 9 by decide,
        show ¬ (10 < 9) by decide, show 10 < 9 + 12 by decide, show 10 - 9 = 1 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hRLow k st hkLt hStPages hStOut) ?_
      rintro st3 _ ⟨hEq3, rfl⟩; subst st3
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 2 < 9 by decide, show 3 < 9 by decide, show 5 < 9 by decide,
        show ¬ (11 < 9) by decide, show 11 < 9 + 12 by decide, show 11 - 9 = 2 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hRHigh k st hkLt hStPages hStOut) ?_
      rintro st4 _ ⟨hEq4, rfl⟩; subst st4
      have hStep := subLimbWordsAux_drop_step x y count k 0 borrow hkLt
      dsimp only at hStep
      have hSubIgnoreLast : ∀ (as bs : List LimbWords) (br : UInt32) (j l1 l2 : Nat),
          (subLimbWordsAux as bs br j l1).1 = (subLimbWordsAux as bs br j l2).1 ∧
          (subLimbWordsAux as bs br j l1).2.1 = (subLimbWordsAux as bs br j l2).2.1 := by
        intro as bs br j l1 l2
        induction as generalizing bs br j l1 l2 with
        | nil => cases bs <;> simp [subLimbWordsAux]
        | cons a as ih =>
          cases bs with
          | nil => simp [subLimbWordsAux]
          | cons b' bs =>
            simp only [subLimbWordsAux]
            have hIH := ih bs (limbDiffBorrowOut a.1 a.2 b'.1 b'.2 br) (j + 1)
              (if limbDiffLow a.1 b'.1 br = 0 ∧ limbDiffHigh a.1 a.2 b'.1 b'.2 br = 0 then l1 else j + 1)
              (if limbDiffLow a.1 b'.1 br = 0 ∧ limbDiffHigh a.1 a.2 b'.1 b'.2 br = 0 then l2 else j + 1)
            exact ⟨congrArg _ hIH.1, hIH.2⟩
      set lx := naturalLimbWordsAt x k
      set ly := naturalLimbWordsAt y k
      set lo := limbDiffLow lx.1 ly.1 borrow
      set hi := limbDiffHigh lx.1 lx.2 ly.1 ly.2 borrow
      set bOut := limbDiffBorrowOut lx.1 lx.2 ly.1 ly.2 borrow
      have hRemList' : (lo, hi) :: (subLimbWordsAux ((paddedLimbWords x count).drop (k + 1))
          ((paddedLimbWords y count).drop (k + 1)) bOut (k + 1) 0).1 = res.1.drop k := by
        have h1 := congrArg Prod.fst hStep
        rw [h1, (hSubIgnoreLast _ _ bOut (k + 1) _ 0).1] at hRemList
        exact hRemList
      have hRemBr' : (subLimbWordsAux ((paddedLimbWords x count).drop (k + 1))
          ((paddedLimbWords y count).drop (k + 1)) bOut (k + 1) 0).2.1 = 0 := by
        have h1 := congrArg (fun p => p.2.1) hStep
        rw [h1, (hSubIgnoreLast _ _ bOut (k + 1) _ 0).2] at hRemBr
        exact hRemBr
      have hResDropK : res.1.drop k = res.1[k]'(by omega) :: res.1.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hResDropK] at hRemList'
      have hResAtK : res.1[k]'(by omega) = (lo, hi) := (List.cons.inj hRemList').1.symm
      have hNextList : (subLimbWordsAux ((paddedLimbWords x count).drop (k + 1))
          ((paddedLimbWords y count).drop (k + 1)) bOut (k + 1) 0).1 = res.1.drop (k + 1) :=
        (List.cons.inj hRemList').2
      have hMidComm : (if lx.1 - ly.1 < borrow then (1 : UInt32) else 0) +
          (if lx.1 < ly.1 then 1 else 0) = limbDiffMiddleBorrow lx.1 ly.1 borrow := by
        unfold limbDiffMiddleBorrow; ac_rfl
      have hBOutComm : (if lx.2 - ly.2 < limbDiffMiddleBorrow lx.1 ly.1 borrow then (1 : UInt32) else 0) +
          (if lx.2 < ly.2 then 1 else 0) = bOut := by
        unfold bOut limbDiffBorrowOut; ac_rfl
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_sub_cons, Wasm.wp_ltU_cons, Wasm.wp_add_cons, List.length_cons, List.length_nil,
        show 5 < 9 by decide, show 7 < 9 by decide, show 8 < 9 by decide,
        show ¬ (9 < 9) by decide, show 9 < 9 + 12 by decide, show 9 - 9 = 0 by decide,
        show ¬ (10 < 9) by decide, show 10 < 9 + 12 by decide, show 10 - 9 = 1 by decide,
        show ¬ (11 < 9) by decide, show 11 < 9 + 12 by decide, show 11 - 9 = 2 by decide,
        show ¬ (12 < 9) by decide, show 12 < 9 + 12 by decide, show 12 - 9 = 3 by decide,
        show ¬ (13 < 9) by decide, show 13 < 9 + 12 by decide, show 13 - 9 = 4 by decide,
        show ¬ (14 < 9) by decide, show 14 < 9 + 12 by decide, show 14 - 9 = 5 by decide,
        show ¬ (16 < 9) by decide, show 16 < 9 + 12 by decide, show 16 - 9 = 7 by decide,
        show ¬ (18 < 9) by decide, show 18 < 9 + 12 by decide, show 18 - 9 = 9 by decide,
        show ¬ (19 < 9) by decide, show 19 < 9 + 12 by decide, show 19 - 9 = 10 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hMidComm, hBOutComm]
      have hLoEq : lx.1 - ly.1 - borrow = lo := rfl
      have hHiEq : lx.2 - ly.2 - limbDiffMiddleBorrow lx.1 ly.1 borrow = hi := rfl
      rw [hLoEq, hHiEq]
      have hKSucc : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega),
          UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega)]
        simp only [UInt32.reduceToNat]; omega
      by_cases hStore : k < storeCount
      · have hLtU : UInt32.ofNat k < UInt32.ofNat storeCount := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
          exact hStore
        rw [ite_eq_left hLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        have hScale8 :
            ((UInt32.ofNat k + UInt32.ofNat k) + (UInt32.ofNat k + UInt32.ofNat k)) +
            ((UInt32.ofNat k + UInt32.ofNat k) + (UInt32.ofNat k + UInt32.ofNat k)) =
            UInt32.ofNat (naturalLimbBytes * k) := by
          apply UInt32.toNat_inj.mp
          rw [hL]
          simp only [UInt32.toNat_add,
            UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
            UInt32.toNat_ofNat_of_lt' (by omega : 8 * k < UInt32.size)]
          omega
        have hAddrEq : UInt32.ofNat (naturalLimbBytes * k) + (UInt32.ofNat headerBytes + addr) =
            addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k) := by ac_rfl
        have hAddrToNat : (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)).toNat =
            addr.toNat + headerBytes + naturalLimbBytes * k := by
          rw [UInt32.toNat_add, UInt32.toNat_add,
            UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega), UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
          rw [hB, hL, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hIn0 : ¬ ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)).toNat +
            (0 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
          rw [hAddrToNat, hStPages, hB, hL]; simp only [UInt32.toNat_zero]; omega
        have hIn4 : ¬ ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)).toNat +
            (4 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
          rw [hAddrToNat, hStPages, hB, hL]; simp only [UInt32.reduceToNat]
          have hK1 : 8 * k + 4 + 4 = 8 * (k + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          exact Nat.not_lt.mpr (Nat.le_trans
            (by rw [Nat.add_assoc (addr.toNat + 32), Nat.add_assoc (addr.toNat + 32), hK1]
                exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 hStore) _)
            hInMem')
        have hWrPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_store32_cons, Wasm.wp_br_cons,
          List.length_cons, List.length_nil,
          show 4 < 9 by decide, show 5 < 9 by decide, show 8 < 9 by decide,
          show ¬ (13 < 9) by decide, show 13 < 9 + 12 by decide, show 13 - 9 = 4 by decide,
          show ¬ (14 < 9) by decide, show 14 < 9 + 12 by decide, show 14 - 9 = 5 by decide,
          show ¬ (17 < 9) by decide, show 17 < 9 + 12 by decide, show 17 - 9 = 8 by decide,
          show ¬ (18 < 9) by decide, show 18 < 9 + 12 by decide, show 18 - 9 = 9 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hScale8, hAddrEq, hWrPages, ite_eq_right hIn0, ite_eq_right hIn4, UInt32.add_zero, hKSucc]
        have hNewMem :
            { st with mem := ((st.mem.write32 (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)) lo).write32
                (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k) + 4) hi) } =
            { b with mem := (writeLimbs32 b.mem addr 0
                ((res.1.take (min (k + 1) storeCount)).map limbUInt64OfWords)) } := by
          have hMin1 : min k storeCount = k := Nat.min_eq_left (by omega)
          have hMin2 : min (k + 1) storeCount = k + 1 := Nat.min_eq_left (by omega)
          rw [hMin2, List.take_succ_eq_append_getElem (by omega), hResAtK,
            List.map_append, List.map_singleton, writeLimbs32_append, Nat.zero_add]
          have hLenK : ((res.1.take k).map limbUInt64OfWords).length = k := by
            rw [List.length_map, List.length_take]; omega
          rw [hLenK, hStEq, hMin1]
          have hHalves := limbUInt64OfWords_halves lo hi
          simp only [writeLimbs32, hHalves.1, hHalves.2]
        refine ⟨⟨k + 1, bOut, _, by omega, hNewMem, hNextList, hRemBr', rfl, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
        omega
      · have hNotLtU : ¬ (UInt32.ofNat k < UInt32.ofNat storeCount) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
          exact hStore
        rw [ite_eq_right hNotLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_br_cons,
          List.length_cons, List.length_nil,
          show 5 < 9 by decide, show 8 < 9 by decide,
          show ¬ (18 < 9) by decide, show 18 < 9 + 12 by decide, show 18 - 9 = 9 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hKSucc]
        have hMinSame : min (k + 1) storeCount = min k storeCount := by omega
        rw [← hMinSame] at hStEq
        refine ⟨⟨k + 1, bOut, _, by omega, hStEq, hNextList, hRemBr', rfl, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
        omega

end AccessorsAndLoops

/-! ## Section 5: Arbitrary-precision allocating Wasm refinement for all 4 clean `Int` ops -/

section AllocatingRefinement

/-- Unified 3-way execution outcome for an allocating `Int` operation returning `value : Int`
over `Allocating n R view full ends start g`. -/
inductive IntOpOutcome {V : Type} (n : Wasm.Module)
    (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (full : Store Unit → Prop) (g : Nat)
    (a : Store Host) (b : Store Unit) (value : Int)
    (Ran : Store Unit → Word32 → Prop) (Trapped : Prop) : Prop where
  | immediate (hSmall : WordSize.bits32.isSmallInt value = true)
      (hRun : Ran b (Word32.encodeImmediate
        (WordSize.bits32.encodeSmallIntPayload value) (smallInt_bound value)))
  | allocated (hBig : WordSize.bits32.isSmallInt value = false)
      (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit)
      (hHost : allocateIn (allocateInteger · value) a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', rest, addr))
      (hRel' : R (setHeap (clearFailure a) s' rest) b')
      (hRun : Ran b' addr)
  | oom (hBig : WordSize.bits32.isSmallInt value = false)
      (hCountLt : (naturalLimbs (integerMagnitude value)).length < 536870908)
      (hNoRoom :
        ReleasedBlockIndex.takeExact a.host.runtime.heap.released
            (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)) = none ∧
          (UInt32.size ≤ a.host.runtime.heap.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length) ∨
            (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)) ∧
              b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length)))))
      (hFull : full (setFrontierStore b g oomFrontierMark))
      (hView : view (setFrontierStore b g oomFrontierMark) = view b)
      (hTrap : Trapped)

/-- Unified 3-way execution outcome for an allocating `Nat` operation returning `value : Nat`
over `Allocating n R view full ends start g`. -/
inductive CleanNatOutcome {V : Type} (n : Wasm.Module)
    (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (full : Store Unit → Prop) (g : Nat)
    (a : Store Host) (b : Store Unit) (value : Nat)
    (Ran : Store Unit → Word32 → Prop) (Trapped : Prop) : Prop where
  | immediate (hFits : value ≤ maxImmediatePayload)
      (hRun : Ran b (Word32.encodeImmediate value hFits))
  | allocated (hLarge : maxImmediatePayload < value)
      (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit)
      (hHost : allocateIn (allocateNatural · value) a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', rest, addr))
      (hRel' : R (setHeap (clearFailure a) s' rest) b')
      (hRun : Ran b' addr)
  | oom (hLarge : maxImmediatePayload < value)
      (hCountLt : (naturalLimbs value).length < 536870908)
      (hNoRoom :
        ReleasedBlockIndex.takeExact a.host.runtime.heap.released
            (align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) = none ∧
          (UInt32.size ≤ a.host.runtime.heap.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ∨
            (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) ∧
              b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)))))
      (hFull : full (setFrontierStore b g oomFrontierMark))
      (hView : view (setFrontierStore b g oomFrontierMark) = view b)
      (hTrap : Trapped)

private theorem u32_extend_wrap (w : UInt32) :
    UInt32.ofNat ((UInt64.ofNat w.toNat).toNat % 2 ^ 32) = w := by
  apply UInt32.toNat_inj.mp
  have hLt : w.toNat < UInt64.size := Nat.lt_trans w.toNat_lt (by decide)
  rw [UInt64.toNat_ofNat_of_lt' hLt, Nat.mod_eq_of_lt (show w.toNat < 2 ^ 32 from w.toNat_lt),
    UInt32.toNat_ofNat_of_lt' w.toNat_lt]

/-- Standalone immediate-branch execution of `ResidentNumeric.makeNaturalFunction`
(needs no `makeInteger` installation!). -/
theorem makeNatural_immediate_runs {sm : FwModule} {n : Wasm.Module}
    {idx oneLimbIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {value : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hFits : value ≤ maxImmediatePayload) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (Word32.encodeImmediate value hFits).value) :: tail) := by
  have hBody : gf.body = [
      .localGet 1, .const 0, .eq,
      .iff 0 0
        [.localGet 0, .const 2147483648, .ltU,
         .iff 0 0
           [.localGet 0, .localGet 0, .add, .const 1, .add, .ret]
           [.const ObjectKind.natural.code, .const liveFlag, .const 1,
            .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
            .call oneLimbIdx, .ret]]
        [.const ObjectKind.natural.code, .const liveFlag, .const 1,
         .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
         .call oneLimbIdx, .ret]] ++
      FirTalos.functionTerminal sm ResidentNumeric.makeNaturalFunction :=
    adapted_body_of_map [(ResidentNumeric.allocateOneLimbName, oneLimbIdx)] hAdapt
      (by simp [hOneCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.makeNaturalFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentNumeric.makeNaturalFunction]
  have hLoc : gf.locals = [] := by
    simp [hSig.2.1, ResidentNumeric.makeNaturalFunction]
  have hValLt : value < 2147483648 := by unfold maxImmediatePayload at hFits; omega
  have hLtU : UInt32.ofNat value < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; exact hValLt
  have hEnc : (1 : UInt32) + (UInt32.ofNat value + UInt32.ofNat value) =
      UInt32.ofNat (Word32.encodeImmediate value hFits).value := by
    apply UInt32.toNat_inj.mp
    simp only [Word32.encodeImmediate, UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : value < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega : value * 2 + 1 < UInt32.size)]
    simp only [UInt32.reduceToNat]; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat value), .i32 0], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, ite_eq_left hLtU]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero,
    hEnc, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- Standalone immediate-branch execution of `ResidentNumeric.makeIntegerFunction`
(needs no `makeNatural` installation!). -/
theorem makeInteger_immediate_runs {sm : FwModule} {n : Wasm.Module}
    {idx oneLimbIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {value : Int} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.makeIntegerFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hSmall : WordSize.bits32.isSmallInt value = true) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat (integerMagnitude value)), .i32 (integerSign value)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (UInt32.ofNat (Word32.encodeImmediate
          (WordSize.bits32.encodeSmallIntPayload value) (smallInt_bound value)).value) :: tail) := by
  have hBody : gf.body = [
      .localGet 2, .const 0, .eq,
      .iff 0 0
        [.localGet 1, .const 1073741824, .localGet 0, .add, .ltU,
         .iff 0 0
           [.localGet 0,
            .iff 0 0
              [.const 1, .localGet 1, .sub, .localGet 1, .sub, .ret]
              [.localGet 1, .localGet 1, .add, .const 1, .add, .ret]]
           [.const ObjectKind.integer.code, .const liveFlag, .const 1,
            .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
            .call oneLimbIdx, .ret]]
        [.const ObjectKind.integer.code, .const liveFlag, .const 1,
         .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
         .call oneLimbIdx, .ret]] ++
      FirTalos.functionTerminal sm ResidentNumeric.makeIntegerFunction :=
    adapted_body_of_map [(ResidentNumeric.allocateOneLimbName, oneLimbIdx)] hAdapt
      (by simp [hOneCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.makeIntegerFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentNumeric.makeIntegerFunction]
  have hLoc : gf.locals = [] := by
    simp [hSig.2.1, ResidentNumeric.makeIntegerFunction]
  have ⟨hLo, hHi⟩ := smallInt_bounds hSmall
  have hMagLt : UInt32.ofNat (integerMagnitude value) < integerSign value + 1073741824 := by
    rw [UInt32.lt_iff_toNat_lt]
    cases value with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast] at hLo hHi
      simp only [integerSign, integerMagnitude]
      rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
      have hL : ((0 : UInt32) + 1073741824).toNat = 1073741824 := by decide
      rw [hL]; omega
    | negSucc m =>
      simp only [Int.negSucc_eq] at hLo hHi
      simp only [integerSign, integerMagnitude]
      rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
      have hL : ((1 : UInt32) + 1073741824).toNat = 1073741825 := by decide
      rw [hL]; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat (integerMagnitude value)),
        .i32 (integerSign value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (integerSign value), .i32 (UInt32.ofNat (integerMagnitude value)), .i32 0],
        locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_eq_cons, List.length_cons, List.length_nil, show 2 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_left hMagLt]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, List.length_cons, List.length_nil, show 0 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  cases value with
  | ofNat m =>
    have hSg0 : integerSign (Int.ofNat m) = 0 := rfl
    rw [hSg0, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Int.ofNat_eq_natCast] at hLo hHi
    have hEqWord : (1 : UInt32) + (UInt32.ofNat (integerMagnitude (Int.ofNat m)) +
        UInt32.ofNat (integerMagnitude (Int.ofNat m))) =
        UInt32.ofNat (Word32.encodeImmediate
          (WordSize.bits32.encodeSmallIntPayload (Int.ofNat m)) (smallInt_bound (Int.ofNat m))).value := by
      obtain ⟨_, hW⟩ := makeInteger_immediate_pos_word (low := UInt32.ofNat m)
        (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)
      have hM : (UInt32.ofNat m).toNat = m := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
      unfold smallIntWord at hW
      rw [hM] at hW
      simp only [integerMagnitude]
      rw [UInt32.add_comm (1 : UInt32)]
      exact hW
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_ret_cons,
      List.length_cons, List.length_nil, show 1 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hEqWord,
      FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩
  | negSucc m =>
    have hSg1 : integerSign (Int.negSucc m) = 1 := rfl
    rw [hSg1, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [Int.negSucc_eq] at hLo hHi
    have hEqWord : (1 : UInt32) - UInt32.ofNat (integerMagnitude (Int.negSucc m)) -
        UInt32.ofNat (integerMagnitude (Int.negSucc m)) =
        UInt32.ofNat (Word32.encodeImmediate
          (WordSize.bits32.encodeSmallIntPayload (Int.negSucc m)) (smallInt_bound (Int.negSucc m))).value := by
      obtain ⟨_, hW⟩ := makeInteger_immediate_neg_word (low := UInt32.ofNat (m + 1))
        (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)
      have hM : (UInt32.ofNat (m + 1)).toNat = m + 1 := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
      unfold smallIntWord at hW
      rw [hM] at hW
      simpa only [integerMagnitude, intNegSucc_eq_neg_succ] using hW
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_ret_cons,
      List.length_cons, List.length_nil, show 1 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hEqWord,
      FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩

/-- Helper: if `(naturalLimbs m).length = 1`, then `m < 2^64` and `naturalLimbWordsAt m 0`
equals `(low(m), high(m))`. -/
private theorem oneLimb_lt_u64_and_words {m : Nat} (h1 : (naturalLimbs m).length = 1) :
    m < UInt64.size ∧
    (naturalLimbWordsAt m 0).1 = (UInt64.ofNat m).toUInt32 ∧
    (naturalLimbWordsAt m 0).2 = ((UInt64.ofNat m) >>> (32 : UInt64)).toUInt32 := by
  have hLt : m < UInt64.size := by
    have := naturalLimbs_lt_pow m; rw [h1, Nat.pow_one] at this; exact this
  have hEqL : naturalLimbs m = [UInt64.ofNat m] := by
    unfold naturalLimbs; rw [dite_eq_left hLt]
  refine ⟨hLt, ?_, ?_⟩ <;> simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, hEqL]

/-- Helper: if `2 ≤ (naturalLimbs m).length`, then `2^64 ≤ m` (so `maxImmediatePayload < m`
and `WordSize.bits32.isSmallInt i = false`). -/
private theorem multiLimb_ge_u64 {m : Nat} (hGe : 2 ≤ (naturalLimbs m).length) :
    UInt64.size ≤ m := by
  have := naturalLimbs_ge_pow_pred m hGe
  have hPow : UInt64.size ≤ UInt64.size ^ ((naturalLimbs m).length - 1) := by
    simpa [Nat.pow_one] using Nat.pow_le_pow_right (show 1 ≤ UInt64.size by decide) (by omega : 1 ≤ (naturalLimbs m).length - 1)
  omega

/-- Helper: if `2 ≤ (naturalLimbs (integerMagnitude i)).length`, then `isSmallInt i = false`. -/
private theorem multiLimb_not_smallInt {i : Int}
    (hGe : 2 ≤ (naturalLimbs (integerMagnitude i)).length) :
    WordSize.bits32.isSmallInt i = false := by
  have hBig := multiLimb_ge_u64 hGe
  by_cases hS : WordSize.bits32.isSmallInt i = true
  · have h1 : (naturalLimbs (integerMagnitude i)).length = 1 := by
      rw [immediate_int_limbs i hS]; rfl
    omega
  · simpa using hS

/-- **1. Arbitrary-precision allocating Wasm refinement for `Int.natAbs`** (immediate, 1-limb,
and multi-limb; reuse, bump, and marked OOM). -/
theorem intNatAbs_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (inst : NatAbsInstalled sm n g)
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {w : Word32} {i : Int} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hRep : IntWordRel t (UInt32.ofNat w.value) i)
    (hLive : LiveIntBlock a.host.runtime.heap w i)
    (hCntSafe : (naturalLimbs (integerMagnitude i)).length ≤ 536870780) :
    CleanNatOutcome n R view full g a b i.natAbs
      (fun b' wOut =>
        Wasm.TerminatesWith {} n inst.natAbsIdx b (.i32 (UInt32.ofNat w.value) :: tail)
          (fun final out => final = b' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.natAbsIdx b (.i32 (UInt32.ofNat w.value) :: tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hAbsEq : i.natAbs = integerMagnitude i := by cases i <;> rfl
  rw [hAbsEq]
  have hPagesPos : 0 < b.mem.pages := pages_pos_of_allocating alloc rel
  set count := (naturalLimbs (integerMagnitude i)).length
  have hDec := adapted_body_of_same_map [
    (ResidentBigNumeric.validateIntegerName, inst.validateIntIdx),
    (ResidentBigNumeric.magnitudeCountName, inst.access.magnitudeCountIdx),
    (ResidentBigNumeric.magnitudeLowName, inst.access.magnitudeLowIdx),
    (ResidentBigNumeric.magnitudeHighName, inst.access.magnitudeHighIdx),
    (ResidentNumeric.makeNaturalName, inst.makeNatIdx),
    (ResidentBigNumeric.allocateName, inst.bigAllocIdx),
    (ResidentBigNumeric.copyFromName, inst.copyFromIdx)]
    inst.natAbsSame inst.natAbsAdapted
    (by simp [inst.validateIntAt, inst.access.magnitudeCountAt, inst.access.magnitudeLowAt,
      inst.access.magnitudeHighAt, inst.makeNatAt, inst.bigAllocAt, inst.copyFromAt])
    (prog := [
      .const 1, .localSet 4,
      .localGet 0, .call inst.validateIntIdx,
      .localGet 0, .localGet 4, .call inst.access.magnitudeCountIdx, .localSet 5,
      .localGet 5, .const 1, .eq,
      .iff 0 0
        [.localGet 0, .localGet 4, .const 0, .call inst.access.magnitudeLowIdx, .localSet 6,
         .localGet 0, .localGet 4, .const 0, .call inst.access.magnitudeHighIdx, .localSet 7,
         .localGet 6, .localGet 7, .call inst.makeNatIdx,
         .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
         .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]
        [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 5,
         .call inst.bigAllocIdx, .localSet 1,
         .localGet 0, .localGet 4, .localGet 1, .const 0, .localGet 5, .call inst.copyFromIdx,
         .localGet 1,
         .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
         .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]]) rfl
  have hNP : inst.natAbsFn.numParams = 1 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : inst.natAbsFn.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : inst.natAbsFn.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  have hInitEq : inst.natAbsFn.toLocals
      ((Wasm.Value.i32 (UInt32.ofNat w.value) :: tail).take inst.natAbsFn.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  have hValRun := inst.validateInteger_runs hMemRel hRep (tail := [])
  have hCntRun := inst.access.magnitudeCount_runs inst.closed hMemRel (MagWordRel.ofInt hRep) (tail := [])
  have hPrefix : ∀ (Q : Wasm.Assertion Unit),
      Wasm.wp n ([.iff 0 0
        [.localGet 0, .localGet 4, .const 0, .call inst.access.magnitudeLowIdx, .localSet 6,
         .localGet 0, .localGet 4, .const 0, .call inst.access.magnitudeHighIdx, .localSet 7,
         .localGet 6, .localGet 7, .call inst.makeNatIdx,
         .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
         .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]
        [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 5,
         .call inst.bigAllocIdx, .localSet 1,
         .localGet 0, .localGet 4, .localGet 1, .const 0, .localGet 5, .call inst.copyFromIdx,
         .localGet 1,
         .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
         .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]] ++
        FirTalos.functionTerminal sm inst.natAbsActual) Q b
        { params := [.i32 (UInt32.ofNat w.value)],
          locals := [.i32 0, .i32 0, .i32 0, .i32 1, .i32 (UInt32.ofNat count), .i32 0, .i32 0],
          values := [.i32 (if UInt32.ofNat count = 1 then 1 else 0)] } →
      Wasm.wp n inst.natAbsFn.body Q b
        (inst.natAbsFn.toLocals ((Wasm.Value.i32 (UInt32.ofNat w.value) :: tail).take inst.natAbsFn.numParams).reverse) := by
    intro Q hCont
    rw [hDec.2.2.2, hInitEq]
    simp only [List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 1 by decide, show ¬ (4 < 1) by decide, show 4 < 1 + 7 by decide, show 4 - 1 = 3 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw hValRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 1 by decide, show ¬ (4 < 1) by decide, show 4 < 1 + 7 by decide, show 4 - 1 = 3 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hCntRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
      show ¬ (5 < 1) by decide, show 5 < 1 + 7 by decide, show 5 - 1 = 4 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    exact hCont
  by_cases hOne : count = 1
  · obtain ⟨hLt64, hLo0, hHi0⟩ := oneLimb_lt_u64_and_words hOne
    have hLow0 := inst.access.magnitudeLimb_any_runs inst.closed (part := .low) hMemRel
      (MagWordRel.ofInt hRep) (by decide : 0 < UInt32.size) (tail := [])
    have hHigh0 := inst.access.magnitudeLimb_any_runs inst.closed (part := .high) hMemRel
      (MagWordRel.ofInt hRep) (by decide : 0 < UInt32.size) (tail := [])
    rw [hLo0] at hLow0; rw [hHi0] at hHigh0
    by_cases hFits : integerMagnitude i ≤ maxImmediatePayload
    · refine .immediate hFits (terminatesWith_of_wp_closed inst.closed inst.natAbsFound (hPrefix _ ?_))
      rw [hOne, show UInt32.ofNat 1 = (1 : UInt32) from rfl, ite_eq_left rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        Wasm.Locals.get, Wasm.wp_const_cons, List.length_cons, List.length_nil,
        show 0 < 1 by decide, show ¬ (4 < 1) by decide, show 4 < 1 + 7 by decide, show 4 - 1 = 3 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hLow0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil,
        show 0 < 1 by decide, show ¬ (4 < 1) by decide, show 4 < 1 + 7 by decide, show 4 - 1 = 3 by decide,
        show ¬ (6 < 1) by decide, show 6 < 1 + 7 by decide, show 6 - 1 = 5 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hHigh0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      have hLoEq : (UInt64.ofNat (integerMagnitude i)).toUInt32 = UInt32.ofNat (integerMagnitude i) := by
        apply UInt32.toNat_inj.mp
        have hLt32 : integerMagnitude i < UInt32.size := by unfold maxImmediatePayload at hFits; simp [UInt32.size]; omega
        rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hLt64,
          UInt32.toNat_ofNat_of_lt' hLt32, Nat.mod_eq_of_lt hLt32]
      have hHiZero : ((UInt64.ofNat (integerMagnitude i)) >>> (32 : UInt64)).toUInt32 = 0 := by
        apply UInt32.toNat_inj.mp
        have hLt32 : integerMagnitude i < 4294967296 := by unfold maxImmediatePayload at hFits; omega
        simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hLt64,
          UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow, UInt32.toNat_zero]
        rw [Nat.div_eq_of_lt hLt32]
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil,
        show ¬ (6 < 1) by decide, show 6 < 1 + 7 by decide, show 6 - 1 = 5 by decide,
        show ¬ (7 < 1) by decide, show 7 < 1 + 7 by decide, show 7 - 1 = 6 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hLoEq, hHiZero]
      refine Wasm.wp_call_tw (makeNatural_immediate_runs inst.closed inst.oneLimbAt inst.makeNatAdapted
        inst.makeNatFound hFits (tail := [])) ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_retypeRaw_append hPagesPos rfl rfl rfl rfl rfl rfl ?_
      simp [FunctionBodyPost, hNP, hNR]
    · have hLarge : maxImmediatePayload < integerMagnitude i := Nat.lt_of_not_le hFits
      have hAl40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude i)).length) =
          headerBytes + naturalLimbBytes := by
        change align8 (32 + 8 * count) = 32 + 8; rw [hOne]; decide
      rcases natural_allocBlock_dispatch alloc rel inst.allocAdapted
          (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
          inst.memory32 hLarge (by change count < 536870908; omega) with
        ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, _, _, _, hAllocRun, hRel'⟩ |
        ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
      · rw [hAl40] at hAllocRun hAddrFit hAddrIn
        have hMakeRun := makeNatural_oneLimb_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.makeNatAdapted inst.makeNatFound inst.oneLimbAdapted inst.oneLimbFound
          hLarge hLt64 hAllocRun (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
        refine .allocated hLarge s' rest addr _ hHost hRel'
          (terminatesWith_of_wp_closed inst.closed inst.natAbsFound (hPrefix _ ?_))
        rw [hOne, show UInt32.ofNat 1 = (1 : UInt32) from rfl, ite_eq_left rfl]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_const_cons, List.length_cons, List.length_nil,
          show 0 < 1 by decide, show ¬ (4 < 1) by decide, show 4 < 1 + 7 by decide, show 4 - 1 = 3 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hLow0 ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, List.length_cons, List.length_nil,
          show 0 < 1 by decide, show ¬ (4 < 1) by decide, show 4 < 1 + 7 by decide, show 4 - 1 = 3 by decide,
          show ¬ (6 < 1) by decide, show 6 < 1 + 7 by decide, show 6 - 1 = 5 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hHigh0 ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil,
          show ¬ (6 < 1) by decide, show 6 < 1 + 7 by decide, show 6 - 1 = 5 by decide,
          show ¬ (7 < 1) by decide, show 7 < 1 + 7 by decide, show 7 - 1 = 6 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hMakeRun ?_
        rintro b' _ ⟨rfl, rfl⟩
        refine wp_retypeRaw_append (by simp; omega) rfl rfl rfl rfl rfl rfl ?_
        simp [FunctionBodyPost, hNP, hNR]
      · rw [hAl40] at hAllocOom
        have hMakeOom := makeNatural_oneLimb_oom_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.makeNatAdapted inst.makeNatFound inst.oneLimbAdapted inst.oneLimbFound
          hLarge hLt64 hAllocOom (tail := [])
        refine .oom hLarge (by change count < 536870908; omega) ⟨hTakeNone, hNoRoomInner⟩ hFull hView
          (run_trap_of_wp_closed inst.closed inst.natAbsFound (hPrefix _ ?_))
        rw [hOne, show UInt32.ofNat 1 = (1 : UInt32) from rfl, ite_eq_left rfl]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_const_cons, List.length_cons, List.length_nil,
          show 0 < 1 by decide, show ¬ (4 < 1) by decide, show 4 < 1 + 7 by decide, show 4 - 1 = 3 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hLow0 ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, List.length_cons, List.length_nil,
          show 0 < 1 by decide, show ¬ (4 < 1) by decide, show 4 < 1 + 7 by decide, show 4 - 1 = 3 by decide,
          show ¬ (6 < 1) by decide, show 6 < 1 + 7 by decide, show 6 - 1 = 5 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hHigh0 ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil,
          show ¬ (6 < 1) by decide, show 6 < 1 + 7 by decide, show 6 - 1 = 5 by decide,
          show ¬ (7 < 1) by decide, show 7 < 1 + 7 by decide, show 7 - 1 = 6 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        exact wp_call_trap hMakeOom rfl
  · have hGe2 : 2 ≤ count := by have := naturalLimbs_length_pos (integerMagnitude i); omega
    have hGe64 := multiLimb_ge_u64 hGe2
    have hLarge : maxImmediatePayload < integerMagnitude i := by
      unfold maxImmediatePayload; have : UInt64.size = 18446744073709551616 := rfl; omega
    have hNe1 : UInt32.ofNat count ≠ 1 := by
      intro h; apply hOne
      have := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)] at this; exact this
    have hAlEq : align8 (headerBytes + naturalLimbBytes * count) = headerBytes + naturalLimbBytes * count := by
      simp only [align8, headerBytes, naturalLimbBytes]; omega
    rcases natural_allocBlock_dispatch alloc rel inst.allocAdapted
        (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
        inst.memory32 hLarge (by change count < 536870908; omega) with
      ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, hLiveUnchRaw, _, hAddrLoc, hAllocRun, hRel'⟩ |
      ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
    · have hLiveUnch : ∀ y, heapBase ≤ y → y < a.host.runtime.heap.heapCursor →
          (∀ r ∈ a.host.runtime.heap.released, y < r.address.value ∨ r.address.value + r.bytes ≤ y) →
          b1.mem.bytes y = b.mem.bytes y :=
        (hLiveUnchRaw (addr.value + align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude i)).length))).resolve_left
          (by omega)
      rw [hAlEq] at hAllocRun hAddrFit hAddrIn hAddrLoc
      have hAddrToNat : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' addr.isLt
      have hBigRun := bigAllocate_nat_runs inst.closed inst.oomAt inst.allocAt
        inst.bigAllocAdapted inst.bigAllocFound (by omega : count < 536870908) hAllocRun
        (by rw [hAddrToNat]; omega) (tail := [])
      set mHdr := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
        bigNaturalMarker (UInt32.ofNat count) (UInt32.ofNat (headerBytes + naturalLimbBytes * count))
      have hFrame : ∀ (cur : Wasm.Store Unit),
          cur.mem.pages = b1.mem.pages →
          (∀ z, z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z →
            cur.mem.bytes z = mHdr.bytes z) →
          ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
          IntWordRel (memStateView cur.mem t.heapCursor t.released)
            (UInt32.ofNat w.value) i := fun cur hPcur hOutCur =>
        liveIntBlock_frame_after_alloc hMemRel hRep hLive hPages1 (by rw [hPcur]) (by rw [hPcur]; exact hCap1)
          hLiveUnch (hAddrLoc.imp id fun ⟨blk, hm, ha, hb⟩ => ⟨blk, hm, congrArg Word32.value ha, hb⟩) fun z hz => by
            have hNotLimb : z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z := by
              rcases hz with h1 | h2
              · exact .inl (by omega)
              · exact .inr (by omega)
            rw [hOutCur z hNotLimb]
            exact writeHeader32_outside b1.mem (by rw [hAddrToNat]; omega)
              (by rw [hAddrToNat]; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega))
      have hCopyRun := copyFrom_mag_runs inst.closed inst.copyFromSame inst.copyFromAdapted
        inst.copyFromFound inst.access.magnitudeLowAt inst.access.magnitudeHighAt
        (b := { b1 with mem := mHdr }) (mag := integerMagnitude i)
        (by change count < 536870908; omega) (by rw [hAddrToNat]; change addr.value + headerBytes + naturalLimbBytes * count ≤ UInt32.size; omega)
        (by simp only [mHdr, writeHeader32_pages]; rw [hAddrToNat]; change addr.value + headerBytes + naturalLimbBytes * count ≤ b1.mem.pages * wasmPageBytes; omega)
        (fun j cur hj hPc hOc => by
          have hP' : cur.mem.pages = b1.mem.pages := by simpa [mHdr] using hPc
          have hF := hFrame cur hP' (by simpa [hAddrToNat] using hOc)
          exact inst.access.magnitudeLow_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := []))
        (fun j cur hj hPc hOc => by
          have hP' : cur.mem.pages = b1.mem.pages := by simpa [mHdr] using hPc
          have hF := hFrame cur hP' (by simpa [hAddrToNat] using hOc)
          exact inst.access.magnitudeHigh_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := [])) (tail := [])
      have hFinalMem : writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (naturalLimbs (integerMagnitude i)) =
          writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (integerMagnitude i) := by
        have hEq := writeLimbs32_writeHeader32_eq_writeNaturalBytes b1.mem (UInt32.ofNat addr.value)
          (integerMagnitude i) (by rw [hAddrToNat, hAlEq]; exact Nat.le_of_lt hAddrFit)
        have hAlEq' : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude i)).length) =
            headerBytes + naturalLimbBytes * count := hAlEq
        simpa only [mHdr, hAlEq'] using hEq
      refine .allocated hLarge s' rest addr _ hHost hRel'
        (terminatesWith_of_wp_closed inst.closed inst.natAbsFound (hPrefix _ ?_))
      rw [ite_eq_right hNe1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (5 < 1) by decide, show 5 < 1 + 7 by decide, show 5 - 1 = 4 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hBigRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil,
        show 0 < 1 by decide, show ¬ (1 < 1) by decide, show 1 < 1 + 7 by decide, show 1 - 1 = 0 by decide,
        show ¬ (4 < 1) by decide, show 4 < 1 + 7 by decide, show 4 - 1 = 3 by decide,
        show ¬ (5 < 1) by decide, show 5 < 1 + 7 by decide, show 5 - 1 = 4 by decide,
        ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hCopyRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (1 < 1) by decide, show 1 < 1 + 7 by decide, show 1 - 1 = 0 by decide,
        ↓reduceIte, List.getElem?_cons_zero]
      rw [hFinalMem]
      refine wp_retypeRaw_append (by simp; omega) rfl rfl rfl rfl rfl rfl ?_
      simp [FunctionBodyPost, hNP, hNR]
    · rw [hAlEq] at hAllocOom
      have hBigOom := bigAllocate_oom_alloc_runs inst.closed inst.oomAt inst.allocAt
        inst.bigAllocAdapted inst.bigAllocFound (by omega : count < 536870908) hAllocOom
        (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
      refine .oom hLarge (by change count < 536870908; omega) ⟨hTakeNone, hNoRoomInner⟩ hFull hView
        (run_trap_of_wp_closed inst.closed inst.natAbsFound (hPrefix _ ?_))
      rw [ite_eq_right hNe1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (5 < 1) by decide, show 5 < 1 + 7 by decide, show 5 - 1 = 4 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      exact wp_call_trap hBigOom rfl

set_option maxRecDepth 2048 in
/-- **2. Arbitrary-precision allocating Wasm refinement for `Int.negSucc`** (single-block fixed
body: immediate, 1-limb, and multi-limb; reuse, bump, and marked OOM). -/
theorem intNegSucc_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (inst : NegSuccInstalled sm n g)
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {w : Word32} {v : Nat} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hRep : NatWordRel t (UInt32.ofNat w.value) v)
    (hLive : LiveNaturalBlock a.host.runtime.heap w v)
    (hCntSafe : (naturalLimbs v).length ≤ 536870780) :
    IntOpOutcome n R view full g a b (Int.negSucc v)
      (fun b' wOut => ∀ b'', Drops n inst.decIdx b' (UInt32.ofNat w.value) b'' →
        Wasm.TerminatesWith {} n inst.negSuccIdx b (.i32 (UInt32.ofNat w.value) :: tail)
          (fun final out => final = b'' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.negSuccIdx b (.i32 (UInt32.ofNat w.value) :: tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hPagesPos : 0 < b.mem.pages := pages_pos_of_allocating alloc rel
  have hDec := adapted_body_of_same_map [
    (ResidentNumeric.makeIntegerName, inst.makeIntIdx),
    (ResidentBigNumeric.validateNaturalName, inst.validateNatIdx),
    (ResidentBigNumeric.naturalCountName, inst.access.naturalCountIdx),
    (ResidentBigNumeric.sumCarryFromName, inst.sumCarryIdx),
    (ResidentBigNumeric.allocateName, inst.bigAllocIdx),
    (ResidentBigNumeric.writeSumFromName, inst.writeSumIdx),
    (ResidentRelease.decrementOnceName, inst.decIdx)]
    inst.negSuccSame inst.negSuccAdapted
    (by simp [inst.makeIntAt, inst.validateNatAt, inst.access.naturalCountAt,
      inst.sumCarryAt, inst.bigAllocAt, inst.writeSumAt, inst.decAt])
    (prog := [
      .localGet 0, .const 1, .and,
      .iff 0 0
        [.const 1, .localGet 0, .const 1, .shrU, .const 1, .add, .const 0,
         .call inst.makeIntIdx,
         .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
         .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]
        [.localGet 0, .call inst.validateNatIdx,
         .localGet 0, .call inst.access.naturalCountIdx, .localSet 4,
         .localGet 0, .const 0, .const 3, .const 0, .const 0, .localGet 4, .const 0,
         .call inst.sumCarryIdx, .localSet 5,
         .localGet 4, .localGet 5, .add, .localSet 6,
         .const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .const 1, .localGet 6,
         .call inst.bigAllocIdx, .localSet 1,
         .localGet 0, .const 0, .const 3, .const 0, .localGet 1, .const 0, .localGet 4, .const 0,
         .call inst.writeSumIdx, .localSet 7,
         .localGet 7, .localGet 5, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
         .localGet 5,
         .iff 0 0
           [.localGet 4, .localGet 4, .add, .localSet 8,
            .localGet 8, .localGet 8, .add, .localSet 8,
            .localGet 8, .localGet 8, .add, .localSet 8,
            .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 1, .store32 0,
            .localGet 4, .localGet 4, .add, .localSet 8,
            .localGet 8, .localGet 8, .add, .localSet 8,
            .localGet 8, .localGet 8, .add, .localSet 8,
            .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 0, .store32 4]
           [],
         .localGet 0, .const 1, .and, .iff 0 0 []
           [.localGet 0, .const 0, .eq, .iff 0 0 [] [.localGet 0, .const 1, .call inst.decIdx]],
         .localGet 1, .extendUI32, .wrapI64, .ret]]) rfl
  have hNP : inst.negSuccFn.numParams = 1 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : inst.negSuccFn.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : inst.negSuccFn.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  have hInitEq : inst.negSuccFn.toLocals
      ((Wasm.Value.i32 (UInt32.ofNat w.value) :: tail).take inst.negSuccFn.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  have hMagNS : integerMagnitude (Int.negSucc v) = v + 1 := rfl
  have hSignNS : integerSign (Int.negSucc v) = 1 := rfl
  have hHeapOrImm :
      (∃ hFits : v ≤ maxImmediatePayload, w = Word32.encodeImmediate v hFits) ∨
      (∃ hdr, NaturalValidatorAdmission t w v hdr ∧
        heapBase ≤ w.value ∧
        w.value + headerBytes + naturalLimbBytes * (naturalLimbs v).length ≤ a.host.runtime.heap.heapCursor ∧
        ∀ r ∈ a.host.runtime.heap.released,
          w.value + headerBytes + naturalLimbBytes * (naturalLimbs v).length ≤ r.address.value ∨
          r.address.value + r.bytes ≤ w.value) := by
    generalize hWu : UInt32.ofNat w.value = wu at hRep
    cases hRep with
    | immediate v hFits =>
      have h1 := congrArg UInt32.toNat hWu
      rw [UInt32.toNat_ofNat_of_lt' w.isLt, UInt32.toNat_ofNat_of_lt' (Word32.encodeImmediate v hFits).isLt] at h1
      have hW : w = Word32.encodeImmediate v hFits := by
        cases w; simp only [Word32.encodeImmediate, Word32.mk.injEq] at h1 ⊢; exact h1
      exact .inl ⟨hFits, hW⟩
    | heap addr v hdr hAdm =>
      have h1 := congrArg UInt32.toNat hWu
      rw [UInt32.toNat_ofNat_of_lt' w.isLt, UInt32.toNat_ofNat_of_lt' addr.isLt] at h1
      have hEqW : addr = w := by cases addr; cases w; simp only [Word32.mk.injEq]; exact h1.symm
      subst hEqW
      rcases hLive with ⟨hFits, _⟩ | ⟨hBaseW, hEndW, hDisjRel⟩
      · exact absurd hAdm.heapBacked (Nat.not_lt.mpr hFits)
      · exact .inr ⟨hdr, hAdm, hBaseW, hEndW, hDisjRel⟩
  rcases hHeapOrImm with ⟨hFits, rfl⟩ | ⟨hdrV, hAdmV, hBaseW, hEndW, hDisjRel⟩
  · -- Immediate `Nat` (`v ≤ 2^31 - 1`)
    have hOdd : (1 : UInt32) &&& UInt32.ofNat (Word32.encodeImmediate v hFits).value = 1 :=
      immediate_word_odd v hFits
    have hShr : UInt32.ofNat (Word32.encodeImmediate v hFits).value >>> (1 % 32 : UInt32) = UInt32.ofNat v :=
      immediate_word_shr1 v hFits
    have hVLt : v < 2147483648 := by unfold maxImmediatePayload at hFits; omega
    have hAdd1 : (1 : UInt32) + UInt32.ofNat v = UInt32.ofNat (v + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
        UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
      simp only [UInt32.reduceToNat]; omega
    have hLt64 : integerMagnitude (Int.negSucc v) < UInt64.size := by
      rw [hMagNS]; simp [UInt64.size]; omega
    have hLen1 : (naturalLimbs (integerMagnitude (Int.negSucc v))).length = 1 := by
      unfold naturalLimbs; rw [dite_eq_left hLt64]; rfl
    have hLoEq : (UInt64.ofNat (integerMagnitude (Int.negSucc v))).toUInt32 = UInt32.ofNat (v + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hLt64, hMagNS,
        UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
        Nat.mod_eq_of_lt (by simp; omega)]
    have hHiEq : ((UInt64.ofNat (integerMagnitude (Int.negSucc v))) >>> (32 : UInt64)).toUInt32 = 0 := by
      apply UInt32.toNat_inj.mp
      rw [hMagNS] at hLt64 ⊢
      simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hLt64,
        UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow,
        UInt32.toNat_zero]
      omega
    by_cases hSmall : WordSize.bits32.isSmallInt (Int.negSucc v) = true
    · have hMkRun := makeInteger_immediate_runs inst.closed inst.oneLimbAt inst.makeIntAdapted
        inst.makeIntFound hSmall (b := b) (tail := [])
      rw [hMagNS, hSignNS] at hMkRun
      refine .immediate hSmall fun b'' drops => ?_
      cases drops.same (by rw [hOdd]; decide)
      refine terminatesWith_of_wp_closed inst.closed inst.negSuccFound ?_
      rw [hDec.2.2.2, hInitEq]
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, hOdd]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_shrU_cons, Wasm.wp_add_cons,
        List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, hShr, hAdd1]
      refine Wasm.wp_call_tw hMkRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_retypeRaw_append hPagesPos rfl rfl rfl rfl rfl rfl ?_
      simp [FunctionBodyPost, hNP, hNR]
    · have hBig : WordSize.bits32.isSmallInt (Int.negSucc v) = false := by simpa using hSmall
      have hAl40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude (Int.negSucc v))).length) =
          headerBytes + naturalLimbBytes := by
        rw [hLen1]; decide
      rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
          (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
          inst.memory32 (value := Int.negSucc v) (by rw [hLen1]; decide) with
        ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, _, _, _, hAllocRun, hRel'⟩ |
        ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
      · rw [hAl40] at hAllocRun hAddrFit hAddrIn
        have hMakeRun := makeInteger_oneLimb_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hBig hLt64 hAllocRun (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
        rw [hLoEq, hHiEq, hSignNS] at hMakeRun
        refine .allocated hBig s' rest addr _ hHost hRel' fun b'' drops => ?_
        cases drops.same (by rw [hOdd]; decide)
        refine terminatesWith_of_wp_closed inst.closed inst.negSuccFound ?_
        rw [hDec.2.2.2, hInitEq]
        simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
          List.getElem?_cons_zero, hOdd]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_shrU_cons, Wasm.wp_add_cons,
          List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
          List.getElem?_cons_zero, hShr, hAdd1]
        refine Wasm.wp_call_tw hMakeRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine wp_retypeRaw_append (by simp; omega) rfl rfl rfl rfl rfl rfl ?_
        simp [FunctionBodyPost, hNP, hNR]
      · rw [hAl40] at hAllocOom
        have hMakeOom := makeInteger_oneLimb_oom_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hBig hLt64 hAllocOom (tail := [])
        rw [hLoEq, hHiEq, hSignNS] at hMakeOom
        refine .oom hBig (by rw [hLen1]; decide) ⟨hTakeNone, hNoRoomInner⟩ hFull hView
          (run_trap_of_wp_closed inst.closed inst.negSuccFound ?_)
        rw [hDec.2.2.2, hInitEq]
        simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
          List.getElem?_cons_zero, hOdd]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_shrU_cons, Wasm.wp_add_cons,
          List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
          List.getElem?_cons_zero, hShr, hAdd1]
        exact wp_call_trap hMakeOom rfl
  · -- Heap `Nat` (`maxImmediatePayload < v`, single-block direct `allocate` + `writeSumFrom`!)
    have hEven : (1 : UInt32) &&& UInt32.ofNat w.value = 0 :=
      ResidentBigNumeric.heapWord_selected w (MemoryState.PrefixExtension.readLiveHeader_facts _ w hdrV hAdmV.headerRead).1
    have hLargeV : maxImmediatePayload < v := hAdmV.heapBacked
    have hBig : WordSize.bits32.isSmallInt (Int.negSucc v) = false := by
      apply Bool.eq_false_iff.mpr; intro hS
      have ⟨hLo, _⟩ := smallInt_bounds hS
      rw [Int.negSucc_eq] at hLo; unfold maxImmediatePayload at hLargeV; omega
    set count := (naturalLimbs v).length
    have hCountPos : 1 ≤ count := naturalLimbs_length_pos v
    have hOneLen : (naturalLimbs 1).length = 1 := by
      unfold naturalLimbs; rw [dite_eq_left (by decide)]; rfl
    have hMaxEq : max count (naturalLimbs 1).length = count := by rw [hOneLen]; omega
    have hAddCanon := addLimbWords_padded_canonical v 1
    dsimp only at hAddCanon
    rw [hMaxEq] at hAddCanon
    set sumRes := addLimbWords (paddedLimbWords v count) (paddedLimbWords 1 count) 0
    have hCarryBit : sumRes.2 = 0 ∨ sumRes.2 = 1 := hAddCanon.1
    have hResCountEq : (naturalLimbs (v + 1)).length = count + sumRes.2.toNat := hAddCanon.2.1
    have hResLimbs : sumRes.1.map limbUInt64OfWords ++ (if sumRes.2 = 1 then [1] else []) = naturalLimbs (v + 1) := by
      rcases hCarryBit with h0 | h1
      · simpa [completedAddLimbWords, h0] using hAddCanon.2.2
      · simpa [completedAddLimbWords, h1, limbUInt64OfWords] using hAddCanon.2.2
    have hResCountLt : (naturalLimbs (v + 1)).length < 536870908 := by
      rcases hCarryBit with h0 | h1
      · rw [hResCountEq, h0, UInt32.toNat_zero]; omega
      · rw [hResCountEq, h1, show (1 : UInt32).toNat = 1 from rfl]; omega
    have hResCountU32 : sumRes.2 + UInt32.ofNat count = UInt32.ofNat (naturalLimbs (v + 1)).length := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
        UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega), hResCountEq]
      rcases hCarryBit with h0 | h1
      · rw [h0, UInt32.toNat_zero]; omega
      · rw [h1, show (1 : UInt32).toNat = 1 from rfl]; omega
    have hWord3 : ∀ (t : MemoryState), NatWordRel t 3 1 := fun t => by
      have h1Fits : 1 ≤ Fir.LeanIR.Impure.maxTaggedPayload := by decide
      simpa [Word32.encodeImmediate] using NatWordRel.immediate (s := t) 1 h1Fits
    have hValRun := inst.validateNatural_runs hMemRel hRep (tail := [])
    have hCntRun := inst.access.naturalCount_runs inst.closed hMemRel hRep (tail := [])
    have hCarryRun := sumCarryFrom_mag_runs inst.closed inst.sumCarrySame inst.sumCarryAdapted
      inst.sumCarryFound inst.access.magnitudeLowAt inst.access.magnitudeHighAt
      (count := count) (by simp [UInt32.size]; omega)
      (fun j hj => inst.access.magnitudeLow_runs inst.closed hMemRel
        (MagWordRel.ofNat hRep) (by simp [UInt32.size]; omega) (idx := j) (tail := []))
      (fun j hj => inst.access.magnitudeHigh_runs inst.closed hMemRel
        (MagWordRel.ofNat hRep) (by simp [UInt32.size]; omega) (idx := j) (tail := []))
      (fun j hj => inst.access.magnitudeLow_runs inst.closed hMemRel
        (MagWordRel.ofNat (hWord3 _)) (by simp [UInt32.size]; omega) (idx := j) (tail := []))
      (fun j hj => inst.access.magnitudeHigh_runs inst.closed hMemRel
        (MagWordRel.ofNat (hWord3 _)) (by simp [UInt32.size]; omega) (idx := j) (tail := [])) (tail := [])
    have hHeapPrefix : ∀ (Q : Wasm.Assertion Unit),
        Wasm.wp n ([
          .const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .const 1, .localGet 6,
          .call inst.bigAllocIdx, .localSet 1,
          .localGet 0, .const 0, .const 3, .const 0, .localGet 1, .const 0, .localGet 4, .const 0,
          .call inst.writeSumIdx, .localSet 7,
          .localGet 7, .localGet 5, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
          .localGet 5,
          .iff 0 0
            [.localGet 4, .localGet 4, .add, .localSet 8,
             .localGet 8, .localGet 8, .add, .localSet 8,
             .localGet 8, .localGet 8, .add, .localSet 8,
             .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 1, .store32 0,
             .localGet 4, .localGet 4, .add, .localSet 8,
             .localGet 8, .localGet 8, .add, .localSet 8,
             .localGet 8, .localGet 8, .add, .localSet 8,
             .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 0, .store32 4]
            []] ++ (dropCode 0 inst.decIdx ++ [.localGet 1, .extendUI32, .wrapI64, .ret]))
          (fun cont => match cont with | .Fallthrough _ _ => False | .Break _ _ _ => False | other => Q other) b
          { params := [.i32 (UInt32.ofNat w.value)],
            locals := [.i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat count),
              .i32 sumRes.2, .i32 (UInt32.ofNat (naturalLimbs (v + 1)).length), .i32 0, .i32 0],
            values := [] } →
        Wasm.wp n inst.negSuccFn.body Q b
          (inst.negSuccFn.toLocals ((Wasm.Value.i32 (UInt32.ofNat w.value) :: tail).take inst.negSuccFn.numParams).reverse) := by
      intro Q hCont
      rw [hDec.2.2.2, hInitEq]
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, hEven]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        Wasm.Locals.get, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero]
      refine Wasm.wp_call_tw hValRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero]
      refine Wasm.wp_call_tw hCntRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil,
        show 0 < 1 by decide, show ¬ (4 < 1) by decide, show 4 < 1 + 8 by decide, show 4 - 1 = 3 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hCarryRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_add_cons, List.length_cons, List.length_nil,
        show ¬ (4 < 1) by decide, show 4 < 1 + 8 by decide, show 4 - 1 = 3 by decide,
        show ¬ (5 < 1) by decide, show 5 < 1 + 8 by decide, show 5 - 1 = 4 by decide,
        show ¬ (6 < 1) by decide, show 6 < 1 + 8 by decide, show 6 - 1 = 5 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp.conseq (Q := fun cont => match cont with | .Fallthrough _ _ => False | .Break _ _ _ => False | other => Q other) (fun c hc => by cases c <;> first | exact False.elim hc | exact hc) ?_
      change Wasm.wp n _ _ _
        { params := [.i32 (UInt32.ofNat w.value)],
          locals := [.i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat count),
            .i32 sumRes.2, .i32 (sumRes.2 + UInt32.ofNat count), .i32 0, .i32 0],
          values := [] }
      rw [hResCountU32]
      exact hCont
    have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (v + 1)).length) =
        headerBytes + naturalLimbBytes * (naturalLimbs (v + 1)).length := by
      simp only [align8, headerBytes, naturalLimbBytes]; omega
    rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
        (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
        inst.memory32 (value := Int.negSucc v) (by rw [hMagNS]; exact hResCountLt) with
      ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, hLiveUnch, _, hAddrLoc, hAllocRun, hRel'⟩ |
      ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
    · rw [hMagNS, hAlEq] at hAllocRun hAddrFit hAddrIn hAddrLoc
      have hAddrToNat : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' addr.isLt
      have hBigRun := bigAllocate_int_runs inst.closed inst.oomAt inst.allocAt
        inst.bigAllocAdapted inst.bigAllocFound hResCountLt hAllocRun
        (by rw [hAddrToNat]; omega) (sign := 1) (tail := [])
      set mHdr := writeIntHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.integer.code
        integerSignMagnitudeMarker (UInt32.ofNat (naturalLimbs (v + 1)).length) 1
        (UInt32.ofNat (headerBytes + naturalLimbBytes * (naturalLimbs (v + 1)).length))
      have hCountLeRes : count ≤ (naturalLimbs (v + 1)).length := by omega
      have hFrame : ∀ (cur : Wasm.Store Unit),
          cur.mem.pages = b1.mem.pages →
          (∀ z, z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z →
            cur.mem.bytes z = mHdr.bytes z) →
          ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
          NatWordRel (memStateView cur.mem t.heapCursor t.released)
            (UInt32.ofNat w.value) v := fun cur hPcur hOutCur =>
        liveNatWordRel_frame_after_alloc hMemRel hRep (.inr ⟨hBaseW, hEndW, hDisjRel⟩)
          hPages1 (by rw [hPcur]) (by rw [hPcur]; exact hCap1)
          hLiveUnch (hAddrLoc.imp id fun ⟨blk, hm, ha, hb⟩ => ⟨blk, hm, congrArg Word32.value ha, hb⟩) fun z hz => by
            have hL : naturalLimbBytes = 8 := rfl
            have hNotLimb : z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z := by
              rcases hz with h1 | h2
              · exact .inl (by omega)
              · exact .inr (by rw [hL] at h2 ⊢; omega)
            rw [hOutCur z hNotLimb]
            exact writeIntHeader32_outside b1.mem (by rw [hAddrToNat]; omega)
              (by rw [hAddrToNat]; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega))
      have hWriteRun := writeSumFrom_mag_runs inst.closed inst.writeSumSame inst.writeSumAdapted
        inst.writeSumFound inst.access.magnitudeLowAt inst.access.magnitudeHighAt
        (b := { b1 with mem := mHdr }) (count := count)
        (by omega) (by rw [hAddrToNat]; have hL : naturalLimbBytes = 8 := rfl; rw [hL] at hAddrFit ⊢; omega)
        (by simp only [mHdr, writeIntHeader32_pages]; rw [hAddrToNat]; have hL : naturalLimbBytes = 8 := rfl; rw [hL] at hAddrIn ⊢; omega)
        (fun j cur hj hPc hOc => by
          have hF := hFrame cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat] using hOc)
          exact inst.access.magnitudeLow_runs inst.closed hF.1 (MagWordRel.ofNat hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := []))
        (fun j cur hj hPc hOc => by
          have hF := hFrame cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat] using hOc)
          exact inst.access.magnitudeHigh_runs inst.closed hF.1 (MagWordRel.ofNat hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := []))
        (fun j cur hj hPc hOc => by
          have hF := hFrame cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat] using hOc)
          exact inst.access.magnitudeLow_runs inst.closed hF.1 (MagWordRel.ofNat (hWord3 _))
            (by simp [UInt32.size]; omega) (idx := j) (tail := []))
        (fun j cur hj hPc hOc => by
          have hF := hFrame cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat] using hOc)
          exact inst.access.magnitudeHigh_runs inst.closed hF.1 (MagWordRel.ofNat (hWord3 _))
            (by simp [UInt32.size]; omega) (idx := j) (tail := [])) (tail := [])
      refine .allocated hBig s' rest addr _ hHost hRel' fun b'' drops =>
        terminatesWith_of_wp_closed inst.closed inst.negSuccFound (hHeapPrefix _ ?_)
      simp only [List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show ¬ (6 < 1) by decide, show 6 < 1 + 8 by decide,
        show 6 - 1 = 5 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hBigRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil,
        show 0 < 1 by decide, show ¬ (1 < 1) by decide, show 1 < 1 + 8 by decide, show 1 - 1 = 0 by decide,
        show ¬ (4 < 1) by decide, show 4 < 1 + 8 by decide, show 4 - 1 = 3 by decide,
        ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hWriteRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (5 < 1) by decide, show 5 < 1 + 8 by decide, show 5 - 1 = 4 by decide,
        show ¬ (7 < 1) by decide, show 7 < 1 + 8 by decide, show 7 - 1 = 6 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      have hSR : (addLimbWords (paddedLimbWords v count) (paddedLimbWords 1 count) 0).2 = sumRes.2 := rfl
      rw [hSR, ite_eq_left rfl, ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (5 < 1) by decide, show 5 < 1 + 8 by decide, show 5 - 1 = 4 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rcases hCarryBit with hC0 | hC1
      · rw [hC0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        have hLimbsEq : sumRes.1.map limbUInt64OfWords = naturalLimbs (v + 1) := by
          simpa [hC0] using hResLimbs
        have hSR1 : (addLimbWords (paddedLimbWords v count) (paddedLimbWords 1 count) 0).1 = sumRes.1 := rfl
        have hFinalMem : writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords) =
            writeIntegerBytes b1.mem (UInt32.ofNat addr.value) (Int.negSucc v) := by
          rw [hLimbsEq]
          have hEq := writeLimbs32_writeIntHeader32_eq_writeIntegerBytes b1.mem (UInt32.ofNat addr.value)
            (Int.negSucc v) (by rw [hAddrToNat, hMagNS, hAlEq]; exact Nat.le_of_lt hAddrFit)
          simpa only [mHdr, hMagNS, hSignNS, hAlEq] using hEq
        simp only [List.take_zero, List.drop_zero, List.nil_append, hSR1, hFinalMem]
        refine wp_dropCode drops (fun _ => by simp [Wasm.Locals.get]) ?_
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, Wasm.wp_ret_cons,
          List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show 1 < 1 + 8 by decide,
          show 1 - 1 = 0 by decide, ↓reduceIte, List.getElem?_cons_zero, hSR1, hFinalMem, u32_extend_wrap,
          FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
        exact ⟨trivial, trivial⟩
      · rw [hC1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        have hB : headerBytes = 32 := rfl
        have hL : naturalLimbBytes = 8 := rfl
        have hU : UInt32.size = 4294967296 := rfl
        have hSR1 : (addLimbWords (paddedLimbWords v count) (paddedLimbWords 1 count) 0).1 = sumRes.1 := rfl
        have hScale8 :
            ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) +
            ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) =
            UInt32.ofNat (naturalLimbBytes * count) := by
          apply UInt32.toNat_inj.mp
          rw [hL]
          simp only [UInt32.toNat_add,
            UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : count < UInt32.size),
            UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 8 * count < UInt32.size)]
          omega
        have hAddrEq : UInt32.ofNat (naturalLimbBytes * count) +
            (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
            UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count) := by ac_rfl
        have hAddrC : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
            UInt32.ofNat (naturalLimbBytes * count)).toNat = addr.value + headerBytes + naturalLimbBytes * count := by
          rw [UInt32.toNat_add, UInt32.toNat_add, hAddrToNat,
            UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega),
            UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
          rw [hB, hL] at hAddrFit ⊢; rw [hResCountEq, hC1, show (1 : UInt32).toNat = 1 from rfl] at hAddrFit
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hIn0 : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
            UInt32.ofNat (naturalLimbBytes * count)).toNat + (0 : UInt32).toNat + 4 >
            (writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).pages * 65536) := by
          rw [hAddrC, writeLimbs32_pages]; simp only [mHdr, writeIntHeader32_pages, UInt32.toNat_zero]
          rw [hResCountEq, hC1, show (1 : UInt32).toNat = 1 from rfl] at hAddrIn
          simp only [wasmPageBytes, headerBytes, naturalLimbBytes] at hAddrIn ⊢; omega
        have hIn4 : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
            UInt32.ofNat (naturalLimbBytes * count)).toNat + (4 : UInt32).toNat + 4 >
            ((writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).write32
              (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count)) 1).pages * 65536) := by
          rw [hAddrC]; simp only [Wasm.Mem.write32, writeLimbs32_pages, mHdr, writeIntHeader32_pages, UInt32.reduceToNat]
          have hP : wasmPageBytes = 65536 := rfl
          have hLim : addr.value + 32 + 8 * (count + 1) ≤ b1.mem.pages * 65536 := by
            rw [hResCountEq, hC1, show (1 : UInt32).toNat = 1 from rfl, hB, hL, hP] at hAddrIn; clear * - hAddrIn; omega
          rw [hB, hL]; clear * - hLim; omega
        have hSumLen : (sumRes.1.map limbUInt64OfWords).length = count := by
          rw [List.length_map]
          have := (addLimbWords_value (paddedLimbWords v count) (paddedLimbWords 1 count) 0 (by simp) (.inl rfl)).1
          simpa [sumRes] using this
        have hFinalMem :
            ((writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).write32
              (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count)) 1).write32
              (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count) + 4) 0 =
            writeIntegerBytes b1.mem (UInt32.ofNat addr.value) (Int.negSucc v) := by
          have hApp : writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (naturalLimbs (v + 1)) =
              ((writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count)) 1).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count) + 4) 0 := by
            rw [← hResLimbs, ite_eq_left hC1, writeLimbs32_append, Nat.zero_add, hSumLen]
            rfl
          rw [← hApp]
          have hEq := writeLimbs32_writeIntHeader32_eq_writeIntegerBytes b1.mem (UInt32.ofNat addr.value)
            (Int.negSucc v) (by rw [hAddrToNat, hMagNS, hAlEq]; exact Nat.le_of_lt hAddrFit)
          simpa only [mHdr, hMagNS, hSignNS, hAlEq] using hEq
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
          Wasm.Locals.set?, Wasm.wp_store32_cons, Wasm.wp_nil, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
          Wasm.wp_ret_cons, List.length_cons, List.length_nil,
          show ¬ (1 < 1) by decide, show 1 < 1 + 8 by decide, show 1 - 1 = 0 by decide,
          show ¬ (4 < 1) by decide, show 4 < 1 + 8 by decide, show 4 - 1 = 3 by decide,
          show ¬ (8 < 1) by decide, show 8 < 1 + 8 by decide, show 8 - 1 = 7 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hSR1, hScale8, hAddrEq, ite_eq_right hIn0, ite_eq_right hIn4, UInt32.add_zero, hFinalMem]
        refine wp_dropCode drops (fun _ => by simp [Wasm.Locals.get]) ?_
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
          Wasm.wp_ret_cons, List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show 1 < 1 + 8 by decide,
          show 1 - 1 = 0 by decide, ↓reduceIte, List.getElem?_cons_zero, u32_extend_wrap, FunctionBodyPost, hNP, hNR,
          List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
        exact ⟨trivial, trivial⟩
    · rw [hMagNS, hAlEq] at hAllocOom
      have hBigOom := bigAllocate_oom_alloc_runs inst.closed inst.oomAt inst.allocAt
        inst.bigAllocAdapted inst.bigAllocFound hResCountLt hAllocOom
        (k := ObjectKind.integer.code) (mk := integerSignMagnitudeMarker) (sg := 1) (tail := [])
      refine .oom hBig (by rw [hMagNS]; exact hResCountLt) ⟨hTakeNone, hNoRoomInner⟩ hFull hView
        (run_trap_of_wp_closed inst.closed inst.negSuccFound (hHeapPrefix _ ?_))
      simp only [List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show ¬ (6 < 1) by decide, show 6 < 1 + 8 by decide,
        show 6 - 1 = 5 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      exact wp_call_trap hBigOom rfl

/-! ### `integerCombine`, `Int.add`, `Int.sub`, and `Int.neg` -/

private def combineSameSignProg {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntCombineAllInstalled sm n g) : Wasm.Program := [
  .localGet 13, .localSet 15,
  .localGet 5, .localGet 6, .ltU,
  .iff 0 0 [.localGet 6, .localSet 7] [.localGet 5, .localSet 7],
  .localGet 0, .localGet 3, .localGet 1, .localGet 4, .const 0, .localGet 7, .const 0,
  .call inst.sumCarryIdx, .localSet 16,
  .localGet 7, .localGet 16, .add, .localSet 8,
  .localGet 8, .const 1, .eq,
  .iff 0 0
    [.localGet 0, .localGet 3, .const 0, .call inst.decCore.magnitudeLowIdx, .localSet 9,
     .localGet 0, .localGet 3, .const 0, .call inst.decCore.magnitudeHighIdx, .localSet 10,
     .localGet 1, .localGet 4, .const 0, .call inst.decCore.magnitudeLowIdx, .localSet 11,
     .localGet 1, .localGet 4, .const 0, .call inst.decCore.magnitudeHighIdx, .localSet 12,
     .localGet 15, .localGet 9, .localGet 10, .localGet 11, .localGet 12,
     .call inst.intSumIdx, .ret]
    [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker,
     .localGet 15, .localGet 8, .call inst.bigAllocIdx, .localSet 20,
     .localGet 0, .localGet 3, .localGet 1, .localGet 4, .localGet 20,
     .const 0, .localGet 7, .const 0, .call inst.writeSumIdx, .localSet 17,
     .localGet 17, .localGet 16, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet 16,
     .iff 0 0
       [.localGet 7, .localGet 7, .add, .localSet 18,
        .localGet 18, .localGet 18, .add, .localSet 18,
        .localGet 18, .localGet 18, .add, .localSet 18,
        .localGet 20, .const (UInt32.ofNat headerBytes), .add, .localGet 18, .add, .const 1, .store32 0,
        .localGet 7, .localGet 7, .add, .localSet 18,
        .localGet 18, .localGet 18, .add, .localSet 18,
        .localGet 18, .localGet 18, .add, .localSet 18,
        .localGet 20, .const (UInt32.ofNat headerBytes), .add, .localGet 18, .add, .const 0, .store32 4]
       [],
     .localGet 20, .ret]]

private def combineOppSignProg {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntCombineAllInstalled sm n g) : Wasm.Program := [
  .localGet 0, .const 1, .localGet 1, .const 1, .call inst.decCore.compareIdx, .localSet 19,
  .localGet 19, .const 0, .eq,
  .iff 0 0
    [.const 0, .const 0, .const 0, .call inst.makeIntIdx, .ret]
    [.localGet 19, .const 1, .eq,
     .iff 0 0
       [.localGet 1, .localSet 21, .localGet 0, .localSet 22,
        .localGet 14, .localSet 15, .localGet 6, .localSet 7]
       [.localGet 0, .localSet 21, .localGet 1, .localSet 22,
        .localGet 13, .localSet 15, .localGet 5, .localSet 7],
     .localGet 21, .localGet 3, .localGet 22, .localGet 4,
     .const 0, .localGet 7, .const 0, .const 0, .call inst.diffScanIdx, .localSet 8,
     .localGet 8, .const 1, .eq,
     .iff 0 0
       [.localGet 15,
        .localGet 21, .localGet 3, .localGet 22, .localGet 4, .call inst.diffLowIdx,
        .localGet 21, .localGet 3, .localGet 22, .localGet 4, .call inst.diffHighIdx,
        .call inst.makeIntIdx, .ret]
       [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker,
        .localGet 15, .localGet 8, .call inst.bigAllocIdx, .localSet 20,
        .localGet 21, .localGet 3, .localGet 22, .localGet 4, .localGet 20,
        .const 0, .localGet 7, .localGet 8, .const 0, .call inst.writeDiffIdx,
        .localGet 20, .ret]]]

set_option maxRecDepth 2048 in
private theorem integerCombine_adapted_body {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntCombineAllInstalled sm n g) :
    inst.combineFn.numParams = 3 ∧
    inst.combineFn.results.length = 1 ∧
    inst.combineFn.locals = List.replicate 20 .i32 ∧
    inst.combineFn.body = [
      .const 1, .localSet 3, .const 1, .localSet 4,
      .localGet 0, .call inst.decCore.validateIntegerIdx,
      .localGet 1, .call inst.decCore.validateIntegerIdx,
      .localGet 0, .call inst.decCore.integerCountIdx, .localSet 5,
      .localGet 1, .call inst.decCore.integerCountIdx, .localSet 6,
      .localGet 0, .call inst.decCore.integerSignIdx, .localSet 13,
      .localGet 1, .call inst.decCore.integerSignIdx, .localSet 14,
      .localGet 2, .iff 0 0 [.const 1, .localGet 14, .sub, .localSet 14] [],
      .localGet 13, .localGet 14, .eq,
      .iff 0 0 (combineSameSignProg inst) (combineOppSignProg inst)] ++
      FirTalos.functionTerminal sm inst.combineActual := by
  have hDec := adapted_body_of_same_map [
    (ResidentBigNumeric.validateIntegerName, inst.decCore.validateIntegerIdx),
    (ResidentBigNumeric.integerCountName, inst.decCore.integerCountIdx),
    (ResidentBigNumeric.integerSignName, inst.decCore.integerSignIdx),
    (ResidentBigNumeric.sumCarryFromName, inst.sumCarryIdx),
    (ResidentBigNumeric.magnitudeLowName, inst.decCore.magnitudeLowIdx),
    (ResidentBigNumeric.magnitudeHighName, inst.decCore.magnitudeHighIdx),
    (ResidentNumeric.integerSumName, inst.intSumIdx),
    (ResidentBigNumeric.allocateName, inst.bigAllocIdx),
    (ResidentBigNumeric.writeSumFromName, inst.writeSumIdx),
    (ResidentBigNumeric.compareName, inst.decCore.compareIdx),
    (ResidentNumeric.makeIntegerName, inst.makeIntIdx),
    (ResidentBigNumeric.differenceScanFromName, inst.diffScanIdx),
    (ResidentBigNumeric.differenceLowName, inst.diffLowIdx),
    (ResidentBigNumeric.differenceHighName, inst.diffHighIdx),
    (ResidentBigNumeric.writeDifferenceFromName, inst.writeDiffIdx)]
    inst.combineSame inst.combineAdapted
    (by simp [inst.decCore.validateIntegerAt, inst.decCore.integerCountAt, inst.decCore.integerSignAt,
      inst.sumCarryAt, inst.decCore.magnitudeLowAt, inst.decCore.magnitudeHighAt, inst.intSumAt,
      inst.bigAllocAt, inst.writeSumAt, inst.decCore.compareAt, inst.makeIntAt, inst.diffScanAt,
      inst.diffLowAt, inst.diffHighAt, inst.writeDiffAt]) rfl
  refine ⟨by rw [Wasm.Function.numParams, hDec.1]; rfl,
    by rw [hDec.2.2.1]; rfl,
    by rw [hDec.2.1]; rfl,
    hDec.2.2.2⟩

/-- Helper: same-sign `integerCombine` branch always satisfies `integerSign res = ls`! -/
private theorem sameSign_resultSign {x y : Int} {invert : UInt32}
    (hInv : invert = 0 ∨ invert = 1)
    (hSame : integerSign x = if invert = 0 then integerSign y else 1 - integerSign y) :
    let res : Int := if invert = 0 then x + y else x - y
    integerMagnitude res = integerMagnitude x + integerMagnitude y ∧
    integerSign res = integerSign x := by
  have hCases := (integerCombine_sign_cases x y invert hInv).1 hSame
  dsimp only at hCases ⊢
  refine ⟨hCases.1, ?_⟩
  by_cases hZ : integerMagnitude (if invert = 0 then x + y else x - y) = 0
  · rw [hCases.2, ite_eq_left hZ]
    rw [hCases.1] at hZ
    have hx0 : integerMagnitude x = 0 := by omega
    cases x with
    | ofNat m => rfl
    | negSucc m => simp [integerMagnitude] at hx0
  · rw [hCases.2, ite_eq_right hZ]

set_option maxRecDepth 4096 in
/-- Helper: executing the same-sign continuation of `integerCombineFunction` for arbitrary-precision
inputs `(x, y)` (immediate, 1-limb, and multi-limb; reuse, bump, and marked OOM). -/
private theorem integerCombine_sameSign_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (inst : IntCombineAllInstalled sm n g)
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Int} {invert : UInt32} {restProg : Wasm.Program}
    (rel : R a b)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hRepL : IntWordRel t (UInt32.ofNat wL.value) x)
    (hRepR : IntWordRel t (UInt32.ofNat wR.value) y)
    (hLiveL : LiveIntBlock a.host.runtime.heap wL x)
    (hLiveR : LiveIntBlock a.host.runtime.heap wR y)
    (hCntL : (naturalLimbs (integerMagnitude x)).length ≤ 536870780)
    (hCntR : (naturalLimbs (integerMagnitude y)).length ≤ 536870780)
    (hInv : invert = 0 ∨ invert = 1)
    (hSame : integerSign x = if invert = 0 then integerSign y else 1 - integerSign y) :
    let res : Int := if invert = 0 then x + y else x - y
    let ls0 : Wasm.Locals :=
      { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
        locals := [.i32 1, .i32 1,
          .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude x)).length),
          .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude y)).length),
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
          .i32 (integerSign x), .i32 (integerSign x),
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] }
    IntOpOutcome n R view full g a b res
      (fun b' wOut => ∀ (Q : Wasm.Assertion Unit), Q (.Return b' [.i32 (UInt32.ofNat wOut.value)]) →
        Wasm.wp n (combineSameSignProg inst ++ restProg) Q b ls0)
      (Wasm.wp n (combineSameSignProg inst ++ restProg)
        (fun r => r = .Trap (setFrontierStore b g oomFrontierMark) "unreachable") b ls0) := by
  dsimp only
  set res : Int := if invert = 0 then x + y else x - y
  have ⟨hMagRes, hSignRes⟩ := sameSign_resultSign hInv hSame
  set mx := integerMagnitude x
  set my := integerMagnitude y
  set lx := (naturalLimbs mx).length
  set ly := (naturalLimbs my).length
  set count := max lx ly
  have hAddCanon := addLimbWords_padded_canonical mx my
  dsimp only at hAddCanon
  set sumRes := addLimbWords (paddedLimbWords mx count) (paddedLimbWords my count) 0
  have hCarryBit : sumRes.2 = 0 ∨ sumRes.2 = 1 := hAddCanon.1
  have hResCountEq : (naturalLimbs (mx + my)).length = count + sumRes.2.toNat := hAddCanon.2.1
  have hResLimbs : sumRes.1.map limbUInt64OfWords ++ (if sumRes.2 = 1 then [1] else []) = naturalLimbs (mx + my) := by
    rcases hCarryBit with h0 | h1
    · simpa [completedAddLimbWords, h0] using hAddCanon.2.2
    · simpa [completedAddLimbWords, h1, limbUInt64OfWords] using hAddCanon.2.2
  have hCountLeMax : count ≤ 536870780 := by omega
  have hResCountLt : (naturalLimbs (integerMagnitude res)).length < 536870908 := by
    rw [hMagRes, hResCountEq]
    rcases hCarryBit with h0 | h1
    · rw [h0, UInt32.toNat_zero]; omega
    · rw [h1, show (1 : UInt32).toNat = 1 from rfl]; omega
  have hResCountU32 : sumRes.2 + UInt32.ofNat count = UInt32.ofNat (naturalLimbs (integerMagnitude res)).length := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
      UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega), hMagRes, hResCountEq]
    rcases hCarryBit with h0 | h1
    · rw [h0, UInt32.toNat_zero]; omega
    · rw [h1, show (1 : UInt32).toNat = 1 from rfl]; omega
  let hAcc := inst.access
  have hCarryRun := sumCarryFrom_mag_runs inst.closed inst.sumCarrySame inst.sumCarryAdapted
    inst.sumCarryFound inst.decCore.magnitudeLowAt inst.decCore.magnitudeHighAt
    (count := count) (by simp [UInt32.size]; omega)
    (fun j hj => hAcc.magnitudeLow_runs inst.closed hMemRel
      (MagWordRel.ofInt hRepL) (by simp [UInt32.size]; omega) (idx := j) (tail := []))
    (fun j hj => hAcc.magnitudeHigh_runs inst.closed hMemRel
      (MagWordRel.ofInt hRepL) (by simp [UInt32.size]; omega) (idx := j) (tail := []))
    (fun j hj => hAcc.magnitudeLow_runs inst.closed hMemRel
      (MagWordRel.ofInt hRepR) (by simp [UInt32.size]; omega) (idx := j) (tail := []))
    (fun j hj => hAcc.magnitudeHigh_runs inst.closed hMemRel
      (MagWordRel.ofInt hRepR) (by simp [UInt32.size]; omega) (idx := j) (tail := [])) (tail := [])
  have hSamePrefix : ∀ (Q : Wasm.Assertion Unit),
      Wasm.wp n ([.iff 0 0
        [.localGet 0, .localGet 3, .const 0, .call inst.decCore.magnitudeLowIdx, .localSet 9,
         .localGet 0, .localGet 3, .const 0, .call inst.decCore.magnitudeHighIdx, .localSet 10,
         .localGet 1, .localGet 4, .const 0, .call inst.decCore.magnitudeLowIdx, .localSet 11,
         .localGet 1, .localGet 4, .const 0, .call inst.decCore.magnitudeHighIdx, .localSet 12,
         .localGet 15, .localGet 9, .localGet 10, .localGet 11, .localGet 12,
         .call inst.intSumIdx, .ret]
        [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker,
         .localGet 15, .localGet 8, .call inst.bigAllocIdx, .localSet 20,
         .localGet 0, .localGet 3, .localGet 1, .localGet 4, .localGet 20,
         .const 0, .localGet 7, .const 0, .call inst.writeSumIdx, .localSet 17,
         .localGet 17, .localGet 16, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
         .localGet 16,
         .iff 0 0
           [.localGet 7, .localGet 7, .add, .localSet 18,
            .localGet 18, .localGet 18, .add, .localSet 18,
            .localGet 18, .localGet 18, .add, .localSet 18,
            .localGet 20, .const (UInt32.ofNat headerBytes), .add, .localGet 18, .add, .const 1, .store32 0,
            .localGet 7, .localGet 7, .add, .localSet 18,
            .localGet 18, .localGet 18, .add, .localSet 18,
            .localGet 18, .localGet 18, .add, .localSet 18,
            .localGet 20, .const (UInt32.ofNat headerBytes), .add, .localGet 18, .add, .const 0, .store32 4]
           [],
         .localGet 20, .ret]] ++ restProg) Q b
        { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
          locals := [.i32 1, .i32 1, .i32 (UInt32.ofNat lx), .i32 (UInt32.ofNat ly),
            .i32 (UInt32.ofNat count), .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude res)).length),
            .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 (integerSign x), .i32 (integerSign x), .i32 (integerSign x),
            .i32 sumRes.2, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [.i32 (if UInt32.ofNat (naturalLimbs (integerMagnitude res)).length = 1 then 1 else 0)] } →
      Wasm.wp n (combineSameSignProg inst ++ restProg) Q b
        { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
          locals := [.i32 1, .i32 1, .i32 (UInt32.ofNat lx), .i32 (UInt32.ofNat ly),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 (integerSign x), .i32 (integerSign x),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } := by
    intro Q hCont
    simp only [combineSameSignProg, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (5 < 3) by decide, show 5 < 3 + 20 by decide, show 5 - 3 = 2 by decide,
      show ¬ (6 < 3) by decide, show 6 < 3 + 20 by decide, show 6 - 3 = 3 by decide,
      show ¬ (13 < 3) by decide, show 13 < 3 + 20 by decide, show 13 - 3 = 10 by decide,
      show ¬ (15 < 3) by decide, show 15 < 3 + 20 by decide, show 15 - 3 = 12 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    have hAfterMax :
        Wasm.wp n ([.localGet 0, .localGet 3, .localGet 1, .localGet 4, .const 0, .localGet 7, .const 0,
          .call inst.sumCarryIdx, .localSet 16, .localGet 7, .localGet 16, .add, .localSet 8,
          .localGet 8, .const 1, .eq,
          .iff 0 0
            [.localGet 0, .localGet 3, .const 0, .call inst.decCore.magnitudeLowIdx, .localSet 9,
             .localGet 0, .localGet 3, .const 0, .call inst.decCore.magnitudeHighIdx, .localSet 10,
             .localGet 1, .localGet 4, .const 0, .call inst.decCore.magnitudeLowIdx, .localSet 11,
             .localGet 1, .localGet 4, .const 0, .call inst.decCore.magnitudeHighIdx, .localSet 12,
             .localGet 15, .localGet 9, .localGet 10, .localGet 11, .localGet 12,
             .call inst.intSumIdx, .ret]
            [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker,
             .localGet 15, .localGet 8, .call inst.bigAllocIdx, .localSet 20,
             .localGet 0, .localGet 3, .localGet 1, .localGet 4, .localGet 20,
             .const 0, .localGet 7, .const 0, .call inst.writeSumIdx, .localSet 17,
             .localGet 17, .localGet 16, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
             .localGet 16,
             .iff 0 0
               [.localGet 7, .localGet 7, .add, .localSet 18,
                .localGet 18, .localGet 18, .add, .localSet 18,
                .localGet 18, .localGet 18, .add, .localSet 18,
                .localGet 20, .const (UInt32.ofNat headerBytes), .add, .localGet 18, .add, .const 1, .store32 0,
                .localGet 7, .localGet 7, .add, .localSet 18,
                .localGet 18, .localGet 18, .add, .localSet 18,
                .localGet 18, .localGet 18, .add, .localSet 18,
                .localGet 20, .const (UInt32.ofNat headerBytes), .add, .localGet 18, .add, .const 0, .store32 4]
               [],
             .localGet 20, .ret]] ++ restProg) Q b
          { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
            locals := [.i32 1, .i32 1, .i32 (UInt32.ofNat lx), .i32 (UInt32.ofNat ly),
              .i32 (UInt32.ofNat count), .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
              .i32 (integerSign x), .i32 (integerSign x), .i32 (integerSign x),
              .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
            values := [] } := by
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        List.length_cons, List.length_nil,
        show 0 < 3 by decide, show 1 < 3 by decide,
        show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
        show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
        show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hCarryRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_add_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
        show ¬ (8 < 3) by decide, show 8 < 3 + 20 by decide, show 8 - 3 = 5 by decide,
        show ¬ (16 < 3) by decide, show 16 < 3 + 20 by decide, show 16 - 3 = 13 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.nil_append]
      change Wasm.wp n (_ :: restProg) Q _
        { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
          locals := [.i32 1, .i32 1, .i32 (UInt32.ofNat lx), .i32 (UInt32.ofNat ly),
            .i32 (UInt32.ofNat count), .i32 (sumRes.2 + UInt32.ofNat count),
            .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 (integerSign x), .i32 (integerSign x), .i32 (integerSign x),
            .i32 sumRes.2, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [.i32 (if sumRes.2 + UInt32.ofNat count = 1 then 1 else 0)] }
      rw [hResCountU32]
      exact hCont
    by_cases hLtC : lx < ly
    · have hLtU : UInt32.ofNat lx < UInt32.ofNat ly := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
          UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
        exact hLtC
      rw [ite_eq_left hLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      have hMaxR : ly = count := by omega
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [Wasm.wp_localGet_cons]
      simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (6 < 3) by decide, show 6 < 3 + 20 by decide, show 6 - 3 = 3 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [Wasm.wp_localSet_cons]
      simp only [Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
      rw [Wasm.wp_nil]
      rw [← hMaxR] at hAfterMax
      simpa only [List.cons_append, List.nil_append] using hAfterMax
    · have hNotLtU : ¬ (UInt32.ofNat lx < UInt32.ofNat ly) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
          UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
        exact hLtC
      rw [ite_eq_right hNotLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hMaxL : lx = count := by omega
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [Wasm.wp_localGet_cons]
      simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (5 < 3) by decide, show 5 < 3 + 20 by decide, show 5 - 3 = 2 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [Wasm.wp_localSet_cons]
      simp only [Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
      rw [Wasm.wp_nil]
      rw [← hMaxL] at hAfterMax
      simpa only [List.cons_append, List.nil_append] using hAfterMax
  by_cases hOne : (naturalLimbs (integerMagnitude res)).length = 1
  · have hSumLt64 : mx + my < UInt64.size := by
      have := (oneLimb_lt_u64_and_words hOne).1; rwa [hMagRes] at this
    have hLx1 : lx = 1 := by
      have := naturalLimbs_length_pos mx; have := naturalLimbs_length_pos my; rw [hMagRes, hResCountEq] at hOne; omega
    have hLy1 : ly = 1 := by
      have := naturalLimbs_length_pos mx; have := naturalLimbs_length_pos my; rw [hMagRes, hResCountEq] at hOne; omega
    obtain ⟨_, hLxLo, hLxHi⟩ := oneLimb_lt_u64_and_words hLx1
    obtain ⟨_, hLyLo, hLyHi⟩ := oneLimb_lt_u64_and_words hLy1
    have hLLo0 := hAcc.magnitudeLimb_any_runs inst.closed (part := .low) hMemRel
      (MagWordRel.ofInt hRepL) (by decide : 0 < UInt32.size) (tail := [])
    have hLHi0 := hAcc.magnitudeLimb_any_runs inst.closed (part := .high) hMemRel
      (MagWordRel.ofInt hRepL) (by decide : 0 < UInt32.size) (tail := [])
    have hRLo0 := hAcc.magnitudeLimb_any_runs inst.closed (part := .low) hMemRel
      (MagWordRel.ofInt hRepR) (by decide : 0 < UInt32.size) (tail := [])
    have hRHi0 := hAcc.magnitudeLimb_any_runs inst.closed (part := .high) hMemRel
      (MagWordRel.ofInt hRepR) (by decide : 0 < UInt32.size) (tail := [])
    rw [hLxLo] at hLLo0; rw [hLxHi] at hLHi0; rw [hLyLo] at hRLo0; rw [hLyHi] at hRHi0
    have hOneArm : ∀ (Q : Wasm.Assertion Unit),
        Wasm.wp n [.call inst.intSumIdx, .ret]
          (fun cont => match cont with | .Fallthrough _ _ => False | .Break _ _ _ => False | other => Q other) b
          { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
            locals := [.i32 1, .i32 1, .i32 (UInt32.ofNat lx), .i32 (UInt32.ofNat ly),
              .i32 (UInt32.ofNat count), .i32 1,
              .i32 (UInt64.ofNat mx).toUInt32, .i32 ((UInt64.ofNat mx) >>> (32 : UInt64)).toUInt32,
              .i32 (UInt64.ofNat my).toUInt32, .i32 ((UInt64.ofNat my) >>> (32 : UInt64)).toUInt32,
              .i32 (integerSign x), .i32 (integerSign x), .i32 (integerSign x),
              .i32 sumRes.2, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
            values := [.i32 ((UInt64.ofNat my) >>> (32 : UInt64)).toUInt32,
              .i32 (UInt64.ofNat my).toUInt32,
              .i32 ((UInt64.ofNat mx) >>> (32 : UInt64)).toUInt32,
              .i32 (UInt64.ofNat mx).toUInt32,
              .i32 (integerSign x)] } →
        Wasm.wp n (combineSameSignProg inst ++ restProg) Q b
          { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
            locals := [.i32 1, .i32 1, .i32 (UInt32.ofNat lx), .i32 (UInt32.ofNat ly),
              .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
              .i32 (integerSign x), .i32 (integerSign x),
              .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
            values := [] } := by
      intro Q hTail
      refine hSamePrefix Q ?_
      rw [hOne, show UInt32.ofNat 1 = (1 : UInt32) from rfl, ite_eq_left rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        Wasm.Locals.get, Wasm.wp_const_cons, List.length_cons, List.length_nil,
        show 0 < 3 by decide, show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
        ↓reduceIte, List.getElem?_cons_zero]
      refine Wasm.wp_call_tw hLLo0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 0 < 3 by decide,
        show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
        show ¬ (9 < 3) by decide, show 9 < 3 + 20 by decide, show 9 - 3 = 6 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero]
      refine Wasm.wp_call_tw hLHi0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 3 by decide,
        show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
        show ¬ (10 < 3) by decide, show 10 < 3 + 20 by decide, show 10 - 3 = 7 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hRLo0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 3 by decide,
        show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
        show ¬ (11 < 3) by decide, show 11 < 3 + 20 by decide, show 11 - 3 = 8 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hRHi0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil,
        show ¬ (9 < 3) by decide, show 9 < 3 + 20 by decide, show 9 - 3 = 6 by decide,
        show ¬ (10 < 3) by decide, show 10 < 3 + 20 by decide, show 10 - 3 = 7 by decide,
        show ¬ (11 < 3) by decide, show 11 < 3 + 20 by decide, show 11 - 3 = 8 by decide,
        show ¬ (12 < 3) by decide, show 12 < 3 + 20 by decide, show 12 - 3 = 9 by decide,
        show ¬ (15 < 3) by decide, show 15 < 3 + 20 by decide, show 15 - 3 = 12 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp.conseq (Q := fun cont => match cont with | .Fallthrough _ _ => False | .Break _ _ _ => False | other => Q other) (fun c hc => by cases c <;> first | exact False.elim hc | exact hc) hTail
    by_cases hSmall : WordSize.bits32.isSmallInt res = true
    · have ⟨hLoS, hHiS⟩ := smallInt_bounds hSmall
      have hMagLt32 : mx + my < 4294967296 := by
        have hMagNat : integerMagnitude res = res.natAbs := rfl
        rw [← hMagRes, hMagNat]; omega
      have hSumLoEq : (UInt64.ofNat (mx + my)).toUInt32 = UInt32.ofNat (integerMagnitude res) := by
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hSumLt64, hMagRes,
          UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
          Nat.mod_eq_of_lt (by simp; omega)]
      have hSumHiEq : ((UInt64.ofNat (mx + my)) >>> (32 : UInt64)).toUInt32 = 0 := by
        apply UInt32.toNat_inj.mp
        simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hSumLt64,
          UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow, UInt32.toNat_zero]
        omega
      have hMkRun := makeInteger_immediate_runs inst.closed inst.oneLimbAt inst.makeIntAdapted
        inst.makeIntFound hSmall (b := b) (tail := [])
      rw [← hSumLoEq, ← hSumHiEq, hSignRes] at hMkRun
      have hIntSumRun := integerSum_of_makeInteger_runs inst.closed inst.makeIntAt inst.makeIntFound
        inst.intSumAdapted inst.intSumFound hSumLt64 hMkRun (tail := [])
      refine .immediate hSmall fun Q hQ => hOneArm Q ?_
      refine Wasm.wp_call_tw hIntSumRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simpa only [Wasm.wp_ret_cons] using hQ
    · have hBig : WordSize.bits32.isSmallInt res = false := by simpa using hSmall
      have hAl40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length) =
          headerBytes + naturalLimbBytes := by rw [hOne]; decide
      rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
          (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
          inst.memory32 (value := res) hResCountLt with
        ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, _, _, _, hAllocRun, hRel'⟩ |
        ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
      · rw [hAl40] at hAllocRun hAddrFit hAddrIn
        have hMakeRun := makeInteger_oneLimb_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hBig (by rw [hMagRes]; exact hSumLt64) hAllocRun
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
        rw [hMagRes, hSignRes] at hMakeRun
        have hIntSumRun := integerSum_of_makeInteger_runs inst.closed inst.makeIntAt inst.makeIntFound
          inst.intSumAdapted inst.intSumFound hSumLt64 hMakeRun (tail := [])
        refine .allocated hBig s' rest addr _ hHost hRel' fun Q hQ => hOneArm Q ?_
        refine Wasm.wp_call_tw hIntSumRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simpa only [Wasm.wp_ret_cons] using hQ
      · rw [hAl40] at hAllocOom
        have hMakeOom := makeInteger_oneLimb_oom_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hBig (by rw [hMagRes]; exact hSumLt64) hAllocOom (tail := [])
        rw [hMagRes, hSignRes] at hMakeOom
        have hIntSumOom := integerSum_oom_runs inst.closed inst.makeIntAt inst.intSumAdapted
          inst.intSumFound hSumLt64 hMakeOom (tail := [])
        refine .oom hBig hResCountLt ⟨hTakeNone, hNoRoomInner⟩ hFull hView (hOneArm _ ?_)
        exact wp_call_trap hIntSumOom rfl
  · -- Multi-limb same-sign sum (`resultCount ≥ 2`)
    have hGe2 : 2 ≤ (naturalLimbs (integerMagnitude res)).length := by
      have := naturalLimbs_length_pos (integerMagnitude res); omega
    have hBig : WordSize.bits32.isSmallInt res = false := multiLimb_not_smallInt hGe2
    have hNe1 : UInt32.ofNat (naturalLimbs (integerMagnitude res)).length ≠ 1 := by
      intro h; apply hOne
      have := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)] at this; exact this
    have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length) =
        headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length := by
      simp only [align8, headerBytes, naturalLimbBytes]; omega
    rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
        (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
        inst.memory32 (value := res) hResCountLt with
      ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, hLiveUnch, _, hAddrLoc, hAllocRun, hRel'⟩ |
      ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
    · rw [hAlEq] at hAllocRun hAddrFit hAddrIn hAddrLoc
      have hAddrToNat : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' addr.isLt
      have hBigRun := bigAllocate_int_runs inst.closed inst.oomAt inst.allocAt
        inst.bigAllocAdapted inst.bigAllocFound hResCountLt hAllocRun
        (by rw [hAddrToNat]; omega) (sign := integerSign x) (tail := [])
      set mHdr := writeIntHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.integer.code
        integerSignMagnitudeMarker (UInt32.ofNat (naturalLimbs (integerMagnitude res)).length) (integerSign x)
        (UInt32.ofNat (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length))
      have hCountLeRes : count ≤ (naturalLimbs (integerMagnitude res)).length := by rw [hMagRes, hResCountEq]; omega
      have hFrameL : ∀ (cur : Wasm.Store Unit),
          cur.mem.pages = b1.mem.pages →
          (∀ z, z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z →
            cur.mem.bytes z = mHdr.bytes z) →
          ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
          IntWordRel (memStateView cur.mem t.heapCursor t.released) (UInt32.ofNat wL.value) x := fun cur hPcur hOutCur =>
        liveIntBlock_frame_after_alloc hMemRel hRepL hLiveL hPages1 (by rw [hPcur]) (by rw [hPcur]; exact hCap1)
          hLiveUnch (hAddrLoc.imp id fun ⟨blk, hm, ha, hb⟩ => ⟨blk, hm, congrArg Word32.value ha, hb⟩) fun z hz => by
            have hL : naturalLimbBytes = 8 := rfl
            have hNotLimb : z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z := by
              rcases hz with h1 | h2; exact .inl (by omega); exact .inr (by rw [hL] at h2 ⊢; omega)
            rw [hOutCur z hNotLimb]
            exact writeIntHeader32_outside b1.mem (by rw [hAddrToNat]; omega)
              (by rw [hAddrToNat]; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega))
      have hFrameR : ∀ (cur : Wasm.Store Unit),
          cur.mem.pages = b1.mem.pages →
          (∀ z, z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z →
            cur.mem.bytes z = mHdr.bytes z) →
          ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
          IntWordRel (memStateView cur.mem t.heapCursor t.released) (UInt32.ofNat wR.value) y := fun cur hPcur hOutCur =>
        liveIntBlock_frame_after_alloc hMemRel hRepR hLiveR hPages1 (by rw [hPcur]) (by rw [hPcur]; exact hCap1)
          hLiveUnch (hAddrLoc.imp id fun ⟨blk, hm, ha, hb⟩ => ⟨blk, hm, congrArg Word32.value ha, hb⟩) fun z hz => by
            have hL : naturalLimbBytes = 8 := rfl
            have hNotLimb : z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z := by
              rcases hz with h1 | h2; exact .inl (by omega); exact .inr (by rw [hL] at h2 ⊢; omega)
            rw [hOutCur z hNotLimb]
            exact writeIntHeader32_outside b1.mem (by rw [hAddrToNat]; omega)
              (by rw [hAddrToNat]; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega))
      have hWriteRun := writeSumFrom_mag_runs inst.closed inst.writeSumSame inst.writeSumAdapted
        inst.writeSumFound inst.decCore.magnitudeLowAt inst.decCore.magnitudeHighAt
        (b := { b1 with mem := mHdr }) (count := count)
        (by omega) (by rw [hAddrToNat]; have hL : naturalLimbBytes = 8 := rfl; rw [hL] at hAddrFit ⊢; omega)
        (by simp only [mHdr, writeIntHeader32_pages]; rw [hAddrToNat]; have hL : naturalLimbBytes = 8 := rfl; rw [hL] at hAddrIn ⊢; omega)
        (fun j cur hj hPc hOc => by
          have hF := hFrameL cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat] using hOc)
          exact hAcc.magnitudeLow_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := []))
        (fun j cur hj hPc hOc => by
          have hF := hFrameL cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat] using hOc)
          exact hAcc.magnitudeHigh_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := []))
        (fun j cur hj hPc hOc => by
          have hF := hFrameR cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat] using hOc)
          exact hAcc.magnitudeLow_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := []))
        (fun j cur hj hPc hOc => by
          have hF := hFrameR cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat] using hOc)
          exact hAcc.magnitudeHigh_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := [])) (tail := [])
      refine .allocated hBig s' rest addr _ hHost hRel' fun Q hQ => hSamePrefix Q ?_
      rw [ite_eq_right hNe1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (8 < 3) by decide, show 8 < 3 + 20 by decide, show 8 - 3 = 5 by decide,
        show ¬ (15 < 3) by decide, show 15 < 3 + 20 by decide, show 15 - 3 = 12 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hBigRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil,
        show 0 < 3 by decide, show 1 < 3 by decide,
        show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
        show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
        show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
        show ¬ (20 < 3) by decide, show 20 < 3 + 20 by decide, show 20 - 3 = 17 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hWriteRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (16 < 3) by decide, show 16 < 3 + 20 by decide, show 16 - 3 = 13 by decide,
        show ¬ (17 < 3) by decide, show 17 < 3 + 20 by decide, show 17 - 3 = 14 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      have hSR : (addLimbWords (paddedLimbWords mx count) (paddedLimbWords my count) 0).2 = sumRes.2 := rfl
      rw [hSR, ite_eq_left rfl, ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (16 < 3) by decide, show 16 < 3 + 20 by decide, show 16 - 3 = 13 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rcases hCarryBit with hC0 | hC1
      · rw [hC0]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
        have hLimbsEq : sumRes.1.map limbUInt64OfWords = naturalLimbs (integerMagnitude res) := by
          rw [hMagRes]; simpa [hC0] using hResLimbs
        have hSR1 : (addLimbWords (paddedLimbWords (integerMagnitude x) count)
            (paddedLimbWords (integerMagnitude y) count) 0).1 = sumRes.1 := rfl
        have hFinalMem : writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords) =
            writeIntegerBytes b1.mem (UInt32.ofNat addr.value) res := by
          rw [hLimbsEq]
          have hEq := writeLimbs32_writeIntHeader32_eq_writeIntegerBytes b1.mem (UInt32.ofNat addr.value)
            res (by rw [hAddrToNat, hAlEq]; exact Nat.le_of_lt hAddrFit)
          rw [hSignRes] at hEq
          simpa only [mHdr, hAlEq] using hEq
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_ret_cons, List.length_cons, List.length_nil,
          show ¬ (20 < 3) by decide, show 20 < 3 + 20 by decide, show 20 - 3 = 17 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, hSR1, hFinalMem]
        exact hQ
      · rw [hC1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        have hB : headerBytes = 32 := rfl
        have hL : naturalLimbBytes = 8 := rfl
        have hU : UInt32.size = 4294967296 := rfl
        have hSR1 : (addLimbWords (paddedLimbWords (integerMagnitude x) count)
            (paddedLimbWords (integerMagnitude y) count) 0).1 = sumRes.1 := rfl
        have hScale8 :
            ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) +
            ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) =
            UInt32.ofNat (naturalLimbBytes * count) := by
          apply UInt32.toNat_inj.mp; rw [hL]
          simp only [UInt32.toNat_add,
            UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : count < UInt32.size),
            UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 8 * count < UInt32.size)]; omega
        have hAddrEq : UInt32.ofNat (naturalLimbBytes * count) +
            (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
            UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count) := by ac_rfl
        have hAddrC : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
            UInt32.ofNat (naturalLimbBytes * count)).toNat = addr.value + headerBytes + naturalLimbBytes * count := by
          rw [UInt32.toNat_add, UInt32.toNat_add, hAddrToNat,
            UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega),
            UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
          rw [hB, hL] at hAddrFit ⊢
          rw [hMagRes, hResCountEq, hC1, show (1 : UInt32).toNat = 1 from rfl] at hAddrFit
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hIn0 : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
            UInt32.ofNat (naturalLimbBytes * count)).toNat + (0 : UInt32).toNat + 4 >
            (writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).pages * 65536) := by
          rw [hAddrC, writeLimbs32_pages]; simp only [mHdr, writeIntHeader32_pages, UInt32.toNat_zero]
          rw [hMagRes, hResCountEq, hC1, show (1 : UInt32).toNat = 1 from rfl] at hAddrIn
          simp only [wasmPageBytes, headerBytes, naturalLimbBytes] at hAddrIn ⊢; omega
        have hIn4 : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
            UInt32.ofNat (naturalLimbBytes * count)).toNat + (4 : UInt32).toNat + 4 >
            ((writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).write32
              (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count)) 1).pages * 65536) := by
          rw [hAddrC]; simp only [Wasm.Mem.write32, writeLimbs32_pages, mHdr, writeIntHeader32_pages, UInt32.reduceToNat]
          have hP : wasmPageBytes = 65536 := rfl
          have hLim : addr.value + 32 + 8 * (count + 1) ≤ b1.mem.pages * 65536 := by
            rw [hMagRes, hResCountEq, hC1, show (1 : UInt32).toNat = 1 from rfl, hB, hL, hP] at hAddrIn; clear * - hAddrIn; omega
          rw [hB, hL]; clear * - hLim; omega
        have hSumLen : (sumRes.1.map limbUInt64OfWords).length = count := by
          rw [List.length_map]
          have := (addLimbWords_value (paddedLimbWords mx count) (paddedLimbWords my count) 0 (by simp) (.inl rfl)).1
          simpa [sumRes] using this
        have hFinalMem :
            ((writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).write32
              (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count)) 1).write32
              (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count) + 4) 0 =
            writeIntegerBytes b1.mem (UInt32.ofNat addr.value) res := by
          have hApp : writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (naturalLimbs (integerMagnitude res)) =
              ((writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count)) 1).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count) + 4) 0 := by
            rw [hMagRes, ← hResLimbs, ite_eq_left hC1, writeLimbs32_append, Nat.zero_add, hSumLen]; rfl
          rw [← hApp]
          have hEq := writeLimbs32_writeIntHeader32_eq_writeIntegerBytes b1.mem (UInt32.ofNat addr.value)
            res (by rw [hAddrToNat, hAlEq]; exact Nat.le_of_lt hAddrFit)
          rw [hSignRes] at hEq
          simpa only [mHdr, hAlEq] using hEq
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
          Wasm.Locals.set?, Wasm.wp_store32_cons, Wasm.wp_nil, Wasm.wp_ret_cons,
          List.length_cons, List.length_nil,
          show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
          show ¬ (18 < 3) by decide, show 18 < 3 + 20 by decide, show 18 - 3 = 15 by decide,
          show ¬ (20 < 3) by decide, show 20 < 3 + 20 by decide, show 20 - 3 = 17 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hSR1, hScale8, hAddrEq, ite_eq_right hIn0, ite_eq_right hIn4, UInt32.add_zero, hFinalMem]
        exact hQ
    · rw [hAlEq] at hAllocOom
      have hBigOom := bigAllocate_oom_alloc_runs inst.closed inst.oomAt inst.allocAt
        inst.bigAllocAdapted inst.bigAllocFound hResCountLt hAllocOom
        (k := ObjectKind.integer.code) (mk := integerSignMagnitudeMarker) (sg := integerSign x) (tail := [])
      refine .oom hBig hResCountLt ⟨hTakeNone, hNoRoomInner⟩ hFull hView (hSamePrefix _ ?_)
      rw [ite_eq_right hNe1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (8 < 3) by decide, show 8 < 3 + 20 by decide, show 8 - 3 = 5 by decide,
        show ¬ (15 < 3) by decide, show 15 < 3 + 20 by decide, show 15 - 3 = 12 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      exact wp_call_trap hBigOom rfl

set_option maxRecDepth 4096 in
/-- Helper: executing the opposite-sign continuation of `integerCombineFunction` for arbitrary-precision
inputs `(x, y)` (zero result, 1-limb diff, and multi-limb diff; reuse, bump, and marked OOM). -/
private theorem integerCombine_oppSign_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (inst : IntCombineAllInstalled sm n g)
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Int} {invert : UInt32} {restProg : Wasm.Program}
    (rel : R a b)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hRepL : IntWordRel t (UInt32.ofNat wL.value) x)
    (hRepR : IntWordRel t (UInt32.ofNat wR.value) y)
    (hLiveL : LiveIntBlock a.host.runtime.heap wL x)
    (hLiveR : LiveIntBlock a.host.runtime.heap wR y)
    (hCntL : (naturalLimbs (integerMagnitude x)).length ≤ 536870780)
    (hCntR : (naturalLimbs (integerMagnitude y)).length ≤ 536870780)
    (hInv : invert = 0 ∨ invert = 1)
    (hOpp : integerSign x ≠ if invert = 0 then integerSign y else 1 - integerSign y) :
    let res : Int := if invert = 0 then x + y else x - y
    let rs : UInt32 := if invert = 0 then integerSign y else 1 - integerSign y
    let ls0 : Wasm.Locals :=
      { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
        locals := [.i32 1, .i32 1,
          .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude x)).length),
          .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude y)).length),
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
          .i32 (integerSign x), .i32 rs,
          .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] }
    IntOpOutcome n R view full g a b res
      (fun b' wOut => ∀ (Q : Wasm.Assertion Unit), Q (.Return b' [.i32 (UInt32.ofNat wOut.value)]) →
        Wasm.wp n (combineOppSignProg inst ++ restProg) Q b ls0)
      (Wasm.wp n (combineOppSignProg inst ++ restProg)
        (fun r => r = .Trap (setFrontierStore b g oomFrontierMark) "unreachable") b ls0) := by
  dsimp only
  set res : Int := if invert = 0 then x + y else x - y
  set rs : UInt32 := if invert = 0 then integerSign y else 1 - integerSign y
  set mx := integerMagnitude x
  set my := integerMagnitude y
  have hCases := (integerCombine_sign_cases x y invert hInv).2 hOpp
  let hAcc := inst.access
  have hCmpRun := terminatesWith_compare inst.decCore.toCompareCoreInstalled hMemRel
    (MagWordRel.ofInt hRepL) (MagWordRel.ofInt hRepR) (env := {}) (tail := [])
  by_cases hEq : mx = my
  · have hRes0 : res = 0 := hCases.1 hEq
    have hCmp0 : cmpCode (integerMagnitude x) (integerMagnitude y) = 0 := by
      change cmpCode mx my = 0; simp [cmpCode, hEq]
    have hSmall0 : WordSize.bits32.isSmallInt res = true := by rw [hRes0]; rfl
    have hMk0 := makeInteger_immediate_runs inst.closed inst.oneLimbAt inst.makeIntAdapted
      inst.makeIntFound hSmall0 (b := b) (tail := [])
    have hMag0 : integerMagnitude res = 0 := by rw [hRes0]; rfl
    have hSign0 : integerSign res = 0 := by rw [hRes0]; rfl
    rw [hMag0, hSign0] at hMk0
    refine .immediate hSmall0 fun Q hQ => ?_
    simp only [combineOppSignProg, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hCmpRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
      show ¬ (19 < 3) by decide, show 19 < 3 + 20 by decide, show 19 - 3 = 16 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
      hCmp0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
    refine Wasm.wp_call_tw hMk0 ?_
    rintro _ _ ⟨rfl, rfl⟩
    simpa only [Wasm.wp_ret_cons] using hQ
  · -- Unified ordered difference (`small < big`, either `mx < my` or `my < mx`)!
    have hOrdered : ∃ (wM wS : Word32) (bigM smallM : Int),
        integerMagnitude smallM < integerMagnitude bigM ∧
        integerMagnitude res = integerMagnitude bigM - integerMagnitude smallM ∧
        IntWordRel t (UInt32.ofNat wM.value) bigM ∧
        IntWordRel t (UInt32.ofNat wS.value) smallM ∧
        LiveIntBlock a.host.runtime.heap wM bigM ∧
        LiveIntBlock a.host.runtime.heap wS smallM ∧
        (naturalLimbs (integerMagnitude bigM)).length ≤ 536870780 ∧
        (∀ (Q : Wasm.Assertion Unit),
          Wasm.wp n [
            .localGet 21, .localGet 3, .localGet 22, .localGet 4,
            .const 0, .localGet 7, .const 0, .const 0, .call inst.diffScanIdx, .localSet 8,
            .localGet 8, .const 1, .eq,
            .iff 0 0
              [.localGet 15,
               .localGet 21, .localGet 3, .localGet 22, .localGet 4, .call inst.diffLowIdx,
               .localGet 21, .localGet 3, .localGet 22, .localGet 4, .call inst.diffHighIdx,
               .call inst.makeIntIdx, .ret]
              [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker,
               .localGet 15, .localGet 8, .call inst.bigAllocIdx, .localSet 20,
               .localGet 21, .localGet 3, .localGet 22, .localGet 4, .localGet 20,
               .const 0, .localGet 7, .localGet 8, .const 0, .call inst.writeDiffIdx,
               .localGet 20, .ret]]
            (fun cont => match cont with | .Fallthrough _ _ => False | .Break _ _ _ => False | other => Q other) b
            { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
              locals := [.i32 1, .i32 1,
                .i32 (UInt32.ofNat (naturalLimbs mx).length),
                .i32 (UInt32.ofNat (naturalLimbs my).length),
                .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude bigM)).length),
                .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
                .i32 (integerSign x), .i32 rs, .i32 (integerSign res),
                .i32 0, .i32 0, .i32 0, .i32 (cmpCode mx my), .i32 0,
                .i32 (UInt32.ofNat wM.value), .i32 (UInt32.ofNat wS.value)],
              values := [] } →
          Wasm.wp n (combineOppSignProg inst ++ restProg) Q b
            { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
              locals := [.i32 1, .i32 1,
                .i32 (UInt32.ofNat (naturalLimbs mx).length),
                .i32 (UInt32.ofNat (naturalLimbs my).length),
                .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
                .i32 (integerSign x), .i32 rs,
                .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
              values := [] }) := by
      by_cases hLt : mx < my
      · have hCmp1 : cmpCode (integerMagnitude x) (integerMagnitude y) = 1 := by
          change cmpCode mx my = 1; simp [cmpCode, hEq, hLt]
        have ⟨hMagD, hSignD⟩ := hCases.2.1 hLt
        refine ⟨wR, wL, y, x, hLt, hMagD, hRepR, hRepL, hLiveR, hLiveL, hCntR, fun Q hCont => ?_⟩
        simp only [combineOppSignProg, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hCmpRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show ¬ (19 < 3) by decide, show 19 < 3 + 20 by decide, show 19 - 3 = 16 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hCmp1]
        rw [ite_eq_right (by decide : (1 : UInt32) ≠ 0)]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show ¬ (19 < 3) by decide, show 19 < 3 + 20 by decide, show 19 - 3 = 16 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          List.length_cons, List.length_nil,
          show 0 < 3 by decide, show 1 < 3 by decide,
          show ¬ (6 < 3) by decide, show 6 < 3 + 20 by decide, show 6 - 3 = 3 by decide,
          show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
          show ¬ (14 < 3) by decide, show 14 < 3 + 20 by decide, show 14 - 3 = 11 by decide,
          show ¬ (15 < 3) by decide, show 15 < 3 + 20 by decide, show 15 - 3 = 12 by decide,
          show ¬ (21 < 3) by decide, show 21 < 3 + 20 by decide, show 21 - 3 = 18 by decide,
          show ¬ (22 < 3) by decide, show 22 < 3 + 20 by decide, show 22 - 3 = 19 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        rw [Wasm.wp_nil]
        refine Wasm.wp.conseq (Q := fun cont => match cont with | .Fallthrough _ _ => False | .Break _ _ _ => False | other => Q other) (fun c hc => by cases c <;> first | exact False.elim hc | exact hc) ?_
        have hCmp1' : cmpCode mx my = 1 := hCmp1
        rw [hSignD, hCmp1'] at hCont
        simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
          show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
          show ¬ (21 < 3) by decide, show 21 < 3 + 20 by decide, show 21 - 3 = 18 by decide,
          show ¬ (22 < 3) by decide, show 22 < 3 + 20 by decide, show 22 - 3 = 19 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ] using hCont
      · have hGt : my < mx := by omega
        have hCmp2 : cmpCode (integerMagnitude x) (integerMagnitude y) = 2 := by
          change cmpCode mx my = 2; simp [cmpCode, hEq, hLt]
        have ⟨hMagD, hSignD⟩ := hCases.2.2 hGt
        refine ⟨wL, wR, x, y, hGt, hMagD, hRepL, hRepR, hLiveL, hLiveR, hCntL, fun Q hCont => ?_⟩
        simp only [combineOppSignProg, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, List.length_cons, List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hCmpRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show ¬ (19 < 3) by decide, show 19 < 3 + 20 by decide, show 19 - 3 = 16 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hCmp2]
        rw [ite_eq_right (by decide : (2 : UInt32) ≠ 0)]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show ¬ (19 < 3) by decide, show 19 < 3 + 20 by decide, show 19 - 3 = 16 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        rw [ite_eq_right (by decide : (2 : UInt32) ≠ 1)]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          List.length_cons, List.length_nil,
          show 0 < 3 by decide, show 1 < 3 by decide,
          show ¬ (5 < 3) by decide, show 5 < 3 + 20 by decide, show 5 - 3 = 2 by decide,
          show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
          show ¬ (13 < 3) by decide, show 13 < 3 + 20 by decide, show 13 - 3 = 10 by decide,
          show ¬ (15 < 3) by decide, show 15 < 3 + 20 by decide, show 15 - 3 = 12 by decide,
          show ¬ (21 < 3) by decide, show 21 < 3 + 20 by decide, show 21 - 3 = 18 by decide,
          show ¬ (22 < 3) by decide, show 22 < 3 + 20 by decide, show 22 - 3 = 19 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        rw [Wasm.wp_nil]
        refine Wasm.wp.conseq (Q := fun cont => match cont with | .Fallthrough _ _ => False | .Break _ _ _ => False | other => Q other) (fun c hc => by cases c <;> first | exact False.elim hc | exact hc) ?_
        have hCmp2' : cmpCode mx my = 2 := hCmp2
        rw [hSignD, hCmp2'] at hCont
        simpa only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
          show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
          show ¬ (21 < 3) by decide, show 21 < 3 + 20 by decide, show 21 - 3 = 18 by decide,
          show ¬ (22 < 3) by decide, show 22 < 3 + 20 by decide, show 22 - 3 = 19 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ] using hCont
    obtain ⟨wM, wS, bigM, smallM, hMLt, hMagD, hRepM, hRepS, hLiveM, hLiveS, hCntM, hToDiff⟩ := hOrdered
    set mb := integerMagnitude bigM
    set ms := integerMagnitude smallM
    have hScanRun := differenceScanFrom_mag_runs inst.closed inst.diffScanSame inst.diffScanAdapted
      inst.diffScanFound inst.decCore.magnitudeLowAt inst.decCore.magnitudeHighAt hMLt (by omega)
      (fun j hj => hAcc.magnitudeLow_runs inst.closed hMemRel
        (MagWordRel.ofInt hRepM) (by simp [UInt32.size]; omega) (idx := j) (tail := []))
      (fun j hj => hAcc.magnitudeHigh_runs inst.closed hMemRel
        (MagWordRel.ofInt hRepM) (by simp [UInt32.size]; omega) (idx := j) (tail := []))
      (fun j hj => hAcc.magnitudeLow_runs inst.closed hMemRel
        (MagWordRel.ofInt hRepS) (by simp [UInt32.size]; omega) (idx := j) (tail := []))
      (fun j hj => hAcc.magnitudeHigh_runs inst.closed hMemRel
        (MagWordRel.ofInt hRepS) (by simp [UInt32.size]; omega) (idx := j) (tail := [])) (tail := [])
    rw [← hMagD] at hScanRun
    have hSubCanon := subLimbWords_padded_canonical hMLt
    dsimp only at hSubCanon
    have hResCountLe : (naturalLimbs (integerMagnitude res)).length ≤ (naturalLimbs mb).length := by
      rw [hMagD, ← hSubCanon.2.2.1]; exact hSubCanon.2.2.2.2.1
    have hResCountLt : (naturalLimbs (integerMagnitude res)).length < 536870908 := by omega
    have hAfterScan : ∀ (Q : Wasm.Assertion Unit),
        Wasm.wp n [.iff 0 0
          [.localGet 15,
           .localGet 21, .localGet 3, .localGet 22, .localGet 4, .call inst.diffLowIdx,
           .localGet 21, .localGet 3, .localGet 22, .localGet 4, .call inst.diffHighIdx,
           .call inst.makeIntIdx, .ret]
          [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker,
           .localGet 15, .localGet 8, .call inst.bigAllocIdx, .localSet 20,
           .localGet 21, .localGet 3, .localGet 22, .localGet 4, .localGet 20,
           .const 0, .localGet 7, .localGet 8, .const 0, .call inst.writeDiffIdx,
           .localGet 20, .ret]]
          (fun cont => match cont with | .Fallthrough _ _ => False | .Break _ _ _ => False | other => Q other) b
          { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
            locals := [.i32 1, .i32 1,
              .i32 (UInt32.ofNat (naturalLimbs mx).length),
              .i32 (UInt32.ofNat (naturalLimbs my).length),
              .i32 (UInt32.ofNat (naturalLimbs mb).length),
              .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude res)).length),
              .i32 0, .i32 0, .i32 0, .i32 0,
              .i32 (integerSign x), .i32 rs, .i32 (integerSign res),
              .i32 0, .i32 0, .i32 0, .i32 (cmpCode mx my), .i32 0,
              .i32 (UInt32.ofNat wM.value), .i32 (UInt32.ofNat wS.value)],
            values := [.i32 (if UInt32.ofNat (naturalLimbs (integerMagnitude res)).length = 1 then 1 else 0)] } →
        Wasm.wp n (combineOppSignProg inst ++ restProg) Q b
          { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
            locals := [.i32 1, .i32 1,
              .i32 (UInt32.ofNat (naturalLimbs mx).length),
              .i32 (UInt32.ofNat (naturalLimbs my).length),
              .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
              .i32 (integerSign x), .i32 rs,
              .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
            values := [] } := by
      intro Q hCont
      refine hToDiff Q ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        List.length_cons, List.length_nil,
        show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
        show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
        show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
        show ¬ (21 < 3) by decide, show 21 < 3 + 20 by decide, show 21 - 3 = 18 by decide,
        show ¬ (22 < 3) by decide, show 22 < 3 + 20 by decide, show 22 - 3 = 19 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hScanRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (8 < 3) by decide, show 8 < 3 + 20 by decide, show 8 - 3 = 5 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      exact hCont
    by_cases hOne : (naturalLimbs (integerMagnitude res)).length = 1
    · have hDiffLt64 : mb - ms < UInt64.size := by
        have := (oneLimb_lt_u64_and_words hOne).1; rwa [hMagD] at this
      have hMbPos := naturalLimbs_length_pos mb
      have hMsPos := naturalLimbs_length_pos ms
      obtain ⟨l0, hl0⟩ : ∃ l0, (naturalLimbs mb)[0]? = some l0 :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨r0, hr0⟩ : ∃ r0, (naturalLimbs ms)[0]? = some r0 :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hDiffExact := difference_limb0_exact hl0 hr0 (Nat.le_of_lt hMLt) hDiffLt64
      dsimp only at hDiffExact
      have hDLoRun := terminatesWith_differenceLow inst.decCore.toCompareCoreInstalled
        inst.diffLowAdapted (notImport_of_closed inst.closed _)
        (found_of_closed inst.closed inst.diffLowFound) hMemRel
        (MagWordRel.ofInt hRepM) (MagWordRel.ofInt hRepS) hl0 hr0 (env := {})
        (tail := [.i32 (integerSign res)])
      have hDHiRun := terminatesWith_differenceHigh inst.decCore.toCompareCoreInstalled
        inst.diffHighAdapted (notImport_of_closed inst.closed _)
        (found_of_closed inst.closed inst.diffHighFound) hMemRel
        (MagWordRel.ofInt hRepM) (MagWordRel.ofInt hRepS) hl0 hr0 (env := {})
        (tail := [.i32 (limbLow l0 - limbLow r0), .i32 (integerSign res)])
      dsimp only at hDHiRun
      rw [hDiffExact.1] at hDLoRun hDHiRun
      rw [hDiffExact.2] at hDHiRun
      have hOneDiffArm : ∀ (Q : Wasm.Assertion Unit),
          Wasm.wp n [.call inst.makeIntIdx, .ret]
            (fun cont => match cont with | .Fallthrough _ _ => False | .Break _ _ _ => False | other => Q other) b
            { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
              locals := [.i32 1, .i32 1,
                .i32 (UInt32.ofNat (naturalLimbs mx).length),
                .i32 (UInt32.ofNat (naturalLimbs my).length),
                .i32 (UInt32.ofNat (naturalLimbs mb).length),
                .i32 1,
                .i32 0, .i32 0, .i32 0, .i32 0,
                .i32 (integerSign x), .i32 rs, .i32 (integerSign res),
                .i32 0, .i32 0, .i32 0, .i32 (cmpCode mx my), .i32 0,
                .i32 (UInt32.ofNat wM.value), .i32 (UInt32.ofNat wS.value)],
              values := [.i32 ((UInt64.ofNat (integerMagnitude res)) >>> (32 : UInt64)).toUInt32,
                .i32 (UInt64.ofNat (integerMagnitude res)).toUInt32,
                .i32 (integerSign res)] } →
          Wasm.wp n (combineOppSignProg inst ++ restProg) Q b
            { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
              locals := [.i32 1, .i32 1,
                .i32 (UInt32.ofNat (naturalLimbs mx).length),
                .i32 (UInt32.ofNat (naturalLimbs my).length),
                .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
                .i32 (integerSign x), .i32 rs,
                .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
              values := [] } := by
        intro Q hTail
        refine hAfterScan Q ?_
        rw [hOne, show UInt32.ofNat 1 = (1 : UInt32) from rfl, ite_eq_left rfl]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
          show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
          show ¬ (15 < 3) by decide, show 15 < 3 + 20 by decide, show 15 - 3 = 12 by decide,
          show ¬ (21 < 3) by decide, show 21 < 3 + 20 by decide, show 21 - 3 = 18 by decide,
          show ¬ (22 < 3) by decide, show 22 < 3 + 20 by decide, show 22 - 3 = 19 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hDLoRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
          show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
          show ¬ (21 < 3) by decide, show 21 < 3 + 20 by decide, show 21 - 3 = 18 by decide,
          show ¬ (22 < 3) by decide, show 22 < 3 + 20 by decide, show 22 - 3 = 19 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hDHiRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        rw [← hMagD]
        exact Wasm.wp.conseq (fun c hc => by cases c with | Fallthrough _ _ => exact hc.elim | Break _ _ _ => exact hc.elim | _ => exact hc) hTail
      by_cases hSmall : WordSize.bits32.isSmallInt res = true
      · have ⟨hLoS, hHiS⟩ := smallInt_bounds hSmall
        have hMagLt32 : integerMagnitude res < 4294967296 := by
          have hMagNat : integerMagnitude res = res.natAbs := rfl
          rw [hMagNat]; omega
        have hResLt64 : integerMagnitude res < UInt64.size := by rw [hMagD]; exact hDiffLt64
        have hLoEq : (UInt64.ofNat (integerMagnitude res)).toUInt32 = UInt32.ofNat (integerMagnitude res) := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hResLt64,
            UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
            Nat.mod_eq_of_lt (by simp; omega)]
        have hHiEq : ((UInt64.ofNat (integerMagnitude res)) >>> (32 : UInt64)).toUInt32 = 0 := by
          apply UInt32.toNat_inj.mp
          simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hResLt64,
            UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow, UInt32.toNat_zero]
          omega
        have hMkRun := makeInteger_immediate_runs inst.closed inst.oneLimbAt inst.makeIntAdapted
          inst.makeIntFound hSmall (b := b) (tail := [])
        rw [← hLoEq, ← hHiEq] at hMkRun
        refine .immediate hSmall fun Q hQ => hOneDiffArm Q ?_
        refine Wasm.wp_call_tw hMkRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simpa only [Wasm.wp_ret_cons] using hQ
      · have hBig : WordSize.bits32.isSmallInt res = false := by simpa using hSmall
        have hAl40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length) =
            headerBytes + naturalLimbBytes := by rw [hOne]; decide
        rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
            (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
            inst.memory32 (value := res) hResCountLt with
          ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, _, _, _, hAllocRun, hRel'⟩ |
          ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
        · rw [hAl40] at hAllocRun hAddrFit hAddrIn
          have hMakeRun := makeInteger_oneLimb_runs inst.closed inst.oneLimbAt inst.allocAt
            inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
            hBig (by rw [hMagD]; exact hDiffLt64) hAllocRun
            (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
            (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
          refine .allocated hBig s' rest addr _ hHost hRel' fun Q hQ => hOneDiffArm Q ?_
          refine Wasm.wp_call_tw hMakeRun ?_
          rintro _ _ ⟨rfl, rfl⟩
          simpa only [Wasm.wp_ret_cons] using hQ
        · rw [hAl40] at hAllocOom
          have hMakeOom := makeInteger_oneLimb_oom_runs inst.closed inst.oneLimbAt inst.allocAt
            inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
            hBig (by rw [hMagD]; exact hDiffLt64) hAllocOom (tail := [])
          refine .oom hBig hResCountLt ⟨hTakeNone, hNoRoomInner⟩ hFull hView (hOneDiffArm _ ?_)
          exact wp_call_trap hMakeOom rfl
    · -- Multi-limb opposite-sign difference (`resultCount ≥ 2`)
      have hGe2 : 2 ≤ (naturalLimbs (integerMagnitude res)).length := by
        have := naturalLimbs_length_pos (integerMagnitude res); omega
      have hBig : WordSize.bits32.isSmallInt res = false := multiLimb_not_smallInt hGe2
      have hNe1 : UInt32.ofNat (naturalLimbs (integerMagnitude res)).length ≠ 1 := by
        intro h; apply hOne
        have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)] at this; exact this
      have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length) =
          headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length := by
        simp only [align8, headerBytes, naturalLimbBytes]; omega
      rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
          (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
          inst.memory32 (value := res) hResCountLt with
        ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, hLiveUnch, _, hAddrLoc, hAllocRun, hRel'⟩ |
        ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
      · rw [hAlEq] at hAllocRun hAddrFit hAddrIn hAddrLoc
        have hAddrToNat : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' addr.isLt
        have hBigRun := bigAllocate_int_runs inst.closed inst.oomAt inst.allocAt
          inst.bigAllocAdapted inst.bigAllocFound hResCountLt hAllocRun
          (by rw [hAddrToNat]; omega) (sign := integerSign res) (tail := [])
        set mHdr := writeIntHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.integer.code
          integerSignMagnitudeMarker (UInt32.ofNat (naturalLimbs (integerMagnitude res)).length) (integerSign res)
          (UInt32.ofNat (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length))
        have hFrameM : ∀ (cur : Wasm.Store Unit),
            cur.mem.pages = b1.mem.pages →
            (∀ z, z < addr.value + headerBytes ∨
              addr.value + headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length ≤ z →
              cur.mem.bytes z = mHdr.bytes z) →
            ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
            IntWordRel (memStateView cur.mem t.heapCursor t.released) (UInt32.ofNat wM.value) bigM := fun cur hPcur hOutCur =>
          liveIntBlock_frame_after_alloc hMemRel hRepM hLiveM hPages1 (by rw [hPcur]) (by rw [hPcur]; exact hCap1)
            hLiveUnch (hAddrLoc.imp id fun ⟨blk, hm, ha, hb⟩ => ⟨blk, hm, congrArg Word32.value ha, hb⟩) fun z hz => by
              have hNotLimb : z < addr.value + headerBytes ∨
                  addr.value + headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length ≤ z := by
                rcases hz with h1 | h2; exact .inl (by omega); exact .inr (by omega)
              rw [hOutCur z hNotLimb]
              exact writeIntHeader32_outside b1.mem (by rw [hAddrToNat]; omega)
                (by rw [hAddrToNat]; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega))
        have hFrameS : ∀ (cur : Wasm.Store Unit),
            cur.mem.pages = b1.mem.pages →
            (∀ z, z < addr.value + headerBytes ∨
              addr.value + headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length ≤ z →
              cur.mem.bytes z = mHdr.bytes z) →
            ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
            IntWordRel (memStateView cur.mem t.heapCursor t.released) (UInt32.ofNat wS.value) smallM := fun cur hPcur hOutCur =>
          liveIntBlock_frame_after_alloc hMemRel hRepS hLiveS hPages1 (by rw [hPcur]) (by rw [hPcur]; exact hCap1)
            hLiveUnch (hAddrLoc.imp id fun ⟨blk, hm, ha, hb⟩ => ⟨blk, hm, congrArg Word32.value ha, hb⟩) fun z hz => by
              have hNotLimb : z < addr.value + headerBytes ∨
                  addr.value + headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude res)).length ≤ z := by
                rcases hz with h1 | h2; exact .inl (by omega); exact .inr (by omega)
              rw [hOutCur z hNotLimb]
              exact writeIntHeader32_outside b1.mem (by rw [hAddrToNat]; omega)
                (by rw [hAddrToNat]; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega))
        have hWriteDiffRun := writeDifferenceFrom_mag_runs inst.closed inst.writeDiffSame inst.writeDiffAdapted
          inst.writeDiffFound inst.decCore.magnitudeLowAt inst.decCore.magnitudeHighAt
          (b := { b1 with mem := mHdr }) hMLt (by omega)
          (by rw [hAddrToNat, ← hMagD]; omega)
          (by simp only [mHdr, writeIntHeader32_pages]; rw [hAddrToNat, ← hMagD]; omega)
          (fun j cur hj hPc hOc => by
            have hF := hFrameM cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat, ← hMagD] using hOc)
            exact hAcc.magnitudeLow_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
              (by simp [UInt32.size]; omega) (idx := j) (tail := []))
          (fun j cur hj hPc hOc => by
            have hF := hFrameM cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat, ← hMagD] using hOc)
            exact hAcc.magnitudeHigh_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
              (by simp [UInt32.size]; omega) (idx := j) (tail := []))
          (fun j cur hj hPc hOc => by
            have hF := hFrameS cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat, ← hMagD] using hOc)
            exact hAcc.magnitudeLow_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
              (by simp [UInt32.size]; omega) (idx := j) (tail := []))
          (fun j cur hj hPc hOc => by
            have hF := hFrameS cur (by simpa [mHdr] using hPc) (by simpa [hAddrToNat, ← hMagD] using hOc)
            exact hAcc.magnitudeHigh_runs inst.closed hF.1 (MagWordRel.ofInt hF.2)
              (by simp [UInt32.size]; omega) (idx := j) (tail := [])) (tail := [])
        rw [← hMagD] at hWriteDiffRun
        have hFinalMem : writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (naturalLimbs (integerMagnitude res)) =
            writeIntegerBytes b1.mem (UInt32.ofNat addr.value) res := by
          have hEq := writeLimbs32_writeIntHeader32_eq_writeIntegerBytes b1.mem (UInt32.ofNat addr.value)
            res (by rw [hAddrToNat, hAlEq]; exact Nat.le_of_lt hAddrFit)
          simpa only [mHdr, hAlEq] using hEq
        refine .allocated hBig s' rest addr _ hHost hRel' fun Q hQ => hAfterScan Q ?_
        rw [ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (8 < 3) by decide, show 8 < 3 + 20 by decide, show 8 - 3 = 5 by decide,
          show ¬ (15 < 3) by decide, show 15 < 3 + 20 by decide, show 15 - 3 = 12 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hBigRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, List.length_cons, List.length_nil,
          show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
          show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
          show ¬ (7 < 3) by decide, show 7 < 3 + 20 by decide, show 7 - 3 = 4 by decide,
          show ¬ (8 < 3) by decide, show 8 < 3 + 20 by decide, show 8 - 3 = 5 by decide,
          show ¬ (20 < 3) by decide, show 20 < 3 + 20 by decide, show 20 - 3 = 17 by decide,
          show ¬ (21 < 3) by decide, show 21 < 3 + 20 by decide, show 21 - 3 = 18 by decide,
          show ¬ (22 < 3) by decide, show 22 < 3 + 20 by decide, show 22 - 3 = 19 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hWriteDiffRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ret_cons,
          List.length_cons, List.length_nil,
          show ¬ (20 < 3) by decide, show 20 < 3 + 20 by decide, show 20 - 3 = 17 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, hFinalMem]
        exact hQ
      · rw [hAlEq] at hAllocOom
        have hBigOom := bigAllocate_oom_alloc_runs inst.closed inst.oomAt inst.allocAt
          inst.bigAllocAdapted inst.bigAllocFound hResCountLt hAllocOom
          (k := ObjectKind.integer.code) (mk := integerSignMagnitudeMarker) (sg := integerSign res) (tail := [])
        refine .oom hBig hResCountLt ⟨hTakeNone, hNoRoomInner⟩ hFull hView (hAfterScan _ ?_)
        rw [ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (8 < 3) by decide, show 8 < 3 + 20 by decide, show 8 - 3 = 5 by decide,
          show ¬ (15 < 3) by decide, show 15 < 3 + 20 by decide, show 15 - 3 = 12 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        exact wp_call_trap hBigOom rfl

set_option maxRecDepth 2048 in
/-- **Full arbitrary-precision allocating Wasm refinement for `ResidentBigNumeric.integerCombineFunction`**
(shared engine driving `Int.add`, `Int.sub`, and heap `Int.neg`!). -/
theorem integerCombine_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (inst : IntCombineAllInstalled sm n g)
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Int} {invert : UInt32} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hRepL : IntWordRel t (UInt32.ofNat wL.value) x)
    (hRepR : IntWordRel t (UInt32.ofNat wR.value) y)
    (hLiveL : LiveIntBlock a.host.runtime.heap wL x)
    (hLiveR : LiveIntBlock a.host.runtime.heap wR y)
    (hCntL : (naturalLimbs (integerMagnitude x)).length ≤ 536870780)
    (hCntR : (naturalLimbs (integerMagnitude y)).length ≤ 536870780)
    (hInv : invert = 0 ∨ invert = 1) :
    IntOpOutcome n R view full g a b (if invert = 0 then x + y else x - y)
      (fun b' wOut =>
        Wasm.TerminatesWith {} n inst.combineIdx b
          ([.i32 invert, .i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun final out => final = b' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.combineIdx b
          ([.i32 invert, .i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  obtain ⟨hNP, hNR, hLoc, hBody⟩ := integerCombine_adapted_body inst
  set rs : UInt32 := if invert = 0 then integerSign y else 1 - integerSign y
  have hInitEq : inst.combineFn.toLocals
      (([Wasm.Value.i32 invert, .i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail).take
        inst.combineFn.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
        locals := List.replicate 20 (.i32 0), values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  have hValL := terminatesWith_validateInteger inst.decCore hMemRel hRepL (env := {}) (tail := [])
  have hValR := terminatesWith_validateInteger inst.decCore hMemRel hRepR (env := {}) (tail := [])
  have hCntLRun := terminatesWith_integerCount inst.decCore.toCompareCoreInstalled hMemRel hRepL (env := {}) (tail := [])
  have hCntRRun := terminatesWith_integerCount inst.decCore.toCompareCoreInstalled hMemRel hRepR (env := {}) (tail := [])
  have hSignLRun := terminatesWith_integerSign inst.decCore hMemRel hRepL (env := {}) (tail := [])
  have hSignRRun := terminatesWith_integerSign inst.decCore hMemRel hRepR (env := {}) (tail := [])
  have hPrefix : ∀ (Q : Wasm.Assertion Unit),
      Wasm.wp n (.iff 0 0 (combineSameSignProg inst) (combineOppSignProg inst) ::
        FirTalos.functionTerminal sm inst.combineActual) Q b
        { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value), .i32 invert],
          locals := [.i32 1, .i32 1,
            .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude x)).length),
            .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude y)).length),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 (integerSign x), .i32 rs,
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [.i32 (if integerSign x = rs then 1 else 0)] } →
      Wasm.wp n inst.combineFn.body Q b
        (inst.combineFn.toLocals
          (([Wasm.Value.i32 invert, .i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail).take
            inst.combineFn.numParams).reverse) := by
    intro Q hCont
    rw [hBody, hInitEq]
    simp only [List.replicate, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
      Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 3 by decide, show ¬ (3 < 3) by decide, show 3 < 3 + 20 by decide, show 3 - 3 = 0 by decide,
      show ¬ (4 < 3) by decide, show 4 < 3 + 20 by decide, show 4 - 3 = 1 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw hValL ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 1 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hValR ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw hCntLRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 3 by decide,
      show ¬ (5 < 3) by decide, show 5 < 3 + 20 by decide, show 5 - 3 = 2 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hCntRRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 0 < 3 by decide,
      show ¬ (6 < 3) by decide, show 6 < 3 + 20 by decide, show 6 - 3 = 3 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw hSignLRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 1 < 3 by decide,
      show ¬ (13 < 3) by decide, show 13 < 3 + 20 by decide, show 13 - 3 = 10 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hSignRRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 2 < 3 by decide,
      show ¬ (14 < 3) by decide, show 14 < 3 + 20 by decide, show 14 - 3 = 11 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    rcases hInv with hI0 | hI1
    · rw [hI0]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        Wasm.Locals.get, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (13 < 3) by decide, show 13 < 3 + 20 by decide, show 13 - 3 = 10 by decide,
        show ¬ (14 < 3) by decide, show 14 < 3 + 20 by decide, show 14 - 3 = 11 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      simpa only [rs, hI0, ↓reduceIte] using hCont
    · rw [hI1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons, Wasm.wp_localSet_cons,
        Wasm.Locals.set?, Wasm.wp_nil, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (13 < 3) by decide, show 13 < 3 + 20 by decide, show 13 - 3 = 10 by decide,
        show ¬ (14 < 3) by decide, show 14 < 3 + 20 by decide, show 14 - 3 = 11 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      simpa only [rs, hI1, show (1 : UInt32) ≠ 0 by decide, ↓reduceIte] using hCont
  have hPost : ∀ (b' : Wasm.Store Unit) (wOut : Word32),
      FunctionBodyPost inst.combineFn
        ([.i32 invert, .i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
        (fun final out => final = b' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail)
        (.Return b' [.i32 (UInt32.ofNat wOut.value)]) := fun b' wOut => by
    simp [FunctionBodyPost, hNP, hNR]
  by_cases hSame : integerSign x = rs
  · rcases integerCombine_sameSign_refines inst alloc (restProg := [])
        rel hMemRel hRepL hRepR hLiveL hLiveR hCntL hCntR hInv hSame with
      ⟨hSmall, hRun⟩ | ⟨hBig, s', rest, addr, b', hHost, hRel', hRun⟩ | ⟨hBig, hCLt, hNoRoom, hFull, hView, hTrap⟩
    · refine .immediate hSmall (terminatesWith_of_wp_closed inst.closed inst.combineFound (hPrefix _ ?_))
      rw [ite_eq_left hSame]; apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), ← hSame]
      rw [List.append_nil] at hRun
      exact hRun _ (hPost _ _)
    · refine .allocated hBig s' rest addr b' hHost hRel'
        (terminatesWith_of_wp_closed inst.closed inst.combineFound (hPrefix _ ?_))
      rw [ite_eq_left hSame]; apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), ← hSame]
      rw [List.append_nil] at hRun
      exact hRun _ (hPost _ _)
    · refine .oom hBig hCLt hNoRoom hFull hView
        (run_trap_of_wp_closed inst.closed inst.combineFound (hPrefix _ ?_))
      rw [ite_eq_left hSame]; apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), ← hSame]
      rw [List.append_nil] at hTrap
      exact Wasm.wp.conseq (fun c hc => by cases hc; rfl) hTrap
  · rcases integerCombine_oppSign_refines inst alloc (restProg := [])
        rel hMemRel hRepL hRepR hLiveL hLiveR hCntL hCntR hInv hSame with
      ⟨hSmall, hRun⟩ | ⟨hBig, s', rest, addr, b', hHost, hRel', hRun⟩ | ⟨hBig, hCLt, hNoRoom, hFull, hView, hTrap⟩
    · refine .immediate hSmall (terminatesWith_of_wp_closed inst.closed inst.combineFound (hPrefix _ ?_))
      rw [ite_eq_right hSame]; apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      rw [List.append_nil] at hRun
      exact hRun _ (hPost _ _)
    · refine .allocated hBig s' rest addr b' hHost hRel'
        (terminatesWith_of_wp_closed inst.closed inst.combineFound (hPrefix _ ?_))
      rw [ite_eq_right hSame]; apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      rw [List.append_nil] at hRun
      exact hRun _ (hPost _ _)
    · refine .oom hBig hCLt hNoRoom hFull hView
        (run_trap_of_wp_closed inst.closed inst.combineFound (hPrefix _ ?_))
      rw [ite_eq_right hSame]; apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      rw [List.append_nil] at hTrap
      exact Wasm.wp.conseq (fun c hc => by cases hc; rfl) hTrap

/-- **3. Arbitrary-precision allocating Wasm refinement for `Int.add`**. -/
theorem intAdd_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (inst : IntCombineAllInstalled sm n g)
    {addIdx : Nat} {addActual : FwFunction} {addFn : Wasm.Function}
    (hAddSame : Same ResidentBigNumeric.intAddFunction addActual)
    (hAddAdapted : FirTalos.function sm addActual = .ok addFn)
    (hAddFound : n.funcs[addIdx]? = some addFn)
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Int} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hRepL : IntWordRel t (UInt32.ofNat wL.value) x)
    (hRepR : IntWordRel t (UInt32.ofNat wR.value) y)
    (hLiveL : LiveIntBlock a.host.runtime.heap wL x)
    (hLiveR : LiveIntBlock a.host.runtime.heap wR y)
    (hCntL : (naturalLimbs (integerMagnitude x)).length ≤ 536870780)
    (hCntR : (naturalLimbs (integerMagnitude y)).length ≤ 536870780) :
    IntOpOutcome n R view full g a b (x + y)
      (fun b' wOut =>
        Wasm.TerminatesWith {} n addIdx b
          (.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail)
          (fun final out => final = b' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n addIdx b
          (.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.integerCombineName, inst.combineIdx)]
    hAddSame hAddAdapted (by simp [inst.combineAt])
    (prog := [
      .localGet 0, .localGet 1, .const 0, .call inst.combineIdx,
      .localSet 2, .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0,
      .const 0, .load32 0, .localSet 4, .const 0, .localGet 3, .store32 0, .localGet 4, .ret]) rfl
  have hNP : addFn.numParams = 2 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : addFn.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : addFn.locals = [.i32, .i32, .i32] := by rw [hDec.2.1]; rfl
  have hInitEq : addFn.toLocals
      ((Wasm.Value.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail).take addFn.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  have hPagesPos := pages_pos_of_allocating alloc rel
  have hComb := integerCombine_allocating_refines inst alloc rel hMemRel hRepL hRepR
    hLiveL hLiveR hCntL hCntR (.inl rfl) (tail := [])
  simp only [↓reduceIte] at hComb
  rcases hComb with ⟨hSmall, hRun⟩ | ⟨hBig, s', rest, addr, b', hHost, hRel', hRun⟩ |
      ⟨hBig, hCLt, hNoRoom, hFull, hView, hTrap⟩
  · refine .immediate hSmall (terminatesWith_of_wp_closed inst.closed hAddFound ?_)
    rw [hDec.2.2.2, hInitEq]
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_retypeRaw_append hPagesPos rfl rfl rfl rfl rfl rfl ?_
    simp [FunctionBodyPost, hNP, hNR]
  · refine .allocated hBig s' rest addr b' hHost hRel' (terminatesWith_of_wp_closed inst.closed hAddFound ?_)
    have hPagesPos' := pages_pos_of_allocating alloc hRel'
    rw [hDec.2.2.2, hInitEq]
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_retypeRaw_append hPagesPos' rfl rfl rfl rfl rfl rfl ?_
    simp [FunctionBodyPost, hNP, hNR]
  · refine .oom hBig hCLt hNoRoom hFull hView (run_trap_of_wp_closed inst.closed hAddFound ?_)
    rw [hDec.2.2.2, hInitEq]
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    exact wp_call_trap hTrap rfl

/-- **4. Arbitrary-precision allocating Wasm refinement for `Int.sub`**. -/
theorem intSub_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (inst : IntCombineAllInstalled sm n g)
    {subIdx : Nat} {subActual : FwFunction} {subFn : Wasm.Function}
    (hSubSame : Same ResidentBigNumeric.intSubFunction subActual)
    (hSubAdapted : FirTalos.function sm subActual = .ok subFn)
    (hSubFound : n.funcs[subIdx]? = some subFn)
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Int} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hRepL : IntWordRel t (UInt32.ofNat wL.value) x)
    (hRepR : IntWordRel t (UInt32.ofNat wR.value) y)
    (hLiveL : LiveIntBlock a.host.runtime.heap wL x)
    (hLiveR : LiveIntBlock a.host.runtime.heap wR y)
    (hCntL : (naturalLimbs (integerMagnitude x)).length ≤ 536870780)
    (hCntR : (naturalLimbs (integerMagnitude y)).length ≤ 536870780) :
    IntOpOutcome n R view full g a b (x - y)
      (fun b' wOut =>
        Wasm.TerminatesWith {} n subIdx b
          (.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail)
          (fun final out => final = b' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n subIdx b
          (.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.integerCombineName, inst.combineIdx)]
    hSubSame hSubAdapted (by simp [inst.combineAt])
    (prog := [
      .localGet 0, .localGet 1, .const 1, .call inst.combineIdx,
      .localSet 2, .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0,
      .const 0, .load32 0, .localSet 4, .const 0, .localGet 3, .store32 0, .localGet 4, .ret]) rfl
  have hNP : subFn.numParams = 2 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : subFn.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : subFn.locals = [.i32, .i32, .i32] := by rw [hDec.2.1]; rfl
  have hInitEq : subFn.toLocals
      ((Wasm.Value.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail).take subFn.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  have hPagesPos := pages_pos_of_allocating alloc rel
  have hComb := integerCombine_allocating_refines inst alloc rel hMemRel hRepL hRepR
    hLiveL hLiveR hCntL hCntR (.inr rfl) (tail := [])
  simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte] at hComb
  rcases hComb with ⟨hSmall, hRun⟩ | ⟨hBig, s', rest, addr, b', hHost, hRel', hRun⟩ |
      ⟨hBig, hCLt, hNoRoom, hFull, hView, hTrap⟩
  · refine .immediate hSmall (terminatesWith_of_wp_closed inst.closed hSubFound ?_)
    rw [hDec.2.2.2, hInitEq]
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_retypeRaw_append hPagesPos rfl rfl rfl rfl rfl rfl ?_
    simp [FunctionBodyPost, hNP, hNR]
  · refine .allocated hBig s' rest addr b' hHost hRel' (terminatesWith_of_wp_closed inst.closed hSubFound ?_)
    have hPagesPos' := pages_pos_of_allocating alloc hRel'
    rw [hDec.2.2.2, hInitEq]
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hRun ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_retypeRaw_append hPagesPos' rfl rfl rfl rfl rfl rfl ?_
    simp [FunctionBodyPost, hNP, hNR]
  · refine .oom hBig hCLt hNoRoom hFull hView (run_trap_of_wp_closed inst.closed hSubFound ?_)
    rw [hDec.2.2.2, hInitEq]
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    exact wp_call_trap hTrap rfl

/-- **5. Arbitrary-precision allocating Wasm refinement for `Int.neg`** (fast immediate path,
`-2^30` 1-limb promotion via `makeInteger(0, 2^30, 0)`, and heap path via `integerCombine(0, x, 1)`). -/
theorem intNeg_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (inst : IntCombineAllInstalled sm n g)
    {negIdx : Nat} {negActual : FwFunction} {negFn : Wasm.Function}
    (hNegSame : Same ResidentBigNumeric.intNegFunction negActual)
    (hNegAdapted : FirTalos.function sm negActual = .ok negFn)
    (hNegFound : n.funcs[negIdx]? = some negFn)
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {w : Word32} {i : Int} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hRep : IntWordRel t (UInt32.ofNat w.value) i)
    (hLive : LiveIntBlock a.host.runtime.heap w i)
    (hCntSafe : (naturalLimbs (integerMagnitude i)).length ≤ 536870780) :
    IntOpOutcome n R view full g a b (-i)
      (fun b' wOut =>
        Wasm.TerminatesWith {} n negIdx b (.i32 (UInt32.ofNat w.value) :: tail)
          (fun final out => final = b' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n negIdx b (.i32 (UInt32.ofNat w.value) :: tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hDec := adapted_body_of_same_map [
    (ResidentNumeric.makeIntegerName, inst.makeIntIdx),
    (ResidentBigNumeric.integerCombineName, inst.combineIdx)]
    hNegSame hNegAdapted (by simp [inst.makeIntAt, inst.combineAt])
    (prog := [
      .localGet 0, .const 1, .and,
      .iff 0 0
        [.localGet 0, .const 2147483649, .eq,
         .iff 0 0
           [.const 0, .const 1073741824, .const 0, .call inst.makeIntIdx,
            .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
            .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]
           [.const 2, .localGet 0, .sub,
            .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
            .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]]
        [.const 1, .localGet 0, .const 1, .call inst.combineIdx,
         .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
         .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]]) rfl
  have hNP : negFn.numParams = 1 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : negFn.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : negFn.locals = [.i32, .i32, .i32] := by rw [hDec.2.1]; rfl
  have hInitEq : negFn.toLocals
      ((Wasm.Value.i32 (UInt32.ofNat w.value) :: tail).take negFn.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value)],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  have hPagesPos := pages_pos_of_allocating alloc rel
  have hHeapOrImm :
      (WordSize.bits32.isSmallInt i = true ∧
        w = Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)) ∨
      (∃ hdr, IntegerValidatorAdmission t w i hdr) := by
    generalize hWu : UInt32.ofNat w.value = wu at hRep
    cases hRep with
    | immediate i hS =>
      have h1 := congrArg UInt32.toNat hWu
      rw [UInt32.toNat_ofNat_of_lt' w.isLt,
        UInt32.toNat_ofNat_of_lt' (Word32.encodeImmediate _ (smallInt_bound i)).isLt] at h1
      have hW : w = Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i) := by
        cases w; simp only [Word32.encodeImmediate, Word32.mk.injEq] at h1 ⊢; exact h1
      exact .inl ⟨hS, hW⟩
    | heap addr i hdr hAdm =>
      have h1 := congrArg UInt32.toNat hWu
      rw [UInt32.toNat_ofNat_of_lt' w.isLt, UInt32.toNat_ofNat_of_lt' addr.isLt] at h1
      have hEqW : addr = w := by cases addr; cases w; simp only [Word32.mk.injEq]; exact h1.symm
      exact .inr ⟨hdr, hEqW ▸ hAdm⟩
  rcases hHeapOrImm with ⟨hSmall, rfl⟩ | ⟨hdr, hAdm⟩
  · have hOdd : (1 : UInt32) &&& smallIntWord i hSmall = 1 :=
      immediate_word_odd _ (smallInt_bound i)
    by_cases hMin : i = -(2 ^ 30 : Int)
    · subst hMin
      have hNegVal : -(-(2 ^ 30 : Int)) = (1073741824 : Int) := by decide
      have hBig : WordSize.bits32.isSmallInt (-(-(2 ^ 30 : Int))) = false := by decide
      have hLt64 : integerMagnitude (-(-(2 ^ 30 : Int))) < UInt64.size := by decide
      have hLen1 : (naturalLimbs (integerMagnitude (-(-(2 ^ 30 : Int))))).length = 1 := by
        unfold naturalLimbs; rw [dite_eq_left hLt64]; rfl
      have hAl40 : align8 (headerBytes + naturalLimbBytes *
          (naturalLimbs (integerMagnitude (-(-(2 ^ 30 : Int))))).length) =
          headerBytes + naturalLimbBytes := by rw [hLen1]; decide
      have hEqMin : smallIntWord (-(2 ^ 30 : Int)) hSmall = 2147483649 := smallIntWord_minInt
      have hLoVal : (UInt64.ofNat (integerMagnitude (-(-(2 ^ 30 : Int))))).toUInt32 = 1073741824 := by decide
      have hHiVal : ((UInt64.ofNat (integerMagnitude (-(-(2 ^ 30 : Int))))) >>> (32 : UInt64)).toUInt32 = 0 := by decide
      have hSgVal : integerSign (-(-(2 ^ 30 : Int))) = 0 := by decide
      rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
          (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
          inst.memory32 (value := -(-(2 ^ 30 : Int))) (by rw [hLen1]; decide) with
        ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, _, _, _, hAllocRun, hRel'⟩ |
        ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
      · rw [hAl40] at hAllocRun hAddrFit hAddrIn
        have hMakeRun := makeInteger_oneLimb_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hBig hLt64 hAllocRun (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
        rw [hLoVal, hHiVal, hSgVal] at hMakeRun
        refine .allocated hBig s' rest addr _ hHost hRel' (terminatesWith_of_wp_closed inst.closed hNegFound ?_)
        rw [hDec.2.2.2, hInitEq]
        simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
          List.getElem?_cons_zero]
        change Wasm.wp n (.iff 0 0 _ _ :: _) _ b
          { params := [.i32 (smallIntWord (-(2 ^ 30 : Int)) hSmall)], locals := [.i32 0, .i32 0, .i32 0],
            values := [.i32 ((1 : UInt32) &&& smallIntWord (-(2 ^ 30 : Int)) hSmall)] }
        rw [hOdd]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, hEqMin]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
        refine Wasm.wp_call_tw hMakeRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine wp_retypeRaw_append (by simp; omega) rfl rfl rfl rfl rfl rfl ?_
        simp [FunctionBodyPost, hNP, hNR]
      · rw [hAl40] at hAllocOom
        have hMakeOom := makeInteger_oneLimb_oom_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hBig hLt64 hAllocOom (tail := [])
        rw [hLoVal, hHiVal, hSgVal] at hMakeOom
        refine .oom hBig (by rw [hLen1]; decide) ⟨hTakeNone, hNoRoomInner⟩ hFull hView
          (run_trap_of_wp_closed inst.closed hNegFound ?_)
        rw [hDec.2.2.2, hInitEq]
        simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
          List.getElem?_cons_zero]
        change Wasm.wp n (.iff 0 0 _ _ :: _) _ b
          { params := [.i32 (smallIntWord (-(2 ^ 30 : Int)) hSmall)], locals := [.i32 0, .i32 0, .i32 0],
            values := [.i32 ((1 : UInt32) &&& smallIntWord (-(2 ^ 30 : Int)) hSmall)] }
        rw [hOdd]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, hEqMin]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
        exact wp_call_trap hMakeOom rfl
    · obtain ⟨hSmallNeg, hNegWord⟩ := immediate_intNeg_word hSmall hMin
      have hNeMin : smallIntWord i hSmall ≠ 2147483649 := fun h =>
        hMin ((smallIntWord_eq_minInt_iff hSmall).mp h)
      refine .immediate hSmallNeg (terminatesWith_of_wp_closed inst.closed hNegFound ?_)
      rw [hDec.2.2.2, hInitEq]
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero]
      change Wasm.wp n (.iff 0 0 _ _ :: _) _ b
        { params := [.i32 (smallIntWord i hSmall)], locals := [.i32 0, .i32 0, .i32 0],
          values := [.i32 ((1 : UInt32) &&& smallIntWord i hSmall)] }
      rw [hOdd]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, ite_eq_right hNeMin]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons, List.length_cons, List.length_nil,
        show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, hNegWord]
      refine wp_retypeRaw_append hPagesPos rfl rfl rfl rfl rfl rfl ?_
      simp [FunctionBodyPost, hNP, hNR, smallIntWord]
  · -- Heap `Integer`: calls `integerCombine(1, w, 1)` where `1` is immediate `0`!
    have hEven : (1 : UInt32) &&& UInt32.ofNat w.value = 0 :=
      ResidentBigNumeric.heapWord_selected w (MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr hAdm.headerRead).1
    have hSmall0 : WordSize.bits32.isSmallInt 0 = true := rfl
    set w0 : Word32 := Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload 0) (smallInt_bound 0)
    have hW0Eq : UInt32.ofNat w0.value = 1 := rfl
    have hRep0 : IntWordRel t (UInt32.ofNat w0.value) 0 := .immediate 0 hSmall0
    have hLive0 : LiveIntBlock a.host.runtime.heap w0 0 := .inl ⟨hSmall0, rfl⟩
    have hZeroLen : (naturalLimbs (integerMagnitude 0)).length ≤ 536870780 := by
      have h1 : (naturalLimbs (integerMagnitude 0)).length = 1 := by
        unfold naturalLimbs; rw [dite_eq_left (by decide)]; rfl
      rw [h1]; decide
    have hComb := integerCombine_allocating_refines inst alloc rel hMemRel hRep0 hRep
      hLive0 hLive hZeroLen hCntSafe (.inr rfl) (tail := [])
    simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte, Int.zero_sub, hW0Eq] at hComb
    rcases hComb with ⟨hSmall, hRun⟩ | ⟨hBig, s', rest, addr, b', hHost, hRel', hRun⟩ |
        ⟨hBig, hCLt, hNoRoom, hFull, hView, hTrap⟩
    · refine .immediate hSmall (terminatesWith_of_wp_closed inst.closed hNegFound ?_)
      rw [hDec.2.2.2, hInitEq]
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, hEven]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero]
      refine Wasm.wp_call_tw hRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_retypeRaw_append hPagesPos rfl rfl rfl rfl rfl rfl ?_
      simp [FunctionBodyPost, hNP, hNR]
    · refine .allocated hBig s' rest addr b' hHost hRel' (terminatesWith_of_wp_closed inst.closed hNegFound ?_)
      have hPagesPos' := pages_pos_of_allocating alloc hRel'
      rw [hDec.2.2.2, hInitEq]
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, hEven]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero]
      refine Wasm.wp_call_tw hRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine wp_retypeRaw_append hPagesPos' rfl rfl rfl rfl rfl rfl ?_
      simp [FunctionBodyPost, hNP, hNR]
    · refine .oom hBig hCLt hNoRoom hFull hView (run_trap_of_wp_closed inst.closed hNegFound ?_)
      rw [hDec.2.2.2, hInitEq]
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, hEven]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero]
      exact wp_call_trap hTrap rfl

end AllocatingRefinement

/-! ## Section 6: `Operates` bridge and unconditional `HelperEntry tablePrimitives tableHostIn` -/

section OperatesAndEntries

private theorem OpTyped.importSig {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {art : BinaryArtifact} {op : CleanIntOp} {srcImp : Fir.Wasm.Import}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (opTyped : OpTyped op mod op.declName)
    (impMem : srcImp ∈ art.source.imports)
    (key : srcImp.key = .external op.declName) :
    srcImp.signature.params = (if op.isUnary then #[.tobject] else #[.tobject, .tobject]) ∧
    srcImp.signature.results = #[.tobject] ∧
    (∀ t, srcImp.externalTypes? = some t → t.isPanicCore = false) := by
  obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key accepted compiled impMem key
  have dName : d.name = op.declName := by
    simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
  let types : ExternalTypes := { params := d.params.map (·.type), result := d.type }
  cases hSig : types.signature with
  | error _ => simp [Fir.Wasm.externalImport, types, hSig] at imported
  | ok sig =>
    let meta_ : ExternalTypes :=
      { params := d.params.map (·.type), result := d.type, isPanicCore := Spec.isPanicCore d.name attr }
    let expected : Fir.Wasm.Import := {
      key := .external d.name, moduleName := "lean.extern",
      itemName := Fir.Wasm.Symbol.spelling d.name, signature := sig, externalTypes? := some meta_ }
    have fieldsEq : expected = srcImp := by
      simpa [expected, meta_, Fir.Wasm.externalImport, types, hSig, ext] using imported
    have hSigEq : sig = srcImp.signature := congrArg Fir.Wasm.Import.signature fieldsEq
    have hMetaEq : srcImp.externalTypes? = some meta_ :=
      (congrArg Fir.Wasm.Import.externalTypes? fieldsEq).symm
    let rowTypes : ExternalTypes :=
      { params := d.params.toList.toArray.map (·.type), result := d.type,
        isPanicCore := Spec.isPanicCore d.name attr }
    have hRowSig : rowTypes.signature = .ok srcImp.signature := by
      have hInit : types.signature = .ok srcImp.signature := hSig.trans (congrArg Except.ok hSigEq)
      simpa [rowTypes, ExternalTypes.signature, types, Array.toArray_toList] using hInit
    obtain ⟨hParamAt, hParamSz, hResKinds⟩ :=
      externalTypes_signature_params_list (ps := d.params.toList) (resExpr := d.type)
        (isPanic := Spec.isPanicCore d.name attr) (sig := srcImp.signature) hRowSig
    have hDecl := opTyped.2
    cases hUn : op.isUnary with
    | true =>
      rw [hUn] at hDecl
      obtain ⟨d', attr', found', ext', hNotPanic, hParamTypes, _, hResType⟩ := hDecl
      cases found.symm.trans found'
      cases ext.symm.trans ext'
      have hLen : d.params.size = 1 := by
        have := congrArg List.length hParamTypes; simpa using this
      obtain ⟨p0, hPs⟩ := array_to_one hLen
      have hList : d.params.toList = [p0] := by rw [hPs]
      rw [hList] at hParamTypes hParamSz hParamAt
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hParamTypes
      have hP0 : srcImp.signature.params[0]? = some .tobject := by
        have h := hParamAt 0 p0 .tobject rfl hParamTypes
        simpa [impureTypeToAbiKind?] using h
      have hParamsEq : srcImp.signature.params = #[.tobject] := by
        obtain ⟨k0, hk⟩ := array_to_one (by simpa using hParamSz : srcImp.signature.params.size = 1)
        rw [hk] at hP0
        have e0 : k0 = .tobject := Option.some.inj (by simpa using hP0)
        rw [hk, e0]
      have hResultsEq : srcImp.signature.results = #[.tobject] := by
        have hRK := hResKinds
        unfold Fir.Wasm.resultKinds at hRK
        rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type _ hResType] at hRK
        exact (Except.ok.inj hRK).symm
      refine ⟨by simp [hParamsEq], hResultsEq, fun t ht => ?_⟩
      cases Option.some.inj (hMetaEq.symm.trans ht)
      simp only [meta_, dName]; exact hNotPanic
    | false =>
      rw [hUn] at hDecl
      obtain ⟨d', attr', found', ext', hNotPanic, hParamTypes, _, hResType⟩ := hDecl
      cases found.symm.trans found'
      cases ext.symm.trans ext'
      have hLen : d.params.size = 2 := by
        have := congrArg List.length hParamTypes; simpa using this
      obtain ⟨p0, p1, hPs⟩ := array_to_two hLen
      have hList : d.params.toList = [p0, p1] := by rw [hPs]
      rw [hList] at hParamTypes hParamSz hParamAt
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hParamTypes
      have hP0 : srcImp.signature.params[0]? = some .tobject := by
        have h := hParamAt 0 p0 .tobject rfl hParamTypes.1
        simpa [impureTypeToAbiKind?] using h
      have hP1 : srcImp.signature.params[1]? = some .tobject := by
        have h := hParamAt 1 p1 .tobject rfl hParamTypes.2
        simpa [impureTypeToAbiKind?] using h
      have hParamsEq : srcImp.signature.params = #[.tobject, .tobject] := by
        obtain ⟨k0, k1, hk⟩ := array_to_two (by simpa using hParamSz : srcImp.signature.params.size = 2)
        rw [hk] at hP0 hP1
        have e0 : k0 = .tobject := Option.some.inj (by simpa using hP0)
        have e1 : k1 = .tobject := Option.some.inj (by simpa using hP1)
        rw [hk, e0, e1]
      have hResultsEq : srcImp.signature.results = #[.tobject] := by
        have hRK := hResKinds
        unfold Fir.Wasm.resultKinds at hRK
        rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type _ hResType] at hRK
        exact (Except.ok.inj hRK).symm
      refine ⟨by simp [hParamsEq], hResultsEq, fun t ht => ?_⟩
      cases Option.some.inj (hMetaEq.symm.trans ht)
      simp only [meta_, dName]; exact hNotPanic

private theorem decodePhysicalLanes_one_tobject {args : List Wasm.Value} {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 [.tobject] args = .ok lanes) :
    ∃ w : Word32, args = [.i32 (UInt32.ofNat w.value)] ∧ lanes = [.word32 w] := by
  cases args with
  | nil => simp [decodePhysicalLanes] at h
  | cons a0 rest =>
    cases rest with
    | cons _ _ =>
      cases a0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind] at h
    | nil =>
      cases a0 with
      | i32 bits =>
        simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind, pure, Except.pure] at h
        subst h
        refine ⟨Word32.ofUInt32 bits, ?_, rfl⟩
        simp [Word32.ofUInt32, UInt32.ofNat_toNat]
      | _ =>
        simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind] at h

private theorem decodePhysicalLanes_two_tobject {args : List Wasm.Value} {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 [.tobject, .tobject] args = .ok lanes) :
    ∃ wL wR : Word32,
      args = [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)] ∧
      lanes = [.word32 wL, .word32 wR] := by
  cases args with
  | nil => simp [decodePhysicalLanes] at h
  | cons a0 rest =>
    cases rest with
    | nil =>
      cases a0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind] at h
    | cons a1 rest2 =>
      cases rest2 with
      | cons _ _ =>
        cases a0 <;> cases a1 <;>
          simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind] at h
      | nil =>
        cases a0 with
        | i32 b0 =>
          cases a1 with
          | i32 b1 =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind, pure, Except.pure] at h
            subst h
            refine ⟨Word32.ofUInt32 b0, Word32.ofUInt32 b1, ?_, rfl⟩
            simp [Word32.ofUInt32, UInt32.ofNat_toNat]
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind] at h
        | _ =>
          simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind] at h

private theorem content_readInt_elim {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {c : Content} {i : Int} (hC : content h v = some c) (hR : Leaf.read (α := Int) c = some i) :
    (∃ payload hb, v = .object (.tagged payload hb) ∧ i = WordSize.bits32.decodeSmallIntPayload payload) ∨
    (∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.object = .integer i) := by
  cases v with
  | erased => simp [content] at hC; subst hC; simp [Leaf.read] at hR
  | scalar _ => simp [content] at hC; subst hC; simp [Leaf.read] at hR
  | object ref =>
    cases ref with
    | tagged payload hb =>
      simp [content] at hC; subst hC
      simp [Leaf.read] at hR
      exact .inl ⟨payload, hb, rfl, hR.symm⟩
    | heap l =>
      unfold content at hC
      cases hAt : h[l]? with
      | none => simp [hAt] at hC
      | some cell =>
        simp only [hAt] at hC
        cases hObj : cell.object with
        | integer j =>
          simp [hObj] at hC; rcases hC with ⟨_, rfl⟩
          simp [Leaf.read] at hR; subst hR
          exact .inr ⟨l, cell, rfl, hAt, hObj⟩
        | _ =>
          simp [hObj] at hC
          rcases hC with ⟨_, rfl⟩
          simp [Leaf.read] at hR

private theorem content_readNat_elim {h : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {c : Content} {m : Nat} (hC : content h v = some c) (hR : Leaf.read (α := Nat) c = some m) :
    (∃ hb, v = .object (.tagged m hb)) ∨
    (∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.object = .natural m) := by
  cases v with
  | erased => simp [content] at hC; cases hC; simp [Leaf.read] at hR
  | scalar _ => simp [content] at hC; cases hC; simp [Leaf.read] at hR
  | object ref =>
    cases ref with
    | tagged payload hb =>
      simp [content] at hC; cases hC
      simp [Leaf.read] at hR; subst hR
      exact .inl ⟨hb, rfl⟩
    | heap l =>
      unfold content at hC
      cases hAt : h[l]? with
      | none => simp [hAt] at hC
      | some cell =>
        simp only [hAt] at hC
        cases hObj : cell.object with
        | natural j =>
          simp [hObj] at hC; rcases hC with ⟨_, rfl⟩
          simp [Leaf.read] at hR; subst hR
          exact .inr ⟨l, cell, rfl, hAt, hObj⟩
        | _ =>
          simp [hObj] at hC
          rcases hC with ⟨_, rfl⟩
          simp [Leaf.read] at hR

private theorem decode_tableHostIn_unary {α γ : Type} [Leaf α] [Leaf γ] {S : Spec.ArgType}
    {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {op : CleanIntOp} {f : α → γ} {s : MemoryState} {w : Word32} {world : Nat}
    (p : ProgramFacts mod entry) (hDecl : OneObject mod op.declName)
    (first : Reads S α)
    (hRow : leafTable op.declName = some (fn1 f))
    (hTypes : Spec.argTypes .bits32 op.declName = some [S])
    (hOwned : Spec.resultModeFor op.declName = .owned)
    (hObj : ∀ (h : Spec.Heap .bits32) (x : γ), (build h (Leaf.give x)).2.matchesType .tobject = true)
    (hTypedCall : TypedCall mod tables op.declName #[.word32 w] s) :
    ∃ (h : Spec.Heap .bits32) (am : AddrMap) (v0 : Spec.Value .bits32) (c0 : Content) (x : α),
      MemRel true tables h s am ∧
      SpecValueRel am (.word32 w) v0 ∧
      LiveValue h v0 ∧
      content h v0 = some c0 ∧
      Leaf.read (α := α) c0 = some x ∧
      tableHostIn mod op.declName #[.word32 w] s world = answerIn s world (Leaf.give (f x)) := by
  obtain ⟨q, h, am, hName, wf, typed, live, _, memRel, vals⟩ := hTypedCall
  obtain ⟨_, d, found, ext, params, result, pub, mode, env, bound⟩ := wf
  obtain ⟨d', _, found', ext', quiet, tys, borrow, ret⟩ := hDecl
  rw [hName] at found'
  cases found.symm.trans found'
  have io : q.publicIO = false := pub.symm.trans (p.priv _ d found _ ext' (hName ▸ quiet))
  have owned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start p.accepted).1).mode found).trans (hName ▸ hOwned))
  have res : q.result = .tobject := Option.some.inj (result.symm.trans ret)
  have lent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow borrow
  have count : q.args.size = 1 := by
    have := congrArg List.length tys
    rw [← (Spec.RC.bindParams_typed bound).1, params]
    simpa using this
  obtain ⟨v0, hArgs⟩ := array_to_one count
  simp only [Spec.Request.typed, io, hName ▸ hTypes, hArgs, Bool.false_or, Bool.and_eq_true] at typed
  have hAdm : S.admits h v0 = true := by simpa using typed.1.1
  have hLive0 : LiveValue h v0 := fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨c0, x, hC0, hR0⟩ := first hAdm hLive0
  have hVal0 : SpecValueRel am (.word32 w) v0 := by
    have := vals.2 0 (by simp)
    simpa [hArgs] using this
  have hGot : contents h q.args = some [c0] := by simp [contents, hArgs, hC0]
  have hRun : fn1 f [c0] = some (Leaf.give (f x)) := by simp [fn1, fn1?, hR0]
  have hLeafEq : tableHostIn mod op.declName #[.word32 w] s world =
      leafHostIn mod scalarTable q.name #[.word32 w] s world := by
    simp [tableHostIn, op.not_read, ← hName]
  have hDirect : leafHostIn mod scalarTable q.name #[.word32 w] s world =
      answerIn s world (Leaf.give (f x)) := by
    obtain ⟨same, lent'⟩ := arguments_eq memRel.heap (fun _ mem => LiveArgs.value live mem) bound vals
    have hFit : hasType (Leaf.give (f x)) .tobject = true := by
      have hM : ∀ c, (build h c).2.matchesType .tobject = hasType c .tobject := fun c => by cases c <;> rfl
      rw [← hM]; exact hObj h (f x)
    unfold leafHostIn scalarTable
    simp only [found, ← params, result, mode, same, lent', hGot, hName ▸ hRow,
      Bind.bind, Option.bind, hRun, Leaf.allowed, res, Option.any_some, lent, owned, hFit,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl, Bool.and_self, ↓reduceIte]
  exact ⟨h, am, v0, c0, x, memRel, hVal0, hLive0, hC0, hR0, hLeafEq.trans hDirect⟩

private theorem decode_tableHostIn_binary {α β γ : Type} [Leaf α] [Leaf β] [Leaf γ]
    {S T : Spec.ArgType} {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {op : CleanIntOp} {f : α → β → γ} {s : MemoryState} {wL wR : Word32} {world : Nat}
    (p : ProgramFacts mod entry) (hDecl : TwoObjects mod op.declName)
    (first : Reads S α) (second : Reads T β)
    (hRow : leafTable op.declName = some (fn2 f))
    (hTypes : Spec.argTypes .bits32 op.declName = some [S, T])
    (hOwned : Spec.resultModeFor op.declName = .owned)
    (hObj : ∀ (h : Spec.Heap .bits32) (x : γ), (build h (Leaf.give x)).2.matchesType .tobject = true)
    (hTypedCall : TypedCall mod tables op.declName #[.word32 wL, .word32 wR] s) :
    ∃ (h : Spec.Heap .bits32) (am : AddrMap) (v0 v1 : Spec.Value .bits32)
      (c0 c1 : Content) (x : α) (y : β),
      MemRel true tables h s am ∧
      SpecValueRel am (.word32 wL) v0 ∧
      SpecValueRel am (.word32 wR) v1 ∧
      LiveValue h v0 ∧
      LiveValue h v1 ∧
      content h v0 = some c0 ∧
      content h v1 = some c1 ∧
      Leaf.read (α := α) c0 = some x ∧
      Leaf.read (α := β) c1 = some y ∧
      tableHostIn mod op.declName #[.word32 wL, .word32 wR] s world =
        answerIn s world (Leaf.give (f x y)) := by
  obtain ⟨q, h, am, hName, wf, typed, live, _, memRel, vals⟩ := hTypedCall
  obtain ⟨_, d, found, ext, params, result, pub, mode, env, bound⟩ := wf
  obtain ⟨d', _, found', ext', quiet, tys, borrow, ret⟩ := hDecl
  rw [hName] at found'
  cases found.symm.trans found'
  have io : q.publicIO = false := pub.symm.trans (p.priv _ d found _ ext' (hName ▸ quiet))
  have owned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start p.accepted).1).mode found).trans (hName ▸ hOwned))
  have res : q.result = .tobject := Option.some.inj (result.symm.trans ret)
  have lent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow borrow
  have count : q.args.size = 2 := by
    have := congrArg List.length tys
    rw [← (Spec.RC.bindParams_typed bound).1, params]
    simpa using this
  obtain ⟨v0, v1, hArgs⟩ := array_to_two count
  simp only [Spec.Request.typed, io, hName ▸ hTypes, hArgs, Bool.false_or, Bool.and_eq_true] at typed
  have hBoth : S.admits h v0 = true ∧ T.admits h v1 = true := by simpa using typed.1.1
  have hLive0 : LiveValue h v0 := fun l hp => live l (.root (by simp [hArgs]) hp)
  have hLive1 : LiveValue h v1 := fun l hp => live l (.root (by simp [hArgs]) hp)
  obtain ⟨c0, x, hC0, hR0⟩ := first hBoth.1 hLive0
  obtain ⟨c1, y, hC1, hR1⟩ := second hBoth.2 hLive1
  have hVal0 : SpecValueRel am (.word32 wL) v0 := by
    have := vals.2 0 (by simp)
    simpa [hArgs] using this
  have hVal1 : SpecValueRel am (.word32 wR) v1 := by
    have := vals.2 1 (by simp)
    simpa [hArgs] using this
  have hGot : contents h q.args = some [c0, c1] := by simp [contents, hArgs, hC0, hC1]
  have hRun : fn2 f [c0, c1] = some (Leaf.give (f x y)) := by simp [fn2, fn2?, hR0, hR1]
  have hLeafEq : tableHostIn mod op.declName #[.word32 wL, .word32 wR] s world =
      leafHostIn mod scalarTable q.name #[.word32 wL, .word32 wR] s world := by
    simp [tableHostIn, op.not_read, ← hName]
  have hDirect : leafHostIn mod scalarTable q.name #[.word32 wL, .word32 wR] s world =
      answerIn s world (Leaf.give (f x y)) := by
    obtain ⟨same, lent'⟩ := arguments_eq memRel.heap (fun _ mem => LiveArgs.value live mem) bound vals
    have hFit : hasType (Leaf.give (f x y)) .tobject = true := by
      have hM : ∀ c, (build h c).2.matchesType .tobject = hasType c .tobject := fun c => by cases c <;> rfl
      rw [← hM]; exact hObj h (f x y)
    unfold leafHostIn scalarTable
    simp only [found, ← params, result, mode, same, lent', hGot, hName ▸ hRow,
      Bind.bind, Option.bind, hRun, Leaf.allowed, res, Option.any_some, lent, owned, hFit,
      show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl, Bool.and_self, ↓reduceIte]
  exact ⟨h, am, v0, v1, c0, c1, x, y, memRel, hVal0, hVal1, hLive0, hLive1, hC0, hC1, hR0, hR1,
    hLeafEq.trans hDirect⟩

private theorem setHeap_clearFailure_replaceRuntime_trace
    {a : Store Host} {s' : MemoryState} {rest : ReleasedBlockIndex}
    {e : ConcreteExternalEvent} (hClean : a.host.failure? = none) :
    replaceRuntime (setHeap (clearFailure a) s' rest)
      { (setHeap (clearFailure a) s' rest).host.runtime with
        trace := (setHeap (clearFailure a) s' rest).host.runtime.trace.push e } =
    replaceRuntime a
      { a.host.runtime with
        heap := { s' with released := rest },
        trace := a.host.runtime.trace.push e } := by
  cases a with
  | mk globals gIds fIds mem extraMems mCaps mIds dSegs tabs tIds eSegs eVals tagIds exns gcHeap host =>
    cases host with
    | mk rt ext disp desc fail =>
      simp only at hClean
      subst hClean
      rfl

private theorem clearFailure_eq_self {a : Store Host} (hClean : a.host.failure? = none) :
    clearFailure a = a := by
  cases a with
  | mk globals gIds fIds mem extraMems mCaps mIds dSegs tabs tIds eSegs eVals tagIds exns gcHeap host =>
    cases host with
    | mk rt ext disp desc fail =>
      simp only at hClean
      subst hClean
      rfl

private theorem answerIn_leafInt_eq (s : MemoryState) (world : Nat) (res : Int) :
    answerIn s world (Leaf.give res) =
      if WordSize.bits32.isSmallInt res then
        .ok (.word32 (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload res)
          (smallInt_bound res))) s world none
      else
        Primitives.place "allocate a primitive result" (cellBytes (.integer res))
          (allocateInteger · res) s world := by
  unfold Leaf.give instLeafInt
  dsimp only
  split <;> rfl

private theorem answerIn_leafNat_eq (s : MemoryState) (world : Nat) (res : Nat) :
    answerIn s world (Leaf.give res) =
      if h : res ≤ maxImmediatePayload then
        .ok (.word32 (Word32.encodeImmediate res h)) s world none
      else
        Primitives.place "allocate a primitive result" (cellBytes (.natural res))
          (allocateNatural · res) s world := by
  by_cases h : res ≤ maxImmediatePayload <;> simp [Leaf.give, h, answerIn, answer, allocateLeaf]

private theorem decodePhysicalLanes_not_runtime {idx : Nat} {ks : List AbiKind}
    {vs : List Wasm.Value} {err : HostFailure}
    (hD : decodePhysicalLanes idx ks vs = .error err) (t : ConcreteTrap) :
    err ≠ .runtime t := by
  induction ks generalizing idx vs err with
  | nil =>
    cases vs with
    | nil => simp [decodePhysicalLanes] at hD
    | cons _ _ =>
      simp only [decodePhysicalLanes, Except.error.injEq] at hD
      subst hD; intro h; cases h
  | cons k0 ks ih =>
    cases vs with
    | nil =>
      simp only [decodePhysicalLanes, Except.error.injEq] at hD
      subst hD; intro h; cases h
    | cons v0 vs =>
      simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hD
      cases h1 : decodePhysicalLane k0 v0 with
      | error e1 =>
        rw [h1] at hD
        cases e1 with
        | runtime _ =>
          unfold decodePhysicalLane at h1
          split at h1 <;> cases h1
        | _ =>
          simp only [Except.error.injEq] at hD
          rw [← hD]; intro h; cases h
      | ok l0 =>
        simp only [h1] at hD
        cases h2 : decodePhysicalLanes (idx + 1) ks vs with
        | error e2 =>
          simp only [h2, Except.error.injEq] at hD
          subst hD; exact ih h2
        | ok _ => simp [h2, pure, Except.pure] at hD

/-- Unified `LinkerCall.operation_helper` bridge for any `Int`-returning clean op
(`Int.neg`, `Int.add`, `Int.sub`) — handles BOTH observing AND bounded modes! -/
private theorem operation_of_intOutcome {V : Type} {mod : Spec.Module} {tables : ClosureTables}
    {m n : Wasm.Module} {env env' : HostEnv Host}
    {start g l i : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {imp : Wasm.ImportDecl} {fn : Wasm.Function} {o : ExternalOperation}
    (store : HelperStore (typedTarget mod tables (tableHostIn mod)) n start g dispatch descriptors R view full ends)
    (mode : Mode n env env' g R cut ends)
    (hClosed : n.imports = []) (hEmitted : Emitted n) (hFound : n.funcs[i]? = some fn)
    (hImpAt : m.imports[l]? = some imp) (hImpRes : imp.results.length = 1)
    (hEnvAt : env.funcs[l]? = some (externalFn o .tobject))
    (hOrd : o.isPanicCore = false)
    (hStep : ∀ {a : Store Host} {b : Store Unit} {args : List Wasm.Value} {lanes : List LaneValue}
        {tail : List Wasm.Value},
      R a b →
      decodePhysicalLanes 0 o.signature.params.toList args = .ok lanes →
      TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap →
      ∃ res : Int,
        tableHostIn mod o.name (lanes.toArray.map ConcreteValue.ofLaneValue)
          a.host.runtime.heap a.host.runtime.world = answerIn a.host.runtime.heap a.host.runtime.world (Leaf.give res) ∧
        IntOpOutcome n R view full g a b res
          (fun b' wOut =>
            Wasm.TerminatesWith {} n i b (args.reverse ++ tail)
              (fun final out => final = b' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
          (∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n i b (args.reverse ++ tail) {} =
              .Trap (setFrontierStore b g oomFrontierMark) "unreachable")) :
    Operation m n env' R view cut ends z l [.call i] := by
  obtain ⟨hf', hEnvAt', hRetMode, hTrapMode⟩ := mode.row hEnvAt
  refine operation_helper hClosed hEmitted hFound hImpAt hEnvAt' ?_ ?_
  · intro a a' b args vs tail rel hInv'
    obtain ⟨hInv, hBoundOrCut⟩ := hRetMode rel hInv'
    unfold externalFn externalStep at hInv; dsimp only at hInv
    cases hDec : decodePhysicalLanes 0 o.signature.params.toList args with
    | error _ => rw [hDec] at hInv; simp [trap] at hInv
    | ok lanes =>
      rw [hDec] at hInv; dsimp only at hInv
      cases hCallInv : a.host.externals.invoke (concreteExternalRequest o .tobject lanes.toArray)
          a.host.runtime with
      | error _ => rw [hCallInv] at hInv; simp [trap] at hInv
      | ok pair =>
        obtain ⟨rt', resLane⟩ := pair
        rw [hCallInv] at hInv; dsimp only at hInv
        split at hInv
        · simp only [Wasm.HostResult.Return.injEq] at hInv
          obtain ⟨rfl, rfl⟩ := hInv
          unfold ConcreteExternalImpl.invoke at hCallInv
          cases hCall : a.host.externals.call (concreteExternalRequest o .tobject lanes.toArray)
              a.host.runtime with
          | error _ => rw [hCall] at hCallInv; simp at hCallInv
          | ok resp =>
            rw [hCall] at hCallInv
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCallInv
            obtain ⟨rfl, rfl⟩ := hCallInv
            rw [store.pinned rel] at hCall
            simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true, ↓reduceIte,
              ExternalOracleReply] at hCall
            by_cases hHere : TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap
            · simp only [typedTarget, hHere, ↓reduceIte] at hCall
              obtain ⟨res, hTgt, hOut⟩ := hStep (tail := tail) rel hDec hHere
              rw [hTgt] at hCall
              have hObsNone : ∀ (e : ConcreteExternalEvent),
                  e.isPanicCore = false → e.name = o.name → e.args = lanes.toArray →
                  e.heapBefore = a.host.runtime.heap → e.worldBefore = a.host.runtime.world →
                  hostedServices.observe (typedTarget mod tables (tableHostIn mod)) e = none := by
                intro e hP hN hA hH hW
                simp only [hostedServices, hP, Bool.false_eq_true, ↓reduceIte, hN, hA, hH, hW,
                  typedTarget, hHere, hTgt, answerIn_leafInt_eq]
                by_cases hS : WordSize.bits32.isSmallInt res = true
                · simp [hS]
                · simp only [hS, Bool.false_eq_true, ↓reduceIte, Primitives.place]
                  cases allocateIn (allocateInteger · res) a.host.runtime.heap.released a.host.runtime.heap with
                  | ok _ => rfl
                  | error _ =>
                    dsimp only
                    by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor < cellBytes (.integer res) <;>
                      simp [hLack]
              have hObsEv : hostedServices.observe (typedTarget mod tables (tableHostIn mod))
                  { name := o.name,
                    paramKinds := o.signature.params, resultKind := .tobject, args := lanes.toArray,
                    result := resp.value, heapBefore := a.host.runtime.heap,
                    worldBefore := a.host.runtime.world, worldAfter := resp.world, isPanicCore := false } = none :=
                hObsNone _ rfl rfl rfl rfl rfl
              rw [answerIn_leafInt_eq] at hCall
              rcases hOut with ⟨hSmall, hRun⟩ | ⟨hBig, s', rest, addr, b', hAllocOk, hRel', hRun⟩ |
                  ⟨hBig, hCLt, hNoRoom, hFull, hView, hTrap⟩
              · rw [ite_eq_left hSmall] at hCall
                cases hCall
                have hRelAfter : R (replaceRuntime a
                    { a.host.runtime with
                      trace := a.host.runtime.trace.push
                        { name := o.name,
                          paramKinds := o.signature.params, resultKind := .tobject, args := lanes.toArray,
                          result := (ConcreteValue.word32 (Word32.encodeImmediate
                            (WordSize.bits32.encodeSmallIntPayload res) (smallInt_bound res))).toLaneValue,
                          heapBefore := a.host.runtime.heap,
                          worldBefore := a.host.runtime.world, worldAfter := a.host.runtime.world,
                          isPanicCore := false } }) b :=
                  store.silent rel (by simpa using hObsEv)
                left
                obtain ⟨N, hN⟩ := hRun
                refine ⟨N, fun fuel hFuel => ?_⟩
                obtain ⟨out, b'', hExec, rfl, rfl⟩ := hN fuel hFuel
                refine ⟨_, _, hExec, by simp [hImpRes, ConcreteValue.toLaneValue, physicalOfLane], ?_⟩
                simpa [hOrd, ConcreteRuntimeState.applyExternalResponse, concreteExternalRequest,
                  ConcreteExternalRequest.event] using hRelAfter
              · rw [ite_eq_right (by rw [hBig]; decide)] at hCall
                unfold Primitives.place at hCall
                rw [hAllocOk] at hCall
                cases hCall
                have hRelAfter := store.silent hRel' (by simpa using hObsEv)
                rw [setHeap_clearFailure_replaceRuntime_trace (store.clean rel)] at hRelAfter
                left
                obtain ⟨N, hN⟩ := hRun
                refine ⟨N, fun fuel hFuel => ?_⟩
                obtain ⟨out, b'', hExec, rfl, rfl⟩ := hN fuel hFuel
                refine ⟨_, _, hExec, by simp [hImpRes, ConcreteValue.toLaneValue, physicalOfLane], ?_⟩
                simpa [hOrd, ConcreteRuntimeState.applyExternalResponse, concreteExternalRequest,
                  ConcreteExternalRequest.event] using hRelAfter
              · rw [ite_eq_right (by rw [hBig]; decide)] at hCall
                unfold Primitives.place at hCall
                cases hAl : allocateIn (allocateInteger · res) a.host.runtime.heap.released a.host.runtime.heap with
                | error _ =>
                  rw [hAl] at hCall; dsimp only at hCall
                  by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor < cellBytes (.integer res) <;>
                    simp [hLack] at hCall
                | ok triple =>
                  obtain ⟨s1, rest1, addr1⟩ := triple
                  rw [hAl] at hCall
                  cases hCall
                  obtain ⟨_, _, _, _, _, _, _, _, hMemRelF, _⟩ := hHere
                  have hBump := allocateInteger_bump_of_takeNone hMemRelF.heap.frontier hCLt hNoRoom.1 hAl
                  have hCut : cut (setFrontierStore b g oomFrontierMark) :=
                    alloc_oom_forces_cut hNoRoom.2
                      (by simpa [replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using hBump.2)
                      hBoundOrCut
                  obtain ⟨N, hN⟩ := hTrap
                  exact .inr ⟨N, setFrontierStore b g oomFrontierMark, "unreachable", hN N (Nat.le_refl _), hCut, hView⟩
            · simp only [typedTarget, hHere, ↓reduceIte] at hCall
              cases hCall
        · simp [trap] at hInv
  · intro a a' b args tail msg rel hInv' hEnded
    obtain ⟨hInv, hCut⟩ := hTrapMode rel hInv' hEnded
    have hExh := store.exhausted a' hEnded
    unfold externalFn externalStep at hInv; dsimp only at hInv
    cases hDec : decodePhysicalLanes 0 o.signature.params.toList args with
    | error err =>
      rw [hDec] at hInv; simp only [trap, Wasm.HostResult.Trap.injEq] at hInv
      obtain ⟨rfl, _⟩ := hInv
      rcases hExh with ⟨_, hBad⟩ | ⟨_, hBad⟩
      · exact (decodePhysicalLanes_not_runtime hDec _ (Option.some.inj hBad)).elim
      · exact (decodePhysicalLanes_not_runtime hDec _ (Option.some.inj hBad)).elim
    | ok lanes =>
      rw [hDec] at hInv; dsimp only at hInv
      cases hCallInv : a.host.externals.invoke (concreteExternalRequest o .tobject lanes.toArray)
          a.host.runtime with
      | ok pair =>
        obtain ⟨rt', resLane⟩ := pair
        rw [hCallInv] at hInv; dsimp only at hInv
        split at hInv
        · cases hInv
        · simp only [trap, Wasm.HostResult.Trap.injEq] at hInv
          obtain ⟨rfl, _⟩ := hInv
          simp [HostedExhausted] at hExh
      | error fail =>
        rw [hCallInv] at hInv
        simp only [trap, Wasm.HostResult.Trap.injEq] at hInv
        obtain ⟨rfl, _⟩ := hInv
        unfold ConcreteExternalImpl.invoke at hCallInv
        cases hCall : a.host.externals.call (concreteExternalRequest o .tobject lanes.toArray)
            a.host.runtime with
        | ok _ => rw [hCall] at hCallInv; simp [Bind.bind, Except.bind, pure, Except.pure] at hCallInv
        | error fail' =>
          rw [hCall] at hCallInv
          simp only [Bind.bind, Except.bind, Except.error.injEq] at hCallInv
          subst hCallInv
          rw [store.pinned rel] at hCall
          simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true, ↓reduceIte,
            ExternalOracleReply] at hCall
          by_cases hHere : TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue)
              a.host.runtime.heap
          · simp only [typedTarget, hHere, ↓reduceIte] at hCall
            obtain ⟨res, hTgt, hOut⟩ := hStep (tail := tail) rel hDec hHere
            rw [hTgt, answerIn_leafInt_eq] at hCall
            rcases hOut with ⟨hSmall, _⟩ | ⟨hBig, _, _, _, _, hAllocOk, _, _⟩ |
                ⟨hBig, _, _, _, hView, hTrap⟩
            · rw [ite_eq_left hSmall] at hCall; cases hCall
            · rw [ite_eq_right (by rw [hBig]; decide)] at hCall
              unfold Primitives.place at hCall; rw [hAllocOk] at hCall; cases hCall
            · obtain ⟨N, hN⟩ := hTrap
              exact ⟨N, setFrontierStore b g oomFrontierMark, "unreachable", hN N (Nat.le_refl _), hCut, hView⟩
          · simp only [typedTarget, hHere, ↓reduceIte] at hCall
            cases hCall
            simp [HostedExhausted, ConcreteError.toTrap] at hExh

/-- Unified `LinkerCall.operation_helper` bridge for `Int.natAbs` (`Nat`-returning op) —
handles BOTH observing AND bounded modes! -/
private theorem operation_of_natOutcome {V : Type} {mod : Spec.Module} {tables : ClosureTables}
    {m n : Wasm.Module} {env env' : HostEnv Host}
    {start g l i : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {imp : Wasm.ImportDecl} {fn : Wasm.Function} {o : ExternalOperation}
    (store : HelperStore (typedTarget mod tables (tableHostIn mod)) n start g dispatch descriptors R view full ends)
    (mode : Mode n env env' g R cut ends)
    (hClosed : n.imports = []) (hEmitted : Emitted n) (hFound : n.funcs[i]? = some fn)
    (hImpAt : m.imports[l]? = some imp) (hImpRes : imp.results.length = 1)
    (hEnvAt : env.funcs[l]? = some (externalFn o .tobject))
    (hOrd : o.isPanicCore = false)
    (hStep : ∀ {a : Store Host} {b : Store Unit} {args : List Wasm.Value} {lanes : List LaneValue}
        {tail : List Wasm.Value},
      R a b →
      decodePhysicalLanes 0 o.signature.params.toList args = .ok lanes →
      TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap →
      ∃ res : Nat,
        tableHostIn mod o.name (lanes.toArray.map ConcreteValue.ofLaneValue)
          a.host.runtime.heap a.host.runtime.world = answerIn a.host.runtime.heap a.host.runtime.world (Leaf.give res) ∧
        CleanNatOutcome n R view full g a b res
          (fun b' wOut =>
            Wasm.TerminatesWith {} n i b (args.reverse ++ tail)
              (fun final out => final = b' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
          (∃ N, ∀ fuel ≥ N,
            Wasm.run fuel n i b (args.reverse ++ tail) {} =
              .Trap (setFrontierStore b g oomFrontierMark) "unreachable")) :
    Operation m n env' R view cut ends z l [.call i] := by
  obtain ⟨hf', hEnvAt', hRetMode, hTrapMode⟩ := mode.row hEnvAt
  refine operation_helper hClosed hEmitted hFound hImpAt hEnvAt' ?_ ?_
  · intro a a' b args vs tail rel hInv'
    obtain ⟨hInv, hBoundOrCut⟩ := hRetMode rel hInv'
    unfold externalFn externalStep at hInv; dsimp only at hInv
    cases hDec : decodePhysicalLanes 0 o.signature.params.toList args with
    | error _ => rw [hDec] at hInv; simp [trap] at hInv
    | ok lanes =>
      rw [hDec] at hInv; dsimp only at hInv
      cases hCallInv : a.host.externals.invoke (concreteExternalRequest o .tobject lanes.toArray)
          a.host.runtime with
      | error _ => rw [hCallInv] at hInv; simp [trap] at hInv
      | ok pair =>
        obtain ⟨rt', resLane⟩ := pair
        rw [hCallInv] at hInv; dsimp only at hInv
        split at hInv
        · simp only [Wasm.HostResult.Return.injEq] at hInv
          obtain ⟨rfl, rfl⟩ := hInv
          unfold ConcreteExternalImpl.invoke at hCallInv
          cases hCall : a.host.externals.call (concreteExternalRequest o .tobject lanes.toArray)
              a.host.runtime with
          | error _ => rw [hCall] at hCallInv; simp at hCallInv
          | ok resp =>
            rw [hCall] at hCallInv
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCallInv
            obtain ⟨rfl, rfl⟩ := hCallInv
            rw [store.pinned rel] at hCall
            simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true, ↓reduceIte,
              ExternalOracleReply] at hCall
            by_cases hHere : TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap
            · simp only [typedTarget, hHere, ↓reduceIte] at hCall
              obtain ⟨res, hTgt, hOut⟩ := hStep (tail := tail) rel hDec hHere
              rw [hTgt] at hCall
              have hObsNone : ∀ (e : ConcreteExternalEvent),
                  e.isPanicCore = false → e.name = o.name → e.args = lanes.toArray →
                  e.heapBefore = a.host.runtime.heap → e.worldBefore = a.host.runtime.world →
                  hostedServices.observe (typedTarget mod tables (tableHostIn mod)) e = none := by
                intro e hP hN hA hH hW
                simp only [hostedServices, hP, Bool.false_eq_true, ↓reduceIte, hN, hA, hH, hW,
                  typedTarget, hHere, hTgt, answerIn_leafNat_eq]
                by_cases hS : res ≤ maxImmediatePayload
                · simp [hS]
                · simp only [hS, ↓reduceDIte, Primitives.place]
                  cases allocateIn (allocateNatural · res) a.host.runtime.heap.released a.host.runtime.heap with
                  | ok _ => rfl
                  | error _ =>
                    dsimp only
                    by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor < cellBytes (.natural res) <;>
                      simp [hLack]
              have hObsEv : hostedServices.observe (typedTarget mod tables (tableHostIn mod))
                  { name := o.name,
                    paramKinds := o.signature.params, resultKind := .tobject, args := lanes.toArray,
                    result := resp.value, heapBefore := a.host.runtime.heap,
                    worldBefore := a.host.runtime.world, worldAfter := resp.world, isPanicCore := false } = none :=
                hObsNone _ rfl rfl rfl rfl rfl
              rw [answerIn_leafNat_eq] at hCall
              rcases hOut with ⟨hFits, hRun⟩ | ⟨hLarge, s', rest, addr, b', hAllocOk, hRel', hRun⟩ |
                  ⟨hLarge, hCLt, hNoRoom, hFull, hView, hTrap⟩
              · rw [dite_eq_left hFits] at hCall
                cases hCall
                have hRelAfter : R (replaceRuntime a
                    { a.host.runtime with
                      trace := a.host.runtime.trace.push
                        { name := o.name,
                          paramKinds := o.signature.params, resultKind := .tobject, args := lanes.toArray,
                          result := (ConcreteValue.word32 (Word32.encodeImmediate res hFits)).toLaneValue,
                          heapBefore := a.host.runtime.heap,
                          worldBefore := a.host.runtime.world, worldAfter := a.host.runtime.world,
                          isPanicCore := false } }) b :=
                  store.silent rel (by simpa using hObsEv)
                left
                obtain ⟨N, hN⟩ := hRun
                refine ⟨N, fun fuel hFuel => ?_⟩
                obtain ⟨out, b'', hExec, rfl, rfl⟩ := hN fuel hFuel
                refine ⟨_, _, hExec, by simp [hImpRes, ConcreteValue.toLaneValue, physicalOfLane], ?_⟩
                simpa [hOrd, ConcreteRuntimeState.applyExternalResponse, concreteExternalRequest,
                  ConcreteExternalRequest.event] using hRelAfter
              · rw [dite_eq_right (Nat.not_le_of_gt hLarge)] at hCall
                unfold Primitives.place at hCall
                rw [hAllocOk] at hCall
                cases hCall
                have hRelAfter := store.silent hRel' (by simpa using hObsEv)
                rw [setHeap_clearFailure_replaceRuntime_trace (store.clean rel)] at hRelAfter
                left
                obtain ⟨N, hN⟩ := hRun
                refine ⟨N, fun fuel hFuel => ?_⟩
                obtain ⟨out, b'', hExec, rfl, rfl⟩ := hN fuel hFuel
                refine ⟨_, _, hExec, by simp [hImpRes, ConcreteValue.toLaneValue, physicalOfLane], ?_⟩
                simpa [hOrd, ConcreteRuntimeState.applyExternalResponse, concreteExternalRequest,
                  ConcreteExternalRequest.event] using hRelAfter
              · rw [dite_eq_right (Nat.not_le_of_gt hLarge)] at hCall
                unfold Primitives.place at hCall
                cases hAl : allocateIn (allocateNatural · res) a.host.runtime.heap.released a.host.runtime.heap with
                | error _ =>
                  rw [hAl] at hCall; dsimp only at hCall
                  by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor < cellBytes (.natural res) <;>
                    simp [hLack] at hCall
                | ok triple =>
                  obtain ⟨s1, rest1, addr1⟩ := triple
                  rw [hAl] at hCall
                  cases hCall
                  obtain ⟨_, _, _, _, _, _, _, _, hMemRelF, _⟩ := hHere
                  have hBump := allocateNatural_bump_of_takeNone hMemRelF.heap.frontier hLarge hCLt hNoRoom.1 hAl
                  have hCut : cut (setFrontierStore b g oomFrontierMark) :=
                    alloc_oom_forces_cut hNoRoom.2
                      (by simpa [replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using hBump.2)
                      hBoundOrCut
                  obtain ⟨N, hN⟩ := hTrap
                  exact .inr ⟨N, setFrontierStore b g oomFrontierMark, "unreachable", hN N (Nat.le_refl _), hCut, hView⟩
            · simp only [typedTarget, hHere, ↓reduceIte] at hCall
              cases hCall
        · simp [trap] at hInv
  · intro a a' b args tail msg rel hInv' hEnded
    obtain ⟨hInv, hCut⟩ := hTrapMode rel hInv' hEnded
    have hExh := store.exhausted a' hEnded
    unfold externalFn externalStep at hInv; dsimp only at hInv
    cases hDec : decodePhysicalLanes 0 o.signature.params.toList args with
    | error err =>
      rw [hDec] at hInv; simp only [trap, Wasm.HostResult.Trap.injEq] at hInv
      obtain ⟨rfl, _⟩ := hInv
      rcases hExh with ⟨_, hBad⟩ | ⟨_, hBad⟩
      · exact (decodePhysicalLanes_not_runtime hDec _ (Option.some.inj hBad)).elim
      · exact (decodePhysicalLanes_not_runtime hDec _ (Option.some.inj hBad)).elim
    | ok lanes =>
      rw [hDec] at hInv; dsimp only at hInv
      cases hCallInv : a.host.externals.invoke (concreteExternalRequest o .tobject lanes.toArray)
          a.host.runtime with
      | ok pair =>
        obtain ⟨rt', resLane⟩ := pair
        rw [hCallInv] at hInv; dsimp only at hInv
        split at hInv
        · cases hInv
        · simp only [trap, Wasm.HostResult.Trap.injEq] at hInv
          obtain ⟨rfl, _⟩ := hInv
          simp [HostedExhausted] at hExh
      | error fail =>
        rw [hCallInv] at hInv
        simp only [trap, Wasm.HostResult.Trap.injEq] at hInv
        obtain ⟨rfl, _⟩ := hInv
        unfold ConcreteExternalImpl.invoke at hCallInv
        cases hCall : a.host.externals.call (concreteExternalRequest o .tobject lanes.toArray)
            a.host.runtime with
        | ok _ => rw [hCall] at hCallInv; simp [Bind.bind, Except.bind, pure, Except.pure] at hCallInv
        | error fail' =>
          rw [hCall] at hCallInv
          simp only [Bind.bind, Except.bind, Except.error.injEq] at hCallInv
          subst hCallInv
          rw [store.pinned rel] at hCall
          simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true, ↓reduceIte,
            ExternalOracleReply] at hCall
          by_cases hHere : TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue)
              a.host.runtime.heap
          · simp only [typedTarget, hHere, ↓reduceIte] at hCall
            obtain ⟨res, hTgt, hOut⟩ := hStep (tail := tail) rel hDec hHere
            rw [hTgt, answerIn_leafNat_eq] at hCall
            rcases hOut with ⟨hFits, _⟩ | ⟨hLarge, _, _, _, _, hAllocOk, _, _⟩ |
                ⟨hLarge, _, _, _, hView, hTrap⟩
            · rw [dite_eq_left hFits] at hCall; cases hCall
            · rw [dite_eq_right (Nat.not_le_of_gt hLarge)] at hCall
              unfold Primitives.place at hCall; rw [hAllocOk] at hCall; cases hCall
            · obtain ⟨N, hN⟩ := hTrap
              exact ⟨N, setFrontierStore b g oomFrontierMark, "unreachable", hN N (Nat.le_refl _), hCut, hView⟩
          · simp only [typedTarget, hHere, ↓reduceIte] at hCall
            cases hCall
            simp [HostedExhausted, ConcreteError.toTrap] at hExh

/-- **Unconditional `Operates tableHostIn`** for any single clean `Int` op `op : CleanIntOp`! -/
theorem opOperates (op : CleanIntOp) :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ OpTyped op m n)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ n = op.declName ∧
        IntArithHelper n f ∧ p = intArithTargetCode n ∧ fs = [f])
      (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made _ _ n T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, opTyped⟩ := covered
  have hNmEq : nm = op.declName := opTyped.1
  subst hNmEq
  have key : row.key = .external op.declName := by
    have eq' : targetOf art.source row = .declaration op.declName := eq
    unfold targetOf at eq'
    split at eq'
    · next k => cases eq'; exact k
    · cases eq'
  have teq : t = .declaration op.declName := eq
  rw [teq] at made
  obtain ⟨_, f, e, _, hHelper, hCall, rfl⟩ := made
  cases e
  have hFnEq : f = op.helperFn := by
    cases op <;> simpa [CleanIntOp.declName, CleanIntOp.helperFn, IntArithHelper] using hHelper
  subst hFnEq
  have hCallCode : c (.declaration op.declName) = [.call (.declaration op.helperFn.name)] := by
    rw [hCall]; cases op <;> rfl
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit hCallCode
  obtain ⟨k, actualFn, atIndex, memK, eqK, adaptK, funcK⟩ := decoded_func_of_callIndex site.bytes idx
  have hKept := compiled_intArithCore_ships site.compiled
  have hInBig : op.helperFn ∈ intArithNumericHelpers ++ intArithBigHelpers := by
    cases op <;> simp [CleanIntOp.helperFn, intArithBigHelpers]
  obtain ⟨hSameFn, hSameMem, hSameRel⟩ := hKept op.helperFn hInBig ⟨k, memK, eqK⟩
  obtain ⟨_, atIndex', sameHead⟩ :=
    HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed hSameMem hSameRel idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨types, resOpt, hostRow, hMeta, hResRow, _, hHostAt, hHostFn⟩ :=
    Concrete.resolveHostsIn_external_at site.resolved orig key
  have hMemImp : row ∈ art.source.imports := by
    rw [← site.imports.same]; exact Array.mem_of_getElem? orig
  obtain ⟨hSigParams, hSigResults, hNotPanic⟩ :=
    opTyped.importSig site.program.accepted site.compiled hMemImp key
  have hResSome : resOpt = some .tobject := by
    have hEq := hResRow.symm.trans hSigResults
    cases resOpt with
    | none => simp at hEq
    | some rk => simpa using hEq
  subst hResSome
  have hOrd : types.isPanicCore = false := hNotPanic types hMeta
  let o : ExternalOperation := {
    name := op.declName, paramTypes := types.params, resultType := types.result,
    signature := row.signature, isPanicCore := types.isPanicCore }
  have hEnvAt : hosts.env.funcs[l]? = some (externalFn o .tobject) := by
    change (hosts.hosts.map (·.function))[l]? = _
    rw [List.getElem?_map, hHostAt]; simp only [Option.map_some, hHostFn]; rfl
  have hImpRes : imp.results.length = 1 := by
    obtain ⟨_, _, hModEq⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
    have hMap : hosted.adapted.wasmModule.imports =
        hosted.symbolic.imports.toList.map FirTalos.importDecl :=
      congrArg Wasm.Module.imports hModEq
    rw [hMap, List.getElem?_map, Array.getElem?_toList, orig] at at_
    cases Option.some.inj at_
    simp [FirTalos.importDecl, hSigResults]
  have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
  have hEmitted : Emitted n := BinaryModel.translated_emitted site.bytes
  have hBaseStart : heapBase ≤ start := store.allocating.startBase
  cases op with
  | natAbs =>
    obtain ⟨inst⟩ := natAbsInstalled_of_compiled site.compiled site.bytes site.frontier ⟨k, memK, eqK⟩
    have hIdxEq : inst.natAbsIdx = i := Option.some.inj (inst.natAbsAt.symm.trans idx)
    refine operation_of_natOutcome store mode hClosed hEmitted funcK at_ hImpRes hEnvAt hOrd ?_
    intro a b args lanes tail rel hDec hHere
    have hDec1 : decodePhysicalLanes 0 [.tobject] args = .ok lanes := by
      simpa [o, hSigParams, CleanIntOp.isUnary] using hDec
    obtain ⟨w, rfl, rfl⟩ := decodePhysicalLanes_one_tobject hDec1
    obtain ⟨h, am, v0, c0, x, hMemRelT, hVal0, hLive0, hC0, hR0, hTgt⟩ :=
      decode_tableHostIn_unary (op := .natAbs) (f := Int.natAbs) (S := .int)
        site.program opTyped.2 reads_int rfl rfl rfl leafGive_nat_matches
        (by simpa [o, ConcreteValue.ofLaneValue] using hHere)
    obtain ⟨tMem, hResMem, hMirr⟩ := (store.allocating.store rel).memory
    obtain ⟨hRep, hLiveBlk, hCntSafe⟩ := liveIntBlock_of_specValueRel hMirr hBaseStart hResMem
      hMemRelT hVal0 hLive0 (content_readInt_elim hC0 hR0)
    have hRef := intNatAbs_allocating_refines inst store.allocating rel hResMem hRep hLiveBlk hCntSafe (tail := tail)
    rw [hIdxEq] at hRef
    exact ⟨Int.natAbs x, by simpa [o, ConcreteValue.ofLaneValue] using hTgt, hRef⟩
  | neg =>
    have hCBThere := coreCallee_trans site.bytes hKept ResidentBigNumeric.intNegFunction
      ResidentBigNumeric.integerCombineName hInBig ⟨k, memK, eqK⟩ (by decide +kernel)
    obtain ⟨inst⟩ := intCombineInstalled_of_compiled site.compiled site.bytes site.frontier hCBThere
    refine operation_of_intOutcome store mode hClosed hEmitted funcK at_ hImpRes hEnvAt hOrd ?_
    intro a b args lanes tail rel hDec hHere
    have hDec1 : decodePhysicalLanes 0 [.tobject] args = .ok lanes := by
      simpa [o, hSigParams, CleanIntOp.isUnary] using hDec
    obtain ⟨w, rfl, rfl⟩ := decodePhysicalLanes_one_tobject hDec1
    obtain ⟨h, am, v0, c0, x, hMemRelT, hVal0, hLive0, hC0, hR0, hTgt⟩ :=
      decode_tableHostIn_unary (op := .neg) (f := Int.neg) (S := .int)
        site.program opTyped.2 reads_int rfl rfl rfl leafGive_int_matches
        (by simpa [o, ConcreteValue.ofLaneValue] using hHere)
    obtain ⟨tMem, hResMem, hMirr⟩ := (store.allocating.store rel).memory
    obtain ⟨hRep, hLiveBlk, hCntSafe⟩ := liveIntBlock_of_specValueRel hMirr hBaseStart hResMem
      hMemRelT hVal0 hLive0 (content_readInt_elim hC0 hR0)
    have hRef := intNeg_allocating_refines inst sameHead adaptK funcK store.allocating rel hResMem
      hRep hLiveBlk hCntSafe (tail := tail)
    exact ⟨Int.neg x, by simpa [o, ConcreteValue.ofLaneValue] using hTgt, hRef⟩
  | add =>
    have hCBThere := coreCallee_trans site.bytes hKept ResidentBigNumeric.intAddFunction
      ResidentBigNumeric.integerCombineName hInBig ⟨k, memK, eqK⟩ (by decide +kernel)
    obtain ⟨inst⟩ := intCombineInstalled_of_compiled site.compiled site.bytes site.frontier hCBThere
    refine operation_of_intOutcome store mode hClosed hEmitted funcK at_ hImpRes hEnvAt hOrd ?_
    intro a b args lanes tail rel hDec hHere
    have hDec2 : decodePhysicalLanes 0 [.tobject, .tobject] args = .ok lanes := by
      simpa [o, hSigParams, CleanIntOp.isUnary] using hDec
    obtain ⟨wL, wR, rfl, rfl⟩ := decodePhysicalLanes_two_tobject hDec2
    obtain ⟨h, am, v0, v1, c0, c1, x, y, hMemRelT, hVal0, hVal1, hLive0, hLive1, hC0, hC1, hR0, hR1, hTgt⟩ :=
      decode_tableHostIn_binary (op := .add) (f := Int.add) (S := .int) (T := .int)
        site.program opTyped.2 reads_int reads_int rfl rfl rfl leafGive_int_matches
        (by simpa [o, ConcreteValue.ofLaneValue] using hHere)
    obtain ⟨tMem, hResMem, hMirr⟩ := (store.allocating.store rel).memory
    obtain ⟨hRepL, hLiveL, hCntL⟩ := liveIntBlock_of_specValueRel hMirr hBaseStart hResMem
      hMemRelT hVal0 hLive0 (content_readInt_elim hC0 hR0)
    obtain ⟨hRepR, hLiveR, hCntR⟩ := liveIntBlock_of_specValueRel hMirr hBaseStart hResMem
      hMemRelT hVal1 hLive1 (content_readInt_elim hC1 hR1)
    have hRef := intAdd_allocating_refines inst sameHead adaptK funcK store.allocating rel hResMem
      hRepL hRepR hLiveL hLiveR hCntL hCntR (tail := tail)
    exact ⟨Int.add x y, by simpa [o, ConcreteValue.ofLaneValue] using hTgt, by simpa using hRef⟩
  | sub =>
    have hCBThere := coreCallee_trans site.bytes hKept ResidentBigNumeric.intSubFunction
      ResidentBigNumeric.integerCombineName hInBig ⟨k, memK, eqK⟩ (by decide +kernel)
    obtain ⟨inst⟩ := intCombineInstalled_of_compiled site.compiled site.bytes site.frontier hCBThere
    refine operation_of_intOutcome store mode hClosed hEmitted funcK at_ hImpRes hEnvAt hOrd ?_
    intro a b args lanes tail rel hDec hHere
    have hDec2 : decodePhysicalLanes 0 [.tobject, .tobject] args = .ok lanes := by
      simpa [o, hSigParams, CleanIntOp.isUnary] using hDec
    obtain ⟨wL, wR, rfl, rfl⟩ := decodePhysicalLanes_two_tobject hDec2
    obtain ⟨h, am, v0, v1, c0, c1, x, y, hMemRelT, hVal0, hVal1, hLive0, hLive1, hC0, hC1, hR0, hR1, hTgt⟩ :=
      decode_tableHostIn_binary (op := .sub) (f := Int.sub) (S := .int) (T := .int)
        site.program opTyped.2 reads_int reads_int rfl rfl rfl leafGive_int_matches
        (by simpa [o, ConcreteValue.ofLaneValue] using hHere)
    obtain ⟨tMem, hResMem, hMirr⟩ := (store.allocating.store rel).memory
    obtain ⟨hRepL, hLiveL, hCntL⟩ := liveIntBlock_of_specValueRel hMirr hBaseStart hResMem
      hMemRelT hVal0 hLive0 (content_readInt_elim hC0 hR0)
    obtain ⟨hRepR, hLiveR, hCntR⟩ := liveIntBlock_of_specValueRel hMirr hBaseStart hResMem
      hMemRelT hVal1 hLive1 (content_readInt_elim hC1 hR1)
    have hRef := intSub_allocating_refines inst sameHead adaptK funcK store.allocating rel hResMem
      hRepL hRepR hLiveL hLiveR hCntL hCntR (tail := tail)
    exact ⟨Int.sub x y, by simpa [o, ConcreteValue.ofLaneValue] using hTgt, hRef⟩

/-- **Unconditional `Operates tableHostIn`** for all 4 clean `Int` ops! -/
theorem operates :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ CleanIntTyped m n)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ IsCleanIntOp n ∧
        IntArithHelper n f ∧ p = intArithTargetCode n ∧ fs = [f])
      (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, op, opTyped⟩ := covered
  have hNmEq : nm = op.declName := opTyped.1
  subst hNmEq
  obtain ⟨n', f, eq', _, hHelper, hCode, hFs⟩ := made
  have hEqN : n' = op.declName := by
    have := eq.symm.trans eq'; cases this; rfl
  exact opOperates op site orig at_ ⟨op.declName, eq, opTyped⟩
    ⟨n', f, eq', hEqN, hHelper, hCode, hFs⟩ moved clean hit store mode

/-- Build an unconditional `HelperEntry tablePrimitives tableHostIn` for a single clean `Int` op. -/
noncomputable def opEntry (op : CleanIntOp) : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ OpTyped op m n
  owns t := ∃ n, t = .declaration n ∧ n = op.declName
  owned := fun ⟨n, eq, h⟩ => ⟨n, eq, h.1⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ n = op.declName ∧
    IntArithHelper n f ∧ p = intArithTargetCode n ∧ fs = [f]
  scratch _ := []
  reserved h := (List.not_mem_nil h).elim
  names := by rintro m n ⟨_, eq, h⟩; cases eq; rw [h.1]; exact op.not_flat
  ordinary := by
    rintro m n d attr ⟨_, eq, h⟩ found ext
    cases eq
    have hDecl := h.2
    cases hUn : op.isUnary with
    | true =>
      rw [hUn] at hDecl
      obtain ⟨d', attr', found', ext', hNotPanic, _⟩ := hDecl
      cases found.symm.trans found'; cases ext.symm.trans ext'; exact hNotPanic
    | false =>
      rw [hUn] at hDecl
      obtain ⟨d', attr', found', ext', hNotPanic, _⟩ := hDecl
      cases found.symm.trans found'; cases ext.symm.trans ext'; exact hNotPanic
  free := by
    rintro _ _ _ _ ⟨n, f, _, _, hHelper, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact intArith_free hHelper
  falls := by
    rintro _ _ _ _ ⟨n, f, _, rfl, _, rfl, _⟩
    exact intArith_falls
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact (opServed op).total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact (opServed op).related p t }
  installed := opInstalled op
  operates := opOperates op

/-- Unconditional `HelperEntry tablePrimitives tableHostIn` for `Int.natAbs`. -/
noncomputable def natAbsEntry : HelperEntry tablePrimitives tableHostIn := opEntry .natAbs

/-- Unconditional `HelperEntry tablePrimitives tableHostIn` for `Int.neg`. -/
noncomputable def negEntry : HelperEntry tablePrimitives tableHostIn := opEntry .neg

/-- Unconditional `HelperEntry tablePrimitives tableHostIn` for `Int.add`. -/
noncomputable def addEntry : HelperEntry tablePrimitives tableHostIn := opEntry .add

/-- Unconditional `HelperEntry tablePrimitives tableHostIn` for `Int.sub`. -/
noncomputable def subEntry : HelperEntry tablePrimitives tableHostIn := opEntry .sub

/-- **Unified unconditional `HelperEntry tablePrimitives tableHostIn` for all 4 clean borrowed-arg
`Int` arithmetic primitives (`Int.natAbs`, `Int.neg`, `Int.add`, `Int.sub`)** —
ZERO extra premises, covering arbitrary-precision immediate, 1-limb, and multi-limb operands
across free-list reuse, bump allocation, and marked OOM in both observing and bounded runs! -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ CleanIntTyped m n
  owns t := ∃ n, t = .declaration n ∧ IsCleanIntOp n
  owned := fun ⟨n, eq, op, h⟩ => ⟨n, eq, op, h.1.symm⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ IsCleanIntOp n ∧
    IntArithHelper n f ∧ p = intArithTargetCode n ∧ fs = [f]
  scratch _ := []
  reserved h := (List.not_mem_nil h).elim
  names := by rintro m n ⟨_, eq, op, h⟩; cases eq; rw [h.1]; exact op.not_flat
  ordinary := by
    rintro m n d attr ⟨_, eq, op, h⟩ found ext
    cases eq
    exact (opEntry op).ordinary ⟨n, rfl, h⟩ found ext
  free := by
    rintro _ _ _ _ ⟨n, f, _, _, hHelper, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact intArith_free hHelper
  falls := by
    rintro _ _ _ _ ⟨n, f, _, _, _, rfl, _⟩
    exact intArith_falls
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact served.related p t }
  installed := installed
  operates := operates

/-- Live union of `Fixed.released`, `Decision.released`, and `IntArith.entry` on `tableHostIn`! -/
noncomputable def withFixedAndDecisions : HelperEntry tablePrimitives tableHostIn :=
  (Fixed.released.union Decision.released fixed_apart_decision).union entry (by
    rintro t (hFix | hDec) hInt
    · exact apart_fixed t hInt hFix
    · exact apart_decision t hInt hDec)

/-! ## `Int.negSucc`, which consumes its argument -/

/-- What an allocating `Int` helper does is an `AnswerStep`, if the release is the last part of its code. -/
private theorem IntOpOutcome.answer {V : Type} {n : Wasm.Module} {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full cut : Store Unit → Prop} {i g self : Nat} {a : Store Host} {b : Store Unit}
    {res : Int} {vs tail : List Wasm.Value} {word : Word32}
    (out : IntOpOutcome n R view full g a b res
      (fun b' x => ∀ b'', Drops n self b' (UInt32.ofNat word.value) b'' →
        Wasm.TerminatesWith {} n i b vs fun final out => final = b'' ∧ out = .i32 (UInt32.ofNat x.value) :: tail)
      (∃ N, ∀ fuel ≥ N, Wasm.run fuel n i b vs {} = .Trap (setFrontierStore b g oomFrontierMark) "unreachable"))
    (rel : R a b) (clean : a.host.failure? = none) (frontier : a.host.runtime.heap.FrontierInvariant) :
    AnswerStep n i g self R view cut a b vs tail word
      (answerIn a.host.runtime.heap a.host.runtime.world (Leaf.give res)) := by
  rw [answerIn_leafInt_eq]
  rcases out with ⟨small, run⟩ | ⟨big, s', rest, addr, b', alloc, rel', run⟩ | ⟨big, count, room, _, seen, trap⟩
  · rw [ite_eq_left small]
    exact .inl ⟨_, _, b, rfl, by rw [replaceHeap_self clean]; exact rel, fun b'' _ drops => run b'' drops⟩
  · rw [ite_eq_right (by rw [big]; decide)]
    unfold Primitives.place
    rw [alloc]
    exact .inl ⟨_, _, b', rfl, by rw [clearFailure_eq_self clean] at rel'; exact rel', fun b'' _ drops => run b'' drops⟩
  · rw [ite_eq_right (by rw [big]; decide)]
    refine .inr ⟨trap, seen, fun x t w _ ok bound => ?_⟩
    unfold Primitives.place at ok
    cases alloc : allocateIn (allocateInteger · res) a.host.runtime.heap.released a.host.runtime.heap with
    | error _ => rw [alloc] at ok; dsimp only at ok; split at ok <;> cases ok
    | ok made =>
      obtain ⟨s₁, rest₁, addr₁⟩ := made
      rw [alloc] at ok
      cases ok
      exact alloc_oom_forces_cut (a' := replaceHeap a { s₁ with released := rest₁ }) room.2
        (allocateInteger_bump_of_takeNone frontier count room.1 alloc).2 bound

open Fir.Compiler.PrimitiveSignatures (Declared)

theorem negSucc_gives {mod : Spec.Module} {entry : Name} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (p : ProgramFacts mod entry) (decl : Declared mod PrimitiveSignatures.negSucc) (name : q.name = ``Int.negSucc)
    (wf : q.wellFormed mod) (typed : q.typed h = true) (live : LiveArgs h q.args) :
    ∃ v c x, q.args = #[v] ∧ content h v = some c ∧ Leaf.read (α := Nat) c = some x ∧
      GivesOne q h v [c] (Leaf.give (Int.negSucc x)) :=
  unary_gives reads_nat p decl name rfl wf typed live rfl (by decide) rfl rfl (leafGive_int_matches _)

/-- The helper of `Int.negSucc` with Lean's signature: the number is owned. -/
noncomputable def negSuccEntry : HelperEntry callPrimitives callHost where
  covers m t := ∃ n, t = .declaration n ∧ n = ``Int.negSucc ∧ Declared m PrimitiveSignatures.negSucc
  owns t := ∃ n, t = .declaration n ∧ n = ``Int.negSucc
  owned := fun ⟨n, eq, h, _⟩ => ⟨n, eq, h⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ n = ``Int.negSucc ∧
    IntArithHelper n f ∧ p = intArithTargetCode n ∧ fs = [f]
  scratch _ := []
  reserved h := (List.not_mem_nil h).elim
  names := by rintro m n ⟨_, eq, h, _⟩; cases eq; rw [h]; exact intArith_names (by simp [IsIntArithDecl])
  ordinary := by
    rintro m n d attr ⟨_, eq, rfl, d', attr', found', ext', quiet, _⟩ found ext
    cases eq
    cases (show some d = some d' from found.symm.trans found')
    cases ext.symm.trans ext'
    exact quiet
  free := by
    rintro _ _ _ _ ⟨n, f, _, _, helper, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact intArith_free helper
  falls := by
    rintro _ _ _ _ ⟨n, f, _, rfl, _, rfl, _⟩
    exact intArith_falls
  served := {
    total := by
      rintro m entry tables q h s am w p ⟨_, eq, name, decl⟩ wf typed live _ mem
      cases eq
      obtain ⟨_, _, _, _, _, _, G⟩ := negSucc_gives p decl name wf typed live
      exact G.answers w mem.heap
    related := fun _ _ wf _ live _ mem vals ok => callHost_related _ wf live mem vals ok }
  installed := (subIntArithCode (P := (· = ``Int.negSucc)) (fun h => by rw [h]; simp [IsIntArithDecl])).installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, decl⟩ := covered
    have key : row.key = .external ``Int.negSucc := by
      have eq : targetOf art.source row = _ := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration ``Int.negSucc := eq
    rw [teq] at made
    obtain ⟨_, f, e, _, helper, call, rfl⟩ := made
    cases e
    obtain rfl : f = ResidentBigNumeric.intNegSuccFunction := by simpa [IntArithHelper] using helper
    have code : c (.declaration ``Int.negSucc) =
        [.call (.declaration ResidentBigNumeric.intNegSuccFunction.name)] := by rw [call]; rfl
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ :=
      compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit code
    obtain ⟨k, fn, _, mem, name, _, found⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨o, oname, sig, quiet, hostAt, one⟩ := site.called (r := PrimitiveSignatures.negSucc) orig at_ key decl rfl
    obtain ⟨inst⟩ := negSuccInstalled_of_compiled site.compiled site.bytes site.frontier ⟨k, mem, name⟩
    obtain rfl : inst.negSuccIdx = i := Option.some.inj (inst.negSuccAt.symm.trans idx)
    refine operation_of_step store mode (by simp [n, translated, site.bytes.closed])
      (BinaryModel.translated_emitted site.bytes) found at_ one hostAt quiet ?_
    intro a b args lanes tail rel dec here
    have dec : decodePhysicalLanes 0 [.tobject] args = .ok lanes := by rw [sig] at dec; exact dec
    obtain ⟨w, rfl, rfl⟩ := decodePhysicalLanes_one_tobject dec
    obtain ⟨q, h, am, qname, wf, typed, live, _, memRel, vals⟩ := here
    obtain ⟨v, x, y, argsEq, got, read, G⟩ := negSucc_gives site.program decl (qname.symm.trans oname) wf typed live
    have val : SpecValueRel am (.word32 w) v := by
      have := vals.2 0 (by simp)
      simpa [argsEq, ConcreteValue.ofLaneValue] using this
    obtain ⟨tMem, resident, mirror⟩ := (store.allocating.store rel).memory
    obtain ⟨rep, block, count⟩ := liveNatBlock_of_specValueRel mirror store.allocating.startBase resident
      memRel val G.alive (content_readNat_elim got read)
    rw [qname]
    exact G.call store.writing (site.releases inst.decAt) wf live memRel vals val
      ((intNegSucc_allocating_refines inst store.allocating rel resident rep block count (tail := tail)).answer rel
        (store.clean rel) memRel.heap.frontier)

end OperatesAndEntries

end FirTalos.Linking.Joint.IntArith

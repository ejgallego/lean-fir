import Batteries.Tactic.OpenPrivate
import Fir.Compiler.InventoryProbes
import FirTalos.Binary.JointFixedWidthNat
import FirTalos.Binary.JointOwned

/-!
# Joint table entry for `UInt8.ofBitVec`, `UInt32.ofBitVec`, and `UInt64.ofBitVec`

`entry` covers all three owned-argument `ofBitVec` conversions at Lean `v4.37.1`'s actual impure
signatures (`(x : @&? false tobject) → scalar uint{8,32,64}`), where the resident helper in
`ResidentFixedWidth` extracts the low masked bits of the `Nat` argument and then decrements it via
`ResidentRelease.checkedDecrementLocal`, matching `lean_uint{8,32,64}_of_nat_mk` in `lean.h`.

It is an unconditional `HelperEntry callPrimitives callHost` with zero extra premises.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.OfBitVec

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Compiler.PrimitiveSignatures (Row Declared declared?)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.ExecSteps FirTalos.Linking
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.HelperExports
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.LinkerStringRead (callIndex_of_same_contains)
open FirTalos.Linking.FixedWidthNat
open FirTalos.Linking.Joint FirTalos.Linking.Joint.FixedWidthNat
open Fir.Wasm.Emit.BinaryNames (prepare)

open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep)
open private valueParam uint32ResultLocal raw64Local retypeI32Result ofBitVec32Function
  rewriteInstruction
  from Fir.Wasm.Emit.ResidentFixedWidth
open Fir.Wasm.Emit.ResidentFixedWidth (internalizeSelected)
open private PlainPart free_of_uExt isHelper_of_uExt escape_UInt8 escape_UInt32 escape_UInt64
  isHelper_of_byte4 simple_ne_ext_of_byte4 noSelfTail_of_callsNe calls_of_callsOnlyB
  mem_bigNumericNatGroup_of_name still_of_stillB validateNatural_mentions_validateCommon
  validateNatural_mentions_naturalLow validateNatural_mentions_naturalHigh hasNames_of_names
  from FirTalos.Binary.FixedWidthNatContract
open FirTalos.Linking.FixedWidthNat (mentionsDecl)
open private below_content_of_admits fwn_spares_other_steps float_spares_nonFloat
  stepAt_of_extTrack stepAt_of_slots_same artifactFrontPolicy_steps
  bigNumericOrder_of_steps_eq bigNumericReady_of_order
  from FirTalos.Binary.JointFixedWidthNat

/-! ## Section 1: Catalog, signature rows, and compile-time Lean impure-signature probes -/

/-- The 3 owned-argument `Nat → FixedWidth` `ofBitVec` conversions. -/
inductive Op where
  | uint8
  | uint32
  | uint64
  deriving DecidableEq, Repr

def Op.declName : Op → Name
  | .uint8  => ``UInt8.ofBitVec
  | .uint32 => ``UInt32.ofBitVec
  | .uint64 => ``UInt64.ofBitVec

def Op.helperFn : Op → Fir.Wasm.Function
  | .uint8  => ResidentFixedWidth.uint8OfBitVecFunction
  | .uint32 => ResidentFixedWidth.uint32OfBitVecFunction
  | .uint64 => ResidentFixedWidth.uint64OfBitVecFunction

def Op.resultScalar : Op → ScalarType
  | .uint8  => .uint8
  | .uint32 => .uint32
  | .uint64 => .uint64

def Op.resultAbiKind : Op → AbiKind
  | .uint8  => .uint8
  | .uint32 => .uint32
  | .uint64 => .uint64

def Op.bits : Op → Nat
  | .uint8  => 8
  | .uint32 => 32
  | .uint64 => 64

/-- Checked source signature row (`borrow = false` owned `tobject` argument, scalar result). -/
def Op.row (op : Op) : Fir.Compiler.PrimitiveSignatures.Row :=
  ⟨op.declName, [(.tobject, false)], .scalar op.resultScalar⟩

def Op.evalScalar (op : Op) (n : Nat) : Spec.ScalarValue .bits32 :=
  match op with
  | .uint8  => .uint8 (UInt8.ofNat n)
  | .uint32 => .uint32 (UInt32.ofNat n)
  | .uint64 => .uint64 (UInt64.ofNat n)

def Op.evalValue (op : Op) (n : Nat) : Wasm.Value :=
  match op with
  | .uint8  => .i32 (UInt8.ofNat n).toUInt32
  | .uint32 => .i32 (UInt32.ofNat n)
  | .uint64 => .i64 (UInt64.ofNat n)

/-- Ownership predicate for the 3 `ofBitVec` declarations. -/
def OfBitVecOwn (n : Name) : Prop := ∃ op : Op, op.declName = n

/-- Typing predicate for the 3 `ofBitVec` declarations at Lean's actual owned signatures. -/
def OfBitVecTyped (m : Spec.Module) (n : Name) : Prop :=
  ∃ op : Op, n = op.declName ∧ Declared m op.row

-- Positive and negative probes against Lean's actual impure signatures for all 3 `ofBitVec` ops.
run_cmd Elab.Command.liftCoreM do
  for op in ([Op.uint8, .uint32, .uint64] : List Op) do
    let r := op.row
    let some sig ← Lean.Compiler.LCNF.getImpureSignature? r.name
      | throwError "{r.name}: no impure signature"
    let d := Fir.Compiler.InventoryProbes.callee sig
    unless r.Matches d do
      throwError "{r.name}: expected {repr r.expected} → {repr r.result}, got \
        {repr (Spec.RC.signature d.params.toList)} → {repr (ImpureType.ofExpr? d.type)}"
    let m := Spec.Module.ofProgram (Fir.Compiler.InventoryProbes.singleCall sig)
      (fun _ => { publicIO := false })
    unless (declared? m r).isSome do
      throwError "{r.name}: generated caller lacks its declared signature"
    let .ok i := externalImport d | throwError "{r.name}: lowering failed"
    unless i.signature == r.abi && ResidentLinker.implements r.name r.abi do
      throwError "{r.name}: ABI projection disagrees with lowering or resident implementation"
    if let some ts := Spec.argTypes .bits32 r.name then
      unless ts.length == r.params.length do
        throwError "{r.name}: argument condition has wrong arity"
    for j in [:d.params.size] do
      let changed := { d with params := d.params.modify j fun p => { p with borrow := !p.borrow } }
      let bad := Spec.Module.ofProgram ⟨#[changed]⟩ (fun _ => { publicIO := false })
      if (declared? bad r).isSome then
        throwError "{r.name}: did not detect borrow change on argument {j}"
      let .ok alt := externalImport changed | throwError "{r.name}: changed signature did not lower"
      unless alt.signature == i.signature do
        throwError "{r.name}: borrow flag changed the ABI"

private theorem Op.mem_all (op : Op) : AllFixedWidthNatDecl op.declName := by
  unfold AllFixedWidthNatDecl; cases op <;> decide +kernel

private theorem Op.not_flat (op : Op) : ¬ ExternalNames.Flat op.declName := by
  rintro ⟨s, hEq⟩
  cases op <;> cases hEq

private theorem Op.physical_evalScalar (op : Op) (n : Nat) :
    physicalOfLane (lane (op.evalScalar n)).toLaneValue = op.evalValue n := by
  cases op with
  | uint8 =>
    simp only [Op.evalScalar, Op.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
      Word32.ofUInt8]
    apply congrArg Value.i32; apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_ofNat', UInt8.toNat_toUInt32, UInt8.toNat_ofNat']; omega
  | uint32 =>
    simp only [Op.evalScalar, Op.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue,
      Word32.ofUInt32]
    apply congrArg Value.i32; apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_ofNat']
  | uint64 =>
    simp [Op.evalScalar, Op.evalValue, physicalOfLane, lane, ConcreteValue.toLaneValue]

/-! ## Section 2: Helper invariants and complete 42-step `HelperInstalled` -/

private def isOfBitVecCallee (n : Name) : Bool :=
  isBigNumericNatName n || n == ResidentRelease.decrementOnceName

private theorem Op.helperFn_name_uExt (op : Op) :
    ∃ a b : String, PlainPart a ∧ a.toByteArray[0]? = some 85 ∧
      op.helperFn.name =
        Name.mkSimple s!"fir_ext_{(Name.str (Name.str .anonymous a) b).toString.replace "." "_"}" := by
  cases op with
  | uint8  => exact ⟨"UInt8",  "ofBitVec", escape_UInt8,  by decide, rfl⟩
  | uint32 => exact ⟨"UInt32", "ofBitVec", escape_UInt32, by decide, rfl⟩
  | uint64 => exact ⟨"UInt64", "ofBitVec", escape_UInt64, by decide, rfl⟩

private theorem Op.helperFn_settled (op : Op) : Settled op.helperFn := by
  obtain ⟨a, b, ha, hByte, hNameEq⟩ := op.helperFn_name_uExt
  have hName : op.helperFn.name ≠ ResidentAllocator.rewindName := by
    rw [hNameEq]
    exact (simple_ne_ext_of_byte4 (s := "fir_heap_rewind") (b := 104) (by decide) (by decide)).symm
  have hCal : Calls (fun n => isOfBitVecCallee n = true) op.helperFn.body := by
    cases op <;> exact calls_of_callsOnlyB (fun _ h => h) _ (by decide +kernel)
  have hCalls : Calls (fun n => isHelper n = true) op.helperFn.body :=
    hCal.imp (fun n hn => by
      simp only [isOfBitVecCallee, isBigNumericNatName, DecideNames.nameEq_iff, Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact isHelper_of_byte4 98 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 98 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 98 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 98 (by decide) (by decide) (by decide)
      · exact isHelper_of_byte4 100 (by decide) (by decide) (by decide)) _
  have hNeSelf : Calls (fun n => n ≠ op.helperFn.name) op.helperFn.body :=
    hCal.imp (fun n hn => by
      rw [hNameEq]
      simp only [isOfBitVecCallee, isBigNumericNatName, DecideNames.nameEq_iff, Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact simple_ne_ext_of_byte4 (b := 98) (by decide) (by decide)
      · exact simple_ne_ext_of_byte4 (b := 98) (by decide) (by decide)
      · exact simple_ne_ext_of_byte4 (b := 98) (by decide) (by decide)
      · exact simple_ne_ext_of_byte4 (b := 98) (by decide) (by decide)
      · exact simple_ne_ext_of_byte4 (b := 100) (by decide) (by decide)) _
  exact ⟨hName, hCalls, noSelfTail_of_callsNe op.helperFn.body hNeSelf⟩

private theorem Op.helperFn_free (op : Op) : Linker.Free op.helperFn.name := by
  obtain ⟨a, b, ha, hByte, hNameEq⟩ := op.helperFn_name_uExt
  rw [hNameEq]
  exact free_of_uExt a b ha hByte

private theorem Op.helperFn_still (op : Op) : Still op.helperFn.body := by
  cases op <;> exact still_of_stillB _ (by decide +kernel)

private theorem Op.helperFn_real (op : Op) :
    op.helperFn.body ≠ [] ∧ isHelper op.helperFn.name = true := by
  obtain ⟨a, b, ha, hByte, hNameEq⟩ := op.helperFn_name_uExt
  refine ⟨by cases op <;> decide +kernel, ?_⟩
  rw [hNameEq]
  exact isHelper_of_uExt a b ha hByte

private theorem Op.helperFn_terminal (op : Op) :
    Linker.terminal op.helperFn.body = [] := by
  cases op <;> decide +kernel

private theorem Op.helperFn_calls (op : Op) :
    Calls (fun n => (∃ g ∈ bigNumericNatGroup, g.name = n) ∨ n = ResidentRelease.decrementOnceName)
      op.helperFn.body := by
  have hCal : Calls (fun n => isOfBitVecCallee n = true) op.helperFn.body := by
    cases op <;> exact calls_of_callsOnlyB (fun _ h => h) _ (by decide +kernel)
  exact hCal.imp (fun n hn => by
    simp only [isOfBitVecCallee, Bool.or_eq_true, beq_iff_eq] at hn
    rcases hn with hBN | rfl
    · exact .inl (mem_bigNumericNatGroup_of_name hBN)
    · exact .inr rfl) _

private theorem Op.fixedWidth_in_functions (op : Op) :
    op.helperFn ∈ ResidentFixedWidth.functions ∧
      op.helperFn.name = ResidentFixedWidth.externalName op.declName := by
  cases op <;> exact ⟨by simp [Op.helperFn, ResidentFixedWidth.functions], rfl⟩

private theorem Op.mentions_validateNatural (op : Op) :
    mentionsDecl ResidentBigNumeric.validateNaturalName op.helperFn.body = true := by
  cases op <;> decide

private theorem fixedWidth_selected_decrement (m : FwModule) (ds : Array Name)
    (hRel : (ds.any fun declaration =>
      #[`UInt8.ofBitVec, `UInt32.ofBitVec, `UInt64.ofBitVec].contains declaration) = true) :
    Post (fun out => ∃ g ∈ out.functions, g.name = ResidentRelease.decrementOnceName)
      (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, hRel, ↓reduceIte]
  post
  all_goals
    obtain ⟨g, hMem, hName⟩ :=
      Array.any_eq_true'.mp ‹m.functions.any (·.name == ResidentRelease.decrementOnceName) = true›
    exact ⟨{ g with body := g.body.map (rewriteInstruction ds) },
      Array.mem_append_left _ (Array.mem_map_of_mem hMem), beq_iff_eq.mp hName⟩

/-- Code/helper relation for the 3 owned `ofBitVec` conversions. -/
def ofBitVecMake : Make := fun _ t p fs =>
  ∃ op : Op, t = .declaration op.declName ∧
    p = [.call (.declaration op.helperFn.name)] ∧
    fs = op.helperFn :: bigNumericNatGroup

private theorem fixedWidth_ofBitVec_stepAt (op : Op)
    {source : FwModule} {ss : List ResidentLinker.Step} {m out : FwModule}
    (hReady : BigNumericNamesReady (.fixedWidthAvailable :: ss) m)
    (ok : applyStep false .fixedWidthAvailable m = .ok out) :
    StepAt (ofBitVecMake source (.declaration op.declName)) (.declaration op.declName) m out := by
  have hHasBN : HasNames m.functions bigNumericNatGroup := bigNumericNamesReady_has_at_fixedWidth hReady
  have hTrack := step_track (W := fun _ => False) rfl (fun _ h => h.elim) m out ok
  have hHasBNOut : HasNames out.functions bigNumericNatGroup :=
    hasNames_of_names hHasBN hTrack.names
  unfold applyStep at ok; dsimp only at ok
  have ok' := Binary.CompiledAbi.mapError_ok ok
  obtain ⟨hInFns, hHelperName⟩ := op.fixedWidth_in_functions
  unfold ResidentFixedWidth.internalizeAvailable at ok'
  dsimp only at ok'
  set ds := ResidentFixedWidth.externalDeclarations.filter fun decl =>
    m.imports.any (·.declaration? == some decl)
  split at ok'
  · cases ok'
    exact stepAt_of_slots_same (.refl _ _)
  · have hPost : Post (fun out' =>
        Slots op.declName op.declName m.functions out'.functions ∨
        (ds.contains op.declName = true ∧
          op.helperFn ∈ out'.functions ∧
          Slots op.declName op.helperFn.name m.functions out'.functions))
        (internalizeSelected m ds false) := by
      unfold internalizeSelected
      simp only [Bool.false_eq_true, ite_false]
      post
      all_goals
        by_cases hPres : ds.contains op.declName = true
        · right
          refine ⟨hPres, ?_, ?_⟩
          · apply Array.mem_append_right
            refine Array.mem_filter.mpr ⟨hInFns, ?_⟩
            rw [hHelperName]
            exact Array.contains_iff_mem.mpr (Array.mem_map_of_mem (Array.contains_iff_mem.mp hPres))
          · exact Slots.append _ (Slots.mapBody (n := op.declName) (t := op.helperFn.name)
              (φ := rewriteInstruction ds) (Rewriter.mapCalls _ _).block
              (by rw [rewriteInstruction, Instruction.mapCalls, hPres, hHelperName]; rfl) m.functions)
        · left
          have hFalse : ds.contains op.declName = false := Bool.eq_false_iff.mpr hPres
          exact Slots.append _ (Slots.mapBody (n := op.declName) (t := op.declName)
            (φ := rewriteInstruction ds) (Rewriter.mapCalls _ _).block
            (by rw [rewriteInstruction, Instruction.mapCalls, hFalse]; rfl) m.functions)
    rcases hPost out ok' with hSame | ⟨hPres, hMemOut, hSlots⟩
    · exact stepAt_of_slots_same hSame
    · have hRel : (ds.any fun declaration =>
          #[`UInt8.ofBitVec, `UInt32.ofBitVec, `UInt64.ofBitVec].contains declaration) = true :=
        Array.any_eq_true'.mpr ⟨op.declName, Array.contains_iff_mem.mp hPres,
          by cases op <;> exact Array.contains_iff_mem.mpr (by simp [Op.declName])⟩
      have hDec : ∃ g ∈ out.functions, g.name = ResidentRelease.decrementOnceName :=
        fixedWidth_selected_decrement m ds hRel out ok'
      have hRoot : Rooted out.functions op.helperFn := by
        refine ⟨⟨op.helperFn, hMemOut, .refl _⟩, op.helperFn_settled, ?_,
          op.helperFn_real.2, op.helperFn_real.1⟩
        exact op.helperFn_calls.imp (fun name hCall => by
          rcases hCall with ⟨h, hMem, hEq⟩ | rfl
          · obtain ⟨g, hGMem, hGName⟩ := hHasBNOut h hMem
            exact ⟨g, hGMem, hGName.trans hEq⟩
          · exact hDec) _
      refine ⟨[.call (.declaration op.helperFn.name)],
        .inr ⟨op.helperFn :: bigNumericNatGroup, ⟨op, rfl, rfl, rfl⟩,
          by simpa using hRoot, by simp [Calls, CallsOne]⟩,
        fun i fn at_ cf => let ⟨g, atg, sl⟩ := hSlots i fn at_; ⟨g, atg, (sl cf).2⟩⟩

/-- Complete 42-step `HelperInstalled` for all 3 owned `ofBitVec` ops. -/
def ofBitVecInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ OfBitVecOwn n) ofBitVecMake :=
  HelperInstalled.of_steps
    (fun _ => BigNumericNamesReady)
    (fun _ => BigNumericReady)
    (fun _ => bigNumericNamesReady_invariant)
    (fun _ => bigNumericReady_runInvariant)
    (fun {_ entries art _ _ _} _ _ _ =>
      bigNumericReady_of_order (bigNumericOrder_of_steps_eq (artifactFrontPolicy_steps art entries)
        (closed_before_bigNumeric _ _)))
    (by
      rintro source _ ⟨n, rfl, op, rfl⟩ s hNC hPlain ss m out hReady ok
      by_cases hFW : s = .fixedWidthAvailable
      · subst hFW
        exact fixedWidth_ofBitVec_stepAt op hReady ok
      by_cases hUS : s = .usizeAvailable
      · subst hUS
        exact stepAt_of_slots_same (usize_spares_other (by cases op <;> decide +kernel) ok)
      by_cases hFS : s = .floatStrict
      · subst hFS
        exact stepAt_of_extTrack
          (float_spares_nonFloat (by cases op <;> decide +kernel) .floatStrict (.inl rfl) ok)
      by_cases hFA : s = .floatAvailable
      · subst hFA
        exact stepAt_of_extTrack
          (float_spares_nonFloat (by cases op <;> decide +kernel) .floatAvailable (.inr rfl) ok)
      exact stepAt_of_extTrack (fwn_spares_other_steps op.mem_all hNC hPlain hFW hFS hFA hUS ok))
    (by
      rintro source t p fs x _ ⟨op, _, _, rfl⟩ hReal hHead
      have hBN : Has x.functions bigNumericNatGroup := hReal.resolve_left (by simp [BigNumericBefore])
      intro u hu
      rcases List.mem_cons.mp hu with rfl | huG
      · exact hHead op.helperFn rfl op.helperFn (by simp)
      · exact hBN u huG)

/-! ## Section 3: Wasm execution (`TerminatesWith`) with owned-argument decrement -/

private theorem instrs_append {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {xs ys : List Fir.Wasm.Instruction} {a b : Wasm.Program}
    (hx : FirTalos.instructions sm f labels xs = .ok a)
    (hy : FirTalos.instructions sm f labels ys = .ok b) :
    FirTalos.instructions sm f labels (xs ++ ys) = .ok (a ++ b) :=
  FirTalos.Correctness.instructions_append sm f labels xs ys ▸ by
    simp [hx, hy, Bind.bind, Except.bind, pure, Except.pure]

private theorem terminatesWith_ofBitVec32
    {sm : Fir.Wasm.Module} {m : Wasm.Module}
    (H : BigNumericNatHelpers (host := Unit) sm m {})
    {decl : Name} {resKind : AbiKind} {mask : UInt32}
    {targetFn : Wasm.Function} {fnIdx decIdx : Nat}
    {heap : MemoryState} {b b' : Wasm.Store Unit} {word : UInt32} {n : Nat}
    {tail : List Wasm.Value}
    (resI32 : FirTalos.abiKind resKind = .i32)
    (adapted : FirTalos.function sm (ofBitVec32Function decl resKind mask) = .ok targetFn)
    (decCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (notImport : m.imports[fnIdx]? = none)
    (found : m.funcs[fnIdx - m.imports.length]? = some targetFn)
    (memRel : ResidentMemoryRel heap b.mem)
    (natRel : NatWordRel heap word n)
    (drops : Drops m decIdx b word b') :
    Wasm.TerminatesWith {} m fnIdx b (.i32 word :: tail)
      (fun final values => final = b' ∧ values = .i32 (mask &&& UInt32.ofNat n) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hValIdx : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (uint32ResultLocal, AbiKind.uint32)] valueParam = some 0 := by
    decide
  have hResIdx : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (uint32ResultLocal, AbiKind.uint32)] uint32ResultLocal = some 1 := by
    decide
  have hPre : FirTalos.instructions sm (ofBitVec32Function decl resKind mask) []
      [.localGet valueParam,
       .call (.declaration ResidentBigNumeric.validateNaturalName),
       .localGet valueParam,
       .i32Const .uint32 0,
       .call (.declaration ResidentBigNumeric.naturalLowName),
       .i32Const .uint32 mask,
       .i32And,
       .localSet uint32ResultLocal] =
      .ok [.localGet 0, .call H.validateNaturalIdx, .localGet 0, .const 0,
        .call H.naturalLowIdx, .const mask, .and, .localSet 1] := by
    simp [ofBitVec32Function, FirTalos.instructions, FirTalos.instruction, hValIdx, hResIdx,
      H.validateNaturalCall, H.naturalLowCall, Bind.bind, Except.bind, pure, Except.pure]
  have hDrop : FirTalos.instructions sm (ofBitVec32Function decl resKind mask) []
      (ResidentRelease.checkedDecrementLocal valueParam) = .ok (dropCode 0 decIdx) :=
    instructions_drop (f := ofBitVec32Function decl resKind mask)
      (by simpa [ofBitVec32Function] using hValIdx) decCall
  have hPost : FirTalos.instructions sm (ofBitVec32Function decl resKind mask) []
      ([.localGet uint32ResultLocal] ++ retypeI32Result resKind) =
      .ok [.localGet 1, .extendUI32, .wrapI64, .ret] := by
    simp [ofBitVec32Function, retypeI32Result, FirTalos.instructions, FirTalos.instruction, hResIdx,
      Bind.bind, Except.bind, pure, Except.pure]
  have hProg : FirTalos.instructions sm (ofBitVec32Function decl resKind mask) []
      (ofBitVec32Function decl resKind mask).body =
      .ok ([.localGet 0, .call H.validateNaturalIdx, .localGet 0, .const 0,
        .call H.naturalLowIdx, .const mask, .and, .localSet 1] ++
        (dropCode 0 decIdx ++ [.localGet 1, .extendUI32, .wrapI64, .ret])) := by
    simpa [ofBitVec32Function, List.append_assoc] using
      instrs_append hPre (instrs_append hDrop hPost)
  obtain ⟨prog', hBody', hBody⟩ := FirTalos.Correctness.function_preserves_body adapted
  cases hBody'.symm.trans hProg
  have hRetKind : targetFn.results = [.i32] := by
    rw [resultsEq]; simp [ofBitVec32Function, resI32]
  have hParamKind : targetFn.params = [.i32] := by rw [paramsEq]; rfl
  have hLocalKind : targetFn.locals = [.i32] := by rw [localsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set arguments := .i32 word :: tail
  have hInit : targetFn.toLocals (arguments.take targetFn.numParams).reverse =
      { params := [.i32 word], locals := [.i32 0], values := [] } := by
    simp [arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind, hLocalKind,
      Wasm.ValueType.zero]
  rw [hInit]
  obtain ⟨low, _, hLowEq, _, hLowRun, _⟩ := H.limbZero memRel natRel
  have hValRun := H.validateNatural (tail := []) memRel natRel
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw hValRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons]
  refine Wasm.wp_call_tw (hLowRun []) ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_singleton,
    show ¬ (1 < 1) by decide, show 1 < 1 + 1 by decide, show 1 - 1 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  refine wp_dropCode drops (fun _ => by simp [Wasm.Locals.get]) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton,
    show ¬ (1 < 1) by decide, show 1 - 1 = 0 by decide, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, Wasm.wp_ret_cons]
  simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
    hParamKind, hRetKind]
  rw [hLowEq]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', UInt32.toNat_and]
  have hLt := (mask &&& UInt32.ofNat n).toNat_lt
  rw [UInt32.toNat_and] at hLt
  change ((mask.toNat &&& (UInt32.ofNat n).toNat) % 4294967296) % 4294967296 =
    mask.toNat &&& (UInt32.ofNat n).toNat
  omega

private theorem terminatesWith_uint64OfBitVec
    {sm : Fir.Wasm.Module} {m : Wasm.Module}
    (H : BigNumericNatHelpers (host := Unit) sm m {})
    {targetFn : Wasm.Function} {fnIdx decIdx : Nat}
    {heap : MemoryState} {b b' : Wasm.Store Unit} {word : UInt32} {n : Nat}
    {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentFixedWidth.uint64OfBitVecFunction = .ok targetFn)
    (decCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (notImport : m.imports[fnIdx]? = none)
    (found : m.funcs[fnIdx - m.imports.length]? = some targetFn)
    (memRel : ResidentMemoryRel heap b.mem)
    (natRel : NatWordRel heap word n)
    (drops : Drops m decIdx b word b') :
    Wasm.TerminatesWith {} m fnIdx b (.i32 word :: tail)
      (fun final values => final = b' ∧ values = .i64 (UInt64.ofNat n) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hValIdx : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (raw64Local, AbiKind.uint64)] valueParam = some 0 := by
    decide
  have hResIdx : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (raw64Local, AbiKind.uint64)] raw64Local = some 1 := by
    decide
  have hPre : FirTalos.instructions sm ResidentFixedWidth.uint64OfBitVecFunction []
      [.localGet valueParam,
       .call (.declaration ResidentBigNumeric.validateNaturalName),
       .localGet valueParam,
       .i32Const .uint32 0,
       .call (.declaration ResidentBigNumeric.naturalHighName),
       .i64ExtendI32U .uint64,
       .i64Const .uint64 32,
       .i64Shl,
       .localGet valueParam,
       .i32Const .uint32 0,
       .call (.declaration ResidentBigNumeric.naturalLowName),
       .i64ExtendI32U .uint64,
       .i64Or,
       .localSet raw64Local] =
      .ok [.localGet 0, .call H.validateNaturalIdx, .localGet 0, .const 0,
        .call H.naturalHighIdx, .extendUI32, .constI64 32, .shlI64,
        .localGet 0, .const 0, .call H.naturalLowIdx, .extendUI32, .orI64, .localSet 1] := by
    simp [ResidentFixedWidth.uint64OfBitVecFunction, FirTalos.instructions, FirTalos.instruction,
      hValIdx, hResIdx, H.validateNaturalCall, H.naturalHighCall, H.naturalLowCall,
      Bind.bind, Except.bind, pure, Except.pure]
  have hDrop : FirTalos.instructions sm ResidentFixedWidth.uint64OfBitVecFunction []
      (ResidentRelease.checkedDecrementLocal valueParam) = .ok (dropCode 0 decIdx) :=
    instructions_drop (f := ResidentFixedWidth.uint64OfBitVecFunction)
      (by simpa [ResidentFixedWidth.uint64OfBitVecFunction] using hValIdx) decCall
  have hPost : FirTalos.instructions sm ResidentFixedWidth.uint64OfBitVecFunction []
      [.localGet raw64Local, .ret] = .ok [.localGet 1, .ret] := by
    simp [ResidentFixedWidth.uint64OfBitVecFunction, FirTalos.instructions, FirTalos.instruction,
      hResIdx, Bind.bind, Except.bind, pure, Except.pure]
  have hProg : FirTalos.instructions sm ResidentFixedWidth.uint64OfBitVecFunction []
      ResidentFixedWidth.uint64OfBitVecFunction.body =
      .ok ([.localGet 0, .call H.validateNaturalIdx, .localGet 0, .const 0,
        .call H.naturalHighIdx, .extendUI32, .constI64 32, .shlI64,
        .localGet 0, .const 0, .call H.naturalLowIdx, .extendUI32, .orI64, .localSet 1] ++
        (dropCode 0 decIdx ++ [.localGet 1, .ret])) := by
    simpa [ResidentFixedWidth.uint64OfBitVecFunction, List.append_assoc] using
      instrs_append hPre (instrs_append hDrop hPost)
  obtain ⟨prog', hBody', hBody⟩ := FirTalos.Correctness.function_preserves_body adapted
  cases hBody'.symm.trans hProg
  have hRetKind : targetFn.results = [.i64] := by rw [resultsEq]; rfl
  have hParamKind : targetFn.params = [.i32] := by rw [paramsEq]; rfl
  have hLocalKind : targetFn.locals = [.i64] := by rw [localsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  set arguments := .i32 word :: tail
  have hInit : targetFn.toLocals (arguments.take targetFn.numParams).reverse =
      { params := [.i32 word], locals := [.i64 0], values := [] } := by
    simp [arguments, Wasm.Function.toLocals, Wasm.Function.numParams, hParamKind, hLocalKind,
      Wasm.ValueType.zero]
  rw [hInit]
  obtain ⟨low, high, _, hJoin, hLowRun, hHighRun⟩ := H.limbZero memRel natRel
  have hValRun := H.validateNatural (tail := []) memRel natRel
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw hValRun ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons]
  refine Wasm.wp_call_tw (hHighRun []) ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
    ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_const_cons]
  refine Wasm.wp_call_tw (hLowRun [.i64 (UInt64.ofNat high.toNat <<< (32 % 64))]) ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_extendUI32_cons, Wasm.wp_orI64_cons, show (32 % 64 : UInt64) = 32 by decide,
    hJoin, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
    show ¬ (1 < 1) by decide, show 1 < 1 + 1 by decide, show 1 - 1 = 0 by decide,
    ↓reduceIte, List.set_cons_zero]
  refine wp_dropCode drops (fun _ => by simp [Wasm.Locals.get]) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton,
    show ¬ (1 < 1) by decide, show 1 - 1 = 0 by decide, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_ret_cons]
  simp [FirTalos.Correctness.FunctionBodyPost, arguments, Wasm.Function.numParams,
    hParamKind, hRetKind]

private theorem Op.terminatesWith (op : Op)
    {sm : Fir.Wasm.Module} {m : Wasm.Module}
    (H : BigNumericNatHelpers (host := Unit) sm m {})
    {targetFn : Wasm.Function} {fnIdx decIdx : Nat}
    {heap : MemoryState} {b b' : Wasm.Store Unit} {word : UInt32} {n : Nat}
    {tail : List Wasm.Value}
    (adapted : FirTalos.function sm op.helperFn = .ok targetFn)
    (decCall : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (notImport : m.imports[fnIdx]? = none)
    (found : m.funcs[fnIdx - m.imports.length]? = some targetFn)
    (memRel : ResidentMemoryRel heap b.mem)
    (natRel : NatWordRel heap word n)
    (drops : Drops m decIdx b word b') :
    Wasm.TerminatesWith {} m fnIdx b (.i32 word :: tail)
      (fun final values => final = b' ∧ values = op.evalValue n :: tail) := by
  cases op with
  | uint8 =>
    simpa [Op.evalValue, u32_ofNat_and_mask8] using
      terminatesWith_ofBitVec32 H rfl adapted decCall notImport found memRel natRel drops
  | uint32 =>
    simpa [Op.evalValue, u32_ofNat_and_mask32] using
      terminatesWith_ofBitVec32 H rfl adapted decCall notImport found memRel natRel drops
  | uint64 =>
    exact terminatesWith_uint64OfBitVec H adapted decCall notImport found memRel natRel drops

/-! ## Section 4: `ofBitVec_gives`, `BigNumericNatHelpers` extraction, and `HelperEntry` -/

private theorem decodePhysicalLanes_one_tobject {args : List Wasm.Value} {lanes : List LaneValue}
    (dec : decodePhysicalLanes 0 [.tobject] args = .ok lanes) :
    ∃ w : Word32, args = [.i32 (UInt32.ofNat w.value)] ∧ lanes = [.word32 w] := by
  cases args with
  | nil => simp [decodePhysicalLanes] at dec
  | cons a0 rest =>
    cases rest with
    | cons _ _ =>
      cases a0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind] at dec
    | nil =>
      cases a0 with
      | i32 bits =>
        simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind, pure, Except.pure] at dec
        subst dec
        refine ⟨Word32.ofUInt32 bits, ?_, rfl⟩
        simp [Word32.ofUInt32, UInt32.ofNat_toNat]
      | _ =>
        simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType, bind, Except.bind] at dec

private theorem natWordRel_of_content {start : Nat} {tables : ClosureTables}
    {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}
    {w : Word32} {v : Spec.Value .bits32} {c : Content} {n : Nat}
    (base : heapBase ≤ start) (view : Mirrors start s t)
    (memRel : MemRel true tables h s am)
    (valRel : SpecValueRel am (.word32 w) v)
    (notScalar : ∀ sv, v ≠ .scalar sv)
    (liveV : LiveValue h v)
    (got : content h v = some c)
    (read : (Leaf.read c : Option Nat) = some n) :
    NatWordRel t (UInt32.ofNat w.value) n := by
  generalize hCv : ConcreteValue.word32 w = cv at valRel
  cases valRel with
  | tagged payload bound =>
    cases hCv
    simp only [content, Option.some.injEq] at got; subst got
    simp only [Leaf.read, Option.some.injEq] at read; subst read
    exact .immediate payload bound
  | heap l a hMap isHeap =>
    cases hCv
    obtain ⟨cell, hCell, hLive⟩ := liveV l rfl
    simp only [content, hCell, hLive, Bind.bind, Option.bind, Bool.true_and] at got
    cases hObj : cell.object with
    | natural m =>
      simp only [hObj, isLeaf, ↓reduceIte, Option.some.injEq] at got; subst got
      simp only [Leaf.read, Option.some.injEq] at read; subst read
      obtain ⟨_, hRead, _⟩ := memRel.heap.at_live hCell hLive hMap
      obtain ⟨hdr, hAdm⟩ := natural_admission memRel.heap memRel.2 hCell hLive hMap hObj
        (Nat.le_trans base (view.above hRead))
      exact .heap w m hdr (NaturalValidatorAdmission.mirror view memRel.2.blocks hCell hLive hMap hAdm)
    | string _ | integer _ | boxed _ | byteArray _ =>
      simp only [hObj, isLeaf, ↓reduceIte, Option.some.injEq] at got; subst got
      simp [Leaf.read] at read
    | ctor _ | closure _ _ _ | array _ | «opaque» _ =>
      simp [hObj, isLeaf] at got
  | erased =>
    cases hCv
    simp only [content, Option.some.injEq] at got; subst got
    simp [Leaf.read] at read
  | uint8 _ | uint16 _ | uint32 _ | usize _ | uint64 _ | float32 _ | float _ =>
    exact (notScalar _ rfl).elim

private theorem bigNumericHelpers_of_ofBitVec_moved {linked : FwModule} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {ρ : Nat → Nat}
    (d : Decoded linked bytes rows decoded) (op : Op)
    (moved : ∀ u ∈ op.helperFn :: bigNumericNatGroup,
      (∃ h ∈ linked.functions, h.name = u.name) → ∃ h ∈ linked.functions, Moved ρ u h)
    {actual : FwFunction} (hActMem : actual ∈ linked.functions) (hActSame : Same op.helperFn actual) :
    Nonempty (BigNumericNatHelpers (host := Unit) linked (translated linked rows) {}) := by
  have sameOfThere : ∀ u ∈ bigNumericNatGroup,
      (∃ h ∈ linked.functions, h.name = u.name) → ∃ h ∈ linked.functions, Same u h := by
    intro u hu hThere
    obtain ⟨h, hMem, hMov⟩ := moved u (List.mem_cons_of_mem _ hu) hThere
    exact ⟨h, hMem, moved_same_of_still hMov (bigNumericNatGroup_still u hu)⟩
  have hVnThere : ∃ g ∈ linked.functions, g.name = ResidentBigNumeric.validateNaturalName :=
    mem_functions_of_mentionsDecl d hActMem (by rw [hActSame.body]; exact op.mentions_validateNatural)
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

theorem ofBitVec_gives (op : Op) {mod : Spec.Module} {entry : Name}
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (p : ProgramFacts mod entry) (decl : Declared mod op.row) (name : q.name = op.declName)
    (wf : q.wellFormed mod) (typed : q.typed h = true) (live : LiveArgs h q.args) :
    ∃ v c n, q.args = #[v] ∧ content h v = some c ∧ Leaf.read (α := Nat) c = some n ∧
      GivesOne q h v [c] (.scalar (op.evalScalar n)) := by
  obtain ⟨facts, size⟩ := asked p decl name wf
  obtain ⟨v, args⟩ : ∃ v, q.args = #[v] := by
    simp only [Op.row] at size
    match e : q.args.toList with
    | [v] => exact ⟨v, Array.toList_inj.mp e⟩
    | [] | _ :: _ :: _ => simp [← Array.length_toList, e] at size
  obtain ⟨x₀, params, type, lends⟩ : ∃ x, q.params.toList = [x] ∧ ImpureType.ofExpr? x.type = some .tobject ∧
      x.borrow = false := by
    have eq := facts.params
    simp only [Spec.RC.signature, Row.expected, Op.row] at eq
    match e : q.params.toList with
    | [x] => rw [e] at eq; simp at eq; exact ⟨x, rfl, eq.1, eq.2⟩
    | [] | _ :: _ :: _ => rw [e] at eq; simp at eq
  have alive : LiveValue h v := fun l at_ => live l (.root (by simp [args]) at_)
  have boxed : ∀ s, v ≠ .scalar s := by
    obtain ⟨_, _, _, _, _, _, _, _, _, bound⟩ := wf
    obtain ⟨t, w, eq, ok⟩ := (Spec.RC.bindParams_typed bound).2 (x₀, v) (by simp [params, args])
    cases Option.some.inj (type.symm.trans eq)
    exact boxed_of_checked ok
  have hArgTypes : Spec.argTypes .bits32 op.declName = some [.below (2 ^ op.bits)] := by
    cases op <;> rfl
  simp only [Spec.Request.typed, facts.private_, name, hArgTypes, args, Bool.false_or, Bool.and_eq_true] at typed
  have fit : Spec.ArgType.admits h v (.below (2 ^ op.bits)) = true := by simpa using typed.1.1
  obtain ⟨c, n, got, read, hLt⟩ := below_content_of_admits fit alive boxed
  have hTab : scalarTable op.declName [c] = some (.scalar (op.evalScalar n)) := by
    cases op with
    | uint8 =>
      have hLt' : n < 256 := hLt
      simp [Op.declName, Op.evalScalar, scalarTable, leafTable, natTable, intTable,
        byteTable, fn1?, read, hLt', Leaf.give, Bind.bind, Option.bind, pure]
    | uint32 =>
      have hLt' : n < 4294967296 := hLt
      simp [Op.declName, Op.evalScalar, scalarTable, leafTable, natTable, intTable,
        byteTable, word32Table, fn1?, read, hLt', Leaf.give, Bind.bind, Option.bind, pure]
    | uint64 =>
      have hLt' : n < 18446744073709551616 := hLt
      simp [Op.declName, Op.evalScalar, scalarTable, leafTable, natTable, intTable,
        byteTable, word32Table, word64Table, fn1?, read, hLt', Leaf.give, Bind.bind, Option.bind, pure]
  refine ⟨v, c, n, args, got, read, ⟨boxed, alive, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩⟩
  · rw [params, args]
    simp only [taken, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, lends,
      Bool.false_eq_true, ↓reduceIte, List.filterMap_nil]
    cases v.loc? <;> rfl
  · rw [name]; cases op <;> decide
  · exact facts.mode.trans (by cases op <;> rfl)
  · simp [contents, args, got]
  · rw [name]; exact hTab
  · rw [facts.result]; cases op <;> rfl

/-- The unified owned-argument `HelperEntry callPrimitives callHost` for `UInt8.ofBitVec`,
`UInt32.ofBitVec`, and `UInt64.ofBitVec` at Lean `v4.37.1`'s actual impure signatures. -/
noncomputable def entry : HelperEntry callPrimitives callHost where
  covers m t := ∃ n, t = .declaration n ∧ OfBitVecTyped m n
  owns t := ∃ n, t = .declaration n ∧ OfBitVecOwn n
  owned := fun ⟨n, eq, op, hEq, _⟩ => ⟨n, eq, op, hEq.symm⟩
  make := ofBitVecMake
  scratch _ := []
  reserved h := (List.not_mem_nil h).elim
  names := by rintro m n ⟨_, eq, op, rfl, _⟩; cases eq; exact op.not_flat
  ordinary := by
    rintro m n d attr ⟨_, eq, op, rfl, d', attr', found', ext', quiet, _⟩ found ext
    cases eq
    cases (show some d = some d' from found.symm.trans found')
    cases ext.symm.trans ext'
    exact quiet
  free := by
    rintro _ _ _ _ ⟨op, _, _, rfl⟩ g mem
    rcases List.mem_cons.mp mem with rfl | memG
    · exact op.helperFn_free
    · exact bigNumericNatGroup_free g memG
  falls := by
    rintro _ _ _ _ ⟨_, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by
      rintro m entry tables q h s am w p ⟨_, eq, op, name, decl⟩ wf typed live _ mem
      cases eq
      obtain ⟨_, _, _, _, _, _, G⟩ := ofBitVec_gives op p decl name wf typed live
      exact G.answers w mem.heap
    related := fun _ _ wf _ live _ mem vals ok => callHost_related _ wf live mem vals ok }
  installed := ofBitVecInstalled
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, op, rfl, decl⟩ := covered
    have key : row.key = .external op.declName := by
      have eq : targetOf art.source row = _ := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration op.declName := eq
    rw [teq] at made
    obtain ⟨op', hEqOp, call, rfl⟩ := made
    have hOpEq : op' = op := by
      have hN := CallTarget.declaration.inj hEqOp
      cases op <;> cases op' <;> first | rfl | exact absurd hN (by decide)
    subst op'
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ :=
      compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
    obtain ⟨actual, adapted, atIdx, hActMem, hActName, hAdaptAct, found⟩ :=
      decoded_func_of_callIndex site.bytes idx
    obtain ⟨_, hThere, hMov⟩ := moved op.helperFn (by simp) ⟨actual, hActMem, hActName⟩
    obtain ⟨_, atIdx', hSame⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed
      hThere (moved_same_of_still hMov op.helperFn_still) idx
    cases Option.some.inj (atIdx.symm.trans atIdx')
    obtain ⟨H⟩ := bigNumericHelpers_of_ofBitVec_moved site.bytes op moved hActMem hSame
    have hAdaptHelper : FirTalos.function art.linked op.helperFn = .ok adapted :=
      function_of_same_terminal_nil site.bytes.valid hActMem hSame hAdaptAct op.helperFn_terminal
    obtain ⟨decIdx, decAt⟩ := callIndex_of_same_contains
      (callee := ResidentRelease.decrementOnceName) hSame hAdaptAct (by cases op <;> decide)
    obtain ⟨o, oname, sig, quiet, hostAt, one⟩ :=
      site.called (r := op.row) (kind := op.resultAbiKind) orig at_ key decl (by cases op <;> rfl)
    have hClosed : n.imports = [] := by simp [n, translated, site.bytes.closed]
    refine operation_of_step store mode hClosed
      (BinaryModel.translated_emitted site.bytes) found at_ one hostAt quiet ?_
    intro a b args lanes tail rel dec here
    have dec : decodePhysicalLanes 0 [.tobject] args = .ok lanes := by rw [sig] at dec; exact dec
    obtain ⟨w, rfl, rfl⟩ := decodePhysicalLanes_one_tobject dec
    obtain ⟨q, h, am, qname, wf, typed, live, _, memRel, vals⟩ := here
    obtain ⟨v, cVal, nVal, argsEq, got, read, G⟩ :=
      ofBitVec_gives op site.program decl (qname.symm.trans oname) wf typed live
    have val : SpecValueRel am (.word32 w) v := by
      have := vals.2 0 (by simp)
      simpa [argsEq, ConcreteValue.ofLaneValue] using this
    obtain ⟨tMem, resident, mirror⟩ := (store.allocating.store rel).memory
    have hRep : NatWordRel tMem (UInt32.ofNat w.value) nVal :=
      natWordRel_of_content store.allocating.startBase mirror memRel val G.boxed G.alive got read
    rw [qname]
    refine G.call store.writing (site.releases decAt) wf live memRel vals val (.inl ⟨_, _, b, rfl,
      by rw [replaceHeap_self (store.clean rel)]; exact rel, fun b'' _ drops => ?_⟩)
    have hRun := op.terminatesWith H hAdaptHelper decAt
      (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using found) resident hRep drops (tail := tail)
    simpa [op.physical_evalScalar nVal] using hRun

end FirTalos.Linking.Joint.OfBitVec

import Batteries.Tactic.OpenPrivate
import Fir.Compiler.InventoryProbes
import FirTalos.Binary.JointIntArith

/-!
# Joint table entry for `Int.ofNat`

`entry` covers `Int.ofNat` at Lean's actual signature (`(x : @&? false tobject) → tobject`),
where the `Nat` argument is owned and released by `ResidentBigNumeric.intOfNatFunction`.
It is an unconditional `HelperEntry callPrimitives callHost` handling immediate, 1-limb heap,
and multi-limb heap `Nat` operands across free-list reuse, bump allocation, and marked OOM in
both observing and bounded runs.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.IntOfNat

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Compiler.PrimitiveSignatures (Row Declared declared?)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.ExecSteps FirTalos.Linking
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw
  (terminatesWith_of_wp_closed run_trap_of_wp_closed wp_retypeRaw_append)
open FirTalos.Linking.IntArith FirTalos.Linking.Joint FirTalos.Linking.Joint.NumberArith
open FirTalos.Linking.Joint.IntArith
open FirTalos.Resident.Reuse Headroom
open FirTalos.Concrete.ResidentNat
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction allocateName oomTrapName oomFrontierMark)
open private exact_of_same_validate helperEntry_of_adapt
  from FirTalos.Binary.NatDecisionContract
open private coreCallee_trans coreEntry_of_ret coreEntry_of_noLocals coreEntry_of_same
  callIndex_of_mem_closed allocEntry_of_heapStart accessCore_of_vc_ml_mh
  notImport_of_closed found_of_closed oneLimb_lt_u64_and_words multiLimb_not_smallInt
  leafGive_int_matches content_readNat_elim decodePhysicalLanes_one_tobject answerIn_leafInt_eq
  clearFailure_eq_self
  from FirTalos.Binary.JointIntArith

/-! ## Section 1: Signature row and Lean impure-signature verification -/

/-- Checked source signature for `Int.ofNat` (owned `tobject` argument, `tobject` result). -/
def intOfNatRow : Fir.Compiler.PrimitiveSignatures.Row :=
  ⟨`Int.ofNat, [(.tobject, false)], .tobject⟩

-- Positive and negative probes against Lean's actual impure signature for `Int.ofNat`.
run_cmd Elab.Command.liftCoreM do
  let r := intOfNatRow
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

/-! ## Section 2: Transitive helper installation for `Int.ofNat` -/

/-- Complete minimal transitive closure installed whenever `Int.ofNat` survives pruning. -/
structure IntOfNatInstalled (sm : FwModule) (n : Wasm.Module) (g : Nat) where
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
  copyFromIdx : Nat
  copyFromActual : FwFunction
  copyFromFn : Wasm.Function
  copyFromAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx
  copyFromSame : Same ResidentBigNumeric.copyFromFunction copyFromActual
  copyFromAdapted : FirTalos.function sm copyFromActual = .ok copyFromFn
  copyFromFound : n.funcs[copyFromIdx]? = some copyFromFn
  decIdx : Nat
  decAt : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx
  ofNatIdx : Nat
  ofNatActual : FwFunction
  ofNatFn : Wasm.Function
  ofNatAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.intOfNatFunction.name) = some ofNatIdx
  ofNatSame : Same ResidentBigNumeric.intOfNatFunction ofNatActual
  ofNatAdapted : FirTalos.function sm ofNatActual = .ok ofNatFn
  ofNatFound : n.funcs[ofNatIdx]? = some ofNatFn

theorem intOfNatInstalled_of_compiled
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (there : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.intOfNatFunction.name) :
    Nonempty (IntOfNatInstalled art.linked (translated art.linked rows) g) := by
  have kept := compiled_intArithCore_ships compiled
  have hImpNil : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    simp [translated, Wasm.Module.memIs64, frontier.memory]
  have hON : ResidentBigNumeric.intOfNatFunction ∈ intArithNumericHelpers ++ intArithBigHelpers := by
    simp [intArithBigHelpers]
  have hVN := coreCallee_trans d kept _ ResidentBigNumeric.validateNaturalName hON there (by decide +kernel)
  have hVC := coreCallee_trans d kept ResidentBigNumeric.validateNaturalFunction
    ResidentBigNumeric.validateCommonName (by simp [intArithBigHelpers]) hVN (by decide +kernel)
  have hML := coreCallee_trans d kept _ ResidentBigNumeric.magnitudeLowName hON there (by decide +kernel)
  have hMH := coreCallee_trans d kept _ ResidentBigNumeric.magnitudeHighName hON there (by decide +kernel)
  have hMI := coreCallee_trans d kept _ ResidentNumeric.makeIntegerName hON there (by decide +kernel)
  have hOne := coreCallee_trans d kept ResidentNumeric.makeIntegerFunction
    ResidentNumeric.allocateOneLimbName (by simp [intArithNumericHelpers]) hMI (by decide +kernel)
  have hBA := coreCallee_trans d kept _ ResidentBigNumeric.allocateName hON there (by decide +kernel)
  have hOom := coreCallee_trans d kept ResidentBigNumeric.allocateFunction
    oomTrapName (by simp [intArithBigHelpers]) hBA (by decide +kernel)
  have hCF := coreCallee_trans d kept _ ResidentBigNumeric.copyFromName hON there (by decide +kernel)
  have hDecr := coreCallee_trans d kept _ ResidentRelease.decrementOnceName hON there (by decide +kernel)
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
  obtain ⟨cfI, cfAct, cfF, cfAt, cfSame, cfAd, cfIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.copyFromFunction
      (by simp [intArithBigHelpers]) hCF
  obtain ⟨onI, onAct, onF, onAt, onSame, onAd, onIn⟩ :=
    coreEntry_of_same d kept ResidentBigNumeric.intOfNatFunction hON there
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
    copyFromIdx := cfI, copyFromActual := cfAct, copyFromFn := cfF, copyFromAt := cfAt,
    copyFromSame := cfSame, copyFromAdapted := cfAd, copyFromFound := cfIn,
    decIdx := decI, decAt := decAt,
    ofNatIdx := onI, ofNatActual := onAct, ofNatFn := onF, ofNatAt := onAt,
    ofNatSame := onSame, ofNatAdapted := onAd, ofNatFound := onIn }⟩

theorem IntOfNatInstalled.validateNatural_runs {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : IntOfNatInstalled sm n g)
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

/-! ## Section 3: Arbitrary-precision allocating Wasm refinement for `Int.ofNat` -/

set_option maxRecDepth 2048 in
/-- **Arbitrary-precision allocating Wasm refinement for `Int.ofNat`** (immediate, 1-limb heap,
and multi-limb heap; reuse, bump, and marked OOM, with owned-argument decrement). -/
theorem intOfNat_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (inst : IntOfNatInstalled sm n g)
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {w : Word32} {v : Nat} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemRel : ResidentMemoryRel t b.mem)
    (hRep : NatWordRel t (UInt32.ofNat w.value) v)
    (hLive : LiveNaturalBlock a.host.runtime.heap w v)
    (hCntSafe : (naturalLimbs v).length ≤ 536870780) :
    IntOpOutcome n R view full g a b (Int.ofNat v)
      (fun b' wOut => ∀ b'', (∃ a'', R a'' b'') → Drops n inst.decIdx b' (UInt32.ofNat w.value) b'' →
        Wasm.TerminatesWith {} n inst.ofNatIdx b (.i32 (UInt32.ofNat w.value) :: tail)
          (fun final out => final = b'' ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.ofNatIdx b (.i32 (UInt32.ofNat w.value) :: tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  set count := (naturalLimbs v).length
  have hMagON : integerMagnitude (Int.ofNat v) = v := rfl
  have hSignON : integerSign (Int.ofNat v) = 0 := rfl
  have hDec := adapted_body_of_same_map [
    (ResidentBigNumeric.validateNaturalName, inst.validateNatIdx),
    (ResidentBigNumeric.magnitudeCountName, inst.access.magnitudeCountIdx),
    (ResidentBigNumeric.magnitudeLowName, inst.access.magnitudeLowIdx),
    (ResidentBigNumeric.magnitudeHighName, inst.access.magnitudeHighIdx),
    (ResidentNumeric.makeIntegerName, inst.makeIntIdx),
    (ResidentBigNumeric.allocateName, inst.bigAllocIdx),
    (ResidentBigNumeric.copyFromName, inst.copyFromIdx),
    (ResidentRelease.decrementOnceName, inst.decIdx)]
    inst.ofNatSame inst.ofNatAdapted
    (by simp [inst.validateNatAt, inst.access.magnitudeCountAt, inst.access.magnitudeLowAt,
      inst.access.magnitudeHighAt, inst.makeIntAt, inst.bigAllocAt, inst.copyFromAt, inst.decAt])
    (prog := [
      .const 0, .localSet 4,
      .localGet 0, .call inst.validateNatIdx,
      .localGet 0, .localGet 4, .call inst.access.magnitudeCountIdx, .localSet 5,
      .localGet 5, .const 1, .eq,
      .iff 0 0
        ([.localGet 0, .localGet 4, .const 0, .call inst.access.magnitudeLowIdx, .localSet 6,
          .localGet 0, .localGet 4, .const 0, .call inst.access.magnitudeHighIdx, .localSet 7,
          .const 0, .localGet 6, .localGet 7, .call inst.makeIntIdx, .localSet 1] ++
          (dropCode 0 inst.decIdx ++
           [.localGet 1, .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
            .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]))
        ([.const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .const 0, .localGet 5,
          .call inst.bigAllocIdx, .localSet 1,
          .localGet 0, .localGet 4, .localGet 1, .const 0, .localGet 5, .call inst.copyFromIdx] ++
          (dropCode 0 inst.decIdx ++
           [.localGet 1, .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
            .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]))]) rfl
  have hNP : inst.ofNatFn.numParams = 1 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : inst.ofNatFn.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : inst.ofNatFn.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  have hInitEq : inst.ofNatFn.toLocals
      ((Wasm.Value.i32 (UInt32.ofNat w.value) :: tail).take inst.ofNatFn.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  have hValRun := inst.validateNatural_runs hMemRel hRep (tail := [])
  have hCntRun := inst.access.magnitudeCount_runs inst.closed hMemRel (MagWordRel.ofNat hRep) (tail := [])
  have hPrefix : ∀ (Q : Wasm.Assertion Unit),
      Wasm.wp n ([.iff 0 0
        ([.localGet 0, .localGet 4, .const 0, .call inst.access.magnitudeLowIdx, .localSet 6,
          .localGet 0, .localGet 4, .const 0, .call inst.access.magnitudeHighIdx, .localSet 7,
          .const 0, .localGet 6, .localGet 7, .call inst.makeIntIdx, .localSet 1] ++
          (dropCode 0 inst.decIdx ++
           [.localGet 1, .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
            .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]))
        ([.const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .const 0, .localGet 5,
          .call inst.bigAllocIdx, .localSet 1,
          .localGet 0, .localGet 4, .localGet 1, .const 0, .localGet 5, .call inst.copyFromIdx] ++
          (dropCode 0 inst.decIdx ++
           [.localGet 1, .localSet 1, .const 0, .load32 0, .localSet 2, .const 0, .localGet 1, .store32 0,
            .const 0, .load32 0, .localSet 3, .const 0, .localGet 2, .store32 0, .localGet 3, .ret]))] ++
        FirTalos.functionTerminal sm inst.ofNatActual) Q b
        { params := [.i32 (UInt32.ofNat w.value)],
          locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 0],
          values := [.i32 (if UInt32.ofNat count = 1 then 1 else 0)] } →
      Wasm.wp n inst.ofNatFn.body Q b
        (inst.ofNatFn.toLocals ((Wasm.Value.i32 (UInt32.ofNat w.value) :: tail).take inst.ofNatFn.numParams).reverse) := by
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
      (MagWordRel.ofNat hRep) (by decide : 0 < UInt32.size) (tail := [])
    have hHigh0 := inst.access.magnitudeLimb_any_runs inst.closed (part := .high) hMemRel
      (MagWordRel.ofNat hRep) (by decide : 0 < UInt32.size) (tail := [])
    rw [hLo0] at hLow0; rw [hHi0] at hHigh0
    by_cases hSmall : WordSize.bits32.isSmallInt (Int.ofNat v) = true
    · have hBnd := smallInt_bounds hSmall
      rw [Int.ofNat_eq_natCast] at hBnd
      have hLoEq : (UInt64.ofNat v).toUInt32 = UInt32.ofNat v := by
        apply UInt32.toNat_inj.mp
        have hLt32 : v < UInt32.size := by simp [UInt32.size]; omega
        rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hLt64,
          UInt32.toNat_ofNat_of_lt' hLt32, Nat.mod_eq_of_lt hLt32]
      have hHiZero : ((UInt64.ofNat v) >>> (32 : UInt64)).toUInt32 = 0 := by
        apply UInt32.toNat_inj.mp
        simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hLt64,
          UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow, UInt32.toNat_zero]
        omega
      have hMkRun := makeInteger_immediate_runs inst.closed inst.oneLimbAt inst.makeIntAdapted
        inst.makeIntFound hSmall (b := b) (tail := [])
      rw [hMagON, hSignON] at hMkRun
      refine .immediate hSmall fun b'' ⟨_, rel''⟩ drops =>
        terminatesWith_of_wp_closed inst.closed inst.ofNatFound (hPrefix _ ?_)
      rw [hOne, show UInt32.ofNat 1 = (1 : UInt32) from rfl, ite_eq_left rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, List.length_cons, List.length_nil,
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
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (6 < 1) by decide, show 6 < 1 + 7 by decide, show 6 - 1 = 5 by decide,
        show ¬ (7 < 1) by decide, show 7 < 1 + 7 by decide, show 7 - 1 = 6 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hLoEq, hHiZero]
      refine Wasm.wp_call_tw hMkRun ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ (1 < 1) by decide, show 1 < 1 + 7 by decide, show 1 - 1 = 0 by decide,
        ↓reduceIte, List.set_cons_zero]
      refine wp_dropCode drops (fun _ => by simp [Wasm.Locals.get]) ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (1 < 1) by decide, show 1 < 1 + 7 by decide, show 1 - 1 = 0 by decide,
        ↓reduceIte, List.getElem?_cons_zero]
      refine wp_retypeRaw_append (pages_pos_of_allocating alloc rel'') rfl rfl rfl rfl rfl rfl ?_
      simp [FunctionBodyPost, hNP, hNR]
    · have hBig : WordSize.bits32.isSmallInt (Int.ofNat v) = false := by simpa using hSmall
      have hAl40 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude (Int.ofNat v))).length) =
          headerBytes + naturalLimbBytes := by
        rw [hMagON]; change align8 (32 + 8 * count) = 32 + 8; rw [hOne]; decide
      rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
          (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
          inst.memory32 (value := Int.ofNat v) (by rw [hMagON]; change count < 536870908; omega) with
        ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, _, _, _, _, _, hAllocRun, hRel'⟩ |
        ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
      · rw [hAl40] at hAllocRun hAddrFit hAddrIn
        have hMakeRun := makeInteger_oneLimb_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hBig hLt64 hAllocRun (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using Nat.le_of_lt hAddrFit)
          (by simpa [UInt32.toNat_ofNat_of_lt' addr.isLt] using hAddrIn) (tail := [])
        rw [hMagON, hSignON] at hMakeRun
        refine .allocated hBig s' rest addr _ hHost hRel' fun b'' ⟨_, rel''⟩ drops =>
          terminatesWith_of_wp_closed inst.closed inst.ofNatFound (hPrefix _ ?_)
        rw [hOne, show UInt32.ofNat 1 = (1 : UInt32) from rfl, ite_eq_left rfl]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, List.length_cons, List.length_nil,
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
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (6 < 1) by decide, show 6 < 1 + 7 by decide, show 6 - 1 = 5 by decide,
          show ¬ (7 < 1) by decide, show 7 < 1 + 7 by decide, show 7 - 1 = 6 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hMakeRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
          show ¬ (1 < 1) by decide, show 1 < 1 + 7 by decide, show 1 - 1 = 0 by decide,
          ↓reduceIte, List.set_cons_zero]
        refine wp_dropCode drops (fun _ => by simp [Wasm.Locals.get]) ?_
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (1 < 1) by decide, show 1 < 1 + 7 by decide, show 1 - 1 = 0 by decide,
          ↓reduceIte, List.getElem?_cons_zero]
        refine wp_retypeRaw_append (pages_pos_of_allocating alloc rel'') rfl rfl rfl rfl rfl rfl ?_
        simp [FunctionBodyPost, hNP, hNR]
      · rw [hAl40] at hAllocOom
        have hMakeOom := makeInteger_oneLimb_oom_runs inst.closed inst.oneLimbAt inst.allocAt
          inst.oneLimbAdapted inst.oneLimbFound inst.makeIntAdapted inst.makeIntFound
          hBig hLt64 hAllocOom (tail := [])
        rw [hMagON, hSignON] at hMakeOom
        refine .oom hBig (by rw [hMagON]; change count < 536870908; omega)
          ⟨hTakeNone, hNoRoomInner⟩ hFull hView
          (run_trap_of_wp_closed inst.closed inst.ofNatFound (hPrefix _ ?_))
        rw [hOne, show UInt32.ofNat 1 = (1 : UInt32) from rfl, ite_eq_left rfl]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, List.length_cons, List.length_nil,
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
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_const_cons,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (6 < 1) by decide, show 6 < 1 + 7 by decide, show 6 - 1 = 5 by decide,
          show ¬ (7 < 1) by decide, show 7 < 1 + 7 by decide, show 7 - 1 = 6 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        exact wp_call_trap hMakeOom rfl
  · have hGe2 : 2 ≤ count := by have := naturalLimbs_length_pos v; omega
    have hBig : WordSize.bits32.isSmallInt (Int.ofNat v) = false :=
      multiLimb_not_smallInt (by rw [hMagON]; exact hGe2)
    have hNe1 : UInt32.ofNat count ≠ 1 := by
      intro h; apply hOne
      have := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)] at this; exact this
    have hAlEq : align8 (headerBytes + naturalLimbBytes * count) = headerBytes + naturalLimbBytes * count := by
      simp only [align8, headerBytes, naturalLimbBytes]; omega
    rcases integer_allocBlock_dispatch alloc rel inst.allocAdapted
        (notImport_of_closed inst.closed _) (found_of_closed inst.closed inst.allocFound)
        inst.memory32 (value := Int.ofNat v) (by rw [hMagON]; change count < 536870908; omega) with
      ⟨s', rest, addr, b1, hHost, hAddrFit, hAddrIn, hPages1, hCap1, hLiveUnch, _, hAddrLoc, hAllocRun, hRel'⟩ |
      ⟨hTakeNone, hNoRoomInner, hAllocOom, hFull, hView⟩
    · rw [hMagON, hAlEq] at hAllocRun hAddrFit hAddrIn hAddrLoc
      have hAddrToNat : (UInt32.ofNat addr.value).toNat = addr.value := UInt32.toNat_ofNat_of_lt' addr.isLt
      have hBigRun := bigAllocate_int_runs inst.closed inst.oomAt inst.allocAt
        inst.bigAllocAdapted inst.bigAllocFound (by omega : count < 536870908) hAllocRun
        (by rw [hAddrToNat]; omega) (sign := 0) (tail := [])
      set mHdr := writeIntHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.integer.code
        integerSignMagnitudeMarker (UInt32.ofNat count) 0
        (UInt32.ofNat (headerBytes + naturalLimbBytes * count))
      have hFrame : ∀ (cur : Wasm.Store Unit),
          cur.mem.pages = b1.mem.pages →
          (∀ z, z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z →
            cur.mem.bytes z = mHdr.bytes z) →
          ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
          NatWordRel (memStateView cur.mem t.heapCursor t.released)
            (UInt32.ofNat w.value) v := fun cur hPcur hOutCur =>
        liveNatWordRel_frame_after_alloc hMemRel hRep hLive hPages1 (by rw [hPcur]) (by rw [hPcur]; exact hCap1)
          hLiveUnch (hAddrLoc.imp id fun ⟨blk, hm, ha, hb⟩ => ⟨blk, hm, congrArg Word32.value ha, hb⟩) fun z hz => by
            have hNotLimb : z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z := by
              rcases hz with h1 | h2
              · exact .inl (by omega)
              · exact .inr (by omega)
            rw [hOutCur z hNotLimb]
            exact writeIntHeader32_outside b1.mem (by rw [hAddrToNat]; omega)
              (by rw [hAddrToNat]; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega))
      have hCopyRun := copyFrom_mag_runs inst.closed inst.copyFromSame inst.copyFromAdapted
        inst.copyFromFound inst.access.magnitudeLowAt inst.access.magnitudeHighAt
        (b := { b1 with mem := mHdr }) (mag := v)
        (by change count < 536870908; omega)
        (by rw [hAddrToNat]; change addr.value + headerBytes + naturalLimbBytes * count ≤ UInt32.size; omega)
        (by simp only [mHdr, writeIntHeader32_pages]; rw [hAddrToNat]; change addr.value + headerBytes + naturalLimbBytes * count ≤ b1.mem.pages * wasmPageBytes; omega)
        (fun j cur hj hPc hOc => by
          have hP' : cur.mem.pages = b1.mem.pages := by simpa [mHdr] using hPc
          have hF := hFrame cur hP' (by simpa [hAddrToNat] using hOc)
          exact inst.access.magnitudeLow_runs inst.closed hF.1 (MagWordRel.ofNat hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := []))
        (fun j cur hj hPc hOc => by
          have hP' : cur.mem.pages = b1.mem.pages := by simpa [mHdr] using hPc
          have hF := hFrame cur hP' (by simpa [hAddrToNat] using hOc)
          exact inst.access.magnitudeHigh_runs inst.closed hF.1 (MagWordRel.ofNat hF.2)
            (by simp [UInt32.size]; omega) (idx := j) (tail := [])) (tail := [])
      have hFinalMem : writeLimbs32 mHdr (UInt32.ofNat addr.value) 0 (naturalLimbs v) =
          writeIntegerBytes b1.mem (UInt32.ofNat addr.value) (Int.ofNat v) := by
        have hEq := writeLimbs32_writeIntHeader32_eq_writeIntegerBytes b1.mem (UInt32.ofNat addr.value)
          (Int.ofNat v) (by rw [hAddrToNat, hMagON, hAlEq]; exact Nat.le_of_lt hAddrFit)
        have hAlEq' : align8 (headerBytes + naturalLimbBytes * (naturalLimbs v).length) =
            headerBytes + naturalLimbBytes * count := hAlEq
        simpa only [mHdr, hMagON, hSignON, hAlEq'] using hEq
      refine .allocated hBig s' rest addr _ hHost hRel' fun b'' ⟨_, rel''⟩ drops =>
        terminatesWith_of_wp_closed inst.closed inst.ofNatFound (hPrefix _ ?_)
      rw [ite_eq_right hNe1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append, Wasm.wp_const_cons,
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
      rw [hFinalMem]
      refine wp_dropCode drops (fun _ => by simp [Wasm.Locals.get]) ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (1 < 1) by decide, show 1 < 1 + 7 by decide, show 1 - 1 = 0 by decide,
        ↓reduceIte, List.getElem?_cons_zero]
      refine wp_retypeRaw_append (pages_pos_of_allocating alloc rel'') rfl rfl rfl rfl rfl rfl ?_
      simp [FunctionBodyPost, hNP, hNR]
    · rw [hMagON, hAlEq] at hAllocOom
      have hBigOom := bigAllocate_oom_alloc_runs inst.closed inst.oomAt inst.allocAt
        inst.bigAllocAdapted inst.bigAllocFound (by omega : count < 536870908) hAllocOom
        (k := ObjectKind.integer.code) (mk := integerSignMagnitudeMarker) (sg := 0) (tail := [])
      refine .oom hBig (by rw [hMagON]; change count < 536870908; omega)
        ⟨hTakeNone, hNoRoomInner⟩ hFull hView
        (run_trap_of_wp_closed inst.closed inst.ofNatFound (hPrefix _ ?_))
      rw [ite_eq_right hNe1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (5 < 1) by decide, show 5 < 1 + 7 by decide, show 5 - 1 = 4 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      exact wp_call_trap hBigOom rfl

/-! ## Section 4: `AnswerStep`, `ofNat_gives`, and `HelperEntry callPrimitives callHost` -/

/-- Lift an `IntOpOutcome` (whose post-decrement continuation receives `∃ a'', R a'' b''`)
to `AnswerStep`. -/
private theorem intOpOutcome_answer_owned {V : Type} {n : Wasm.Module} {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full cut : Store Unit → Prop} {i g self : Nat} {a : Store Host} {b : Store Unit}
    {res : Int} {vs tail : List Wasm.Value} {word : Word32}
    (out : IntOpOutcome n R view full g a b res
      (fun b' x => ∀ b'', (∃ a'', R a'' b'') → Drops n self b' (UInt32.ofNat word.value) b'' →
        Wasm.TerminatesWith {} n i b vs fun final out => final = b'' ∧ out = .i32 (UInt32.ofNat x.value) :: tail)
      (∃ N, ∀ fuel ≥ N, Wasm.run fuel n i b vs {} = .Trap (setFrontierStore b g oomFrontierMark) "unreachable"))
    (rel : R a b) (clean : a.host.failure? = none) (frontier : a.host.runtime.heap.FrontierInvariant) :
    AnswerStep n i g self R view cut a b vs tail word
      (answerIn a.host.runtime.heap a.host.runtime.world (Leaf.give res)) := by
  rw [answerIn_leafInt_eq]
  rcases out with ⟨small, run⟩ | ⟨big, s', rest, addr, b', alloc, rel', run⟩ | ⟨big, count, room, _, seen, trap⟩
  · rw [ite_eq_left small]
    exact .inl ⟨_, _, b, rfl, by rw [replaceHeap_self clean]; exact rel, fun b'' r'' drops => run b'' r'' drops⟩
  · rw [ite_eq_right (by rw [big]; decide)]
    unfold Primitives.place
    rw [alloc]
    exact .inl ⟨_, _, b', rfl, by rw [clearFailure_eq_self clean] at rel'; exact rel',
      fun b'' r'' drops => run b'' r'' drops⟩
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

theorem ofNat_gives {mod : Spec.Module} {entry : Name} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
    (p : ProgramFacts mod entry) (decl : Declared mod intOfNatRow) (name : q.name = ``Int.ofNat)
    (wf : q.wellFormed mod) (typed : q.typed h = true) (live : LiveArgs h q.args) :
    ∃ v c x, q.args = #[v] ∧ content h v = some c ∧ Leaf.read (α := Nat) c = some x ∧
      GivesOne q h v [c] (Leaf.give (Int.ofNat x)) :=
  unary_gives reads_nat p decl name rfl wf typed live rfl (by decide) rfl rfl (leafGive_int_matches _)

/-- The helper of `Int.ofNat` with Lean's signature: the `Nat` argument is owned. -/
noncomputable def entry : HelperEntry callPrimitives callHost where
  covers m t := ∃ n, t = .declaration n ∧ n = ``Int.ofNat ∧ Declared m intOfNatRow
  owns t := ∃ n, t = .declaration n ∧ n = ``Int.ofNat
  owned := fun ⟨n, eq, h, _⟩ => ⟨n, eq, h⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ n = ``Int.ofNat ∧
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
      obtain ⟨_, _, _, _, _, _, G⟩ := ofNat_gives p decl name wf typed live
      exact G.answers w mem.heap
    related := fun _ _ wf _ live _ mem vals ok => callHost_related _ wf live mem vals ok }
  installed := (subIntArithCode (P := (· = ``Int.ofNat)) (fun h => by rw [h]; simp [IsIntArithDecl])).installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, decl⟩ := covered
    have key : row.key = .external ``Int.ofNat := by
      have eq : targetOf art.source row = _ := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration ``Int.ofNat := eq
    rw [teq] at made
    obtain ⟨_, f, e, _, helper, call, rfl⟩ := made
    cases e
    obtain rfl : f = ResidentBigNumeric.intOfNatFunction := by simpa [IntArithHelper] using helper
    have code : c (.declaration ``Int.ofNat) =
        [.call (.declaration ResidentBigNumeric.intOfNatFunction.name)] := by rw [call]; rfl
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ :=
      compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit code
    obtain ⟨k, fn, _, mem, name, _, found⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨o, oname, sig, quiet, hostAt, one⟩ := site.called (r := intOfNatRow) orig at_ key decl rfl
    obtain ⟨inst⟩ := intOfNatInstalled_of_compiled site.compiled site.bytes site.frontier ⟨k, mem, name⟩
    obtain rfl : inst.ofNatIdx = i := Option.some.inj (inst.ofNatAt.symm.trans idx)
    refine operation_of_step store mode (by simp [n, translated, site.bytes.closed])
      (BinaryModel.translated_emitted site.bytes) found at_ one hostAt quiet ?_
    intro a b args lanes tail rel dec here
    have dec : decodePhysicalLanes 0 [.tobject] args = .ok lanes := by rw [sig] at dec; exact dec
    obtain ⟨w, rfl, rfl⟩ := decodePhysicalLanes_one_tobject dec
    obtain ⟨q, h, am, qname, wf, typed, live, _, memRel, vals⟩ := here
    obtain ⟨v, x, y, argsEq, got, read, G⟩ := ofNat_gives site.program decl (qname.symm.trans oname) wf typed live
    have val : SpecValueRel am (.word32 w) v := by
      have := vals.2 0 (by simp)
      simpa [argsEq, ConcreteValue.ofLaneValue] using this
    obtain ⟨tMem, resident, mirror⟩ := (store.allocating.store rel).memory
    obtain ⟨rep, block, count⟩ := liveNatBlock_of_specValueRel mirror store.allocating.startBase resident
      memRel val G.alive (content_readNat_elim got read)
    rw [qname]
    exact G.call store.writing (site.releases inst.decAt) wf live memRel vals val
      (intOpOutcome_answer_owned
        (intOfNat_allocating_refines inst store.allocating rel resident rep block count (tail := tail))
        rel (store.clean rel) memRel.heap.frontier)

end FirTalos.Linking.Joint.IntOfNat

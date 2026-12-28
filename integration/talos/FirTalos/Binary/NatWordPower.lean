import Batteries.Tactic.OpenPrivate
import Fir.Compiler.NatAllocation
import FirTalos.Binary.LinkerNatMulDiv
import FirTalos.Binary.JointNatBitwise

/-!
# A word-sized result of a linked natural power

Recover the relevant rows from the surviving power helper in a closed,
compiled artifact. Specializing the ordinary allocator to the available
source charge excludes its failure branch. Transfer execution to the
decoded module by agreement at the actual call index.
-/

set_option autoImplicit false
namespace FirTalos.Linking.NatMulDiv

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.ExecSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open FirTalos.Binary.LinkerNatAddSubAlloc FirTalos.Linking.Headroom
open FirTalos.Linking.Joint.NatBitwise (Log2CoreInstalled)
open private log2CoreInstalled_of_mem callee_mem_of_valid from FirTalos.Binary.JointNatBitwise

open private powDispatch powTryWord powSingleBit powGeneric powPartBody powBitBody
  naturalPart naturalCount computePartCount validateInputs loadNaturalLimb limbAddress
  returnImmediate returnNatural64 asNaturalObject incrementLocal
  from Fir.Wasm.Emit.ResidentNatArithmetic

private theorem callees_append (xs ys : List Fir.Wasm.Instruction) :
    Renaming.callees (xs ++ ys) = Renaming.callees xs ++ Renaming.callees ys := by
  induction xs with
  | nil => simp [Renaming.callees]
  | cons i xs ih =>
    rw [List.cons_append, Renaming.callees_cons, ih, Renaming.callees_cons i xs, List.append_assoc]

private theorem power_callees (name : Name)
    (needed : name ∈ [ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
      ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName, ResidentNumeric.makeNaturalName]) :
    .declaration name ∈ Renaming.callees ResidentNatArithmetic.powFunction.body := by
  simp only [ResidentNatArithmetic.powFunction, powDispatch, powTryWord, powGeneric, powPartBody,
    naturalPart, naturalCount, computePartCount, validateInputs, loadNaturalLimb, limbAddress,
    returnImmediate, returnNatural64, asNaturalObject, incrementLocal, callees_append,
    Renaming.callees, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    false_or, Fir.Wasm.CallTarget.declaration.injEq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at needed
  grind only

/-- The caller needs the surviving power row. Validation of the closed
module supplies the calls, and compilation identifies their implementations. -/
private theorem power_rows {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (power : ∃ f ∈ art.linked.functions, Same ResidentNatArithmetic.powFunction f) :
    ∃ (inst : Log2CoreInstalled art.linked (translated art.linked rows) g)
      (p : PowerInstalled art.linked (translated art.linked rows)),
      p.toNatCoreInstalled = inst.core := by
  obtain ⟨f, member, same⟩ := power
  obtain ⟨idx, fn, atName, _, adapted, found⟩ := decoded_func_of_mem d member
  rw [same.name] at atName
  have calls (callee : Name)
      (mem : callee ∈ [ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
        ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName, ResidentNumeric.makeNaturalName]) :
      ∃ k ∈ art.linked.functions, k.name = callee :=
    callee_mem_of_valid d.valid d.closed member (by rw [same.body]; exact power_callees callee mem)
  obtain ⟨inst⟩ := log2CoreInstalled_of_mem compiled d frontier
    (calls _ (by simp)) (calls _ (by simp)) (calls _ (by simp))
    (calls _ (by simp)) (calls _ (by simp))
  refine ⟨inst, {
      toNatCoreInstalled := inst.core
      powIdx := idx, powActual := f, powFn := fn, powSame := same, powAt := atName
      powAdapted := adapted
      powNotImport := by simp [inst.closed]
      powInstalled := by simpa [inst.closed] using found }, rfl⟩

private theorem decoded_call {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {idx : Nat} {b : Store Unit}
    {args : List Wasm.Value} {post : Store Unit → List Wasm.Value → Prop}
    (d : Decoded source bytes rows decoded)
    (run : Wasm.TerminatesWith {} (translated source rows) idx b args post) :
    Wasm.TerminatesWith {} decoded idx b args post := by
  obtain ⟨N, all⟩ := run
  refine ⟨N, fun fuel enough => ?_⟩
  obtain ⟨values, out, executed, ok⟩ := all fuel enough
  exact ⟨values, out, (run_eq d {} fuel idx b args).trans executed, ok⟩

/-- Agreement at the regular word-power call. A tagged result returns
without touching the store. A heap result consumes just the host's one
allocation, whether that allocation reuses a block or grows memory.
The cursor and charge inequalities are the per-call parts of headroom. -/
theorem decoded_word_power
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (power : ∃ f ∈ art.linked.functions, Same ResidentNatArithmetic.powFunction f)
    {T : Table} {init : TargetInit} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit} {x y base spent : Nat} {tail : List Wasm.Value}
    (rel : RoomStore (translated art.linked rows) T (linkedReportFinish art.linked) g
      init.world dispatch descriptors a b)
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload)
    (fits : x ^ y < UInt64.size)
    (limit : base + floorBytes < wordModulus)
    (cursor : a.host.runtime.heap.heapCursor ≤ base + spent)
    (paid : spent + NatAllocation.charge (x ^ y) ≤ floorBytes) :
    ∃ idx, FirTalos.callIndex? art.linked (.declaration ResidentNatArithmetic.powFunction.name) = some idx ∧
    ((x ^ y ≤ maxImmediatePayload ∧
      Wasm.TerminatesWith {} decoded idx b (.i32 (encNat y) :: .i32 (encNat x) :: tail)
        (fun final vs => final = b ∧ vs = .i32 (encNat (x ^ y)) :: tail)) ∨
    (maxImmediatePayload < x ^ y ∧
      ∃ s' rest addr b',
        allocateIn (allocateNatural · (x ^ y)) a.host.runtime.heap.released a.host.runtime.heap =
          .ok (s', rest, addr) ∧
        s'.heapCursor ≤ a.host.runtime.heap.heapCursor + NatAllocation.charge (x ^ y) ∧
        RoomStore (translated art.linked rows) T (linkedReportFinish art.linked) g
          init.world dispatch descriptors (setHeap (clearFailure a) s' rest) b' ∧
        Wasm.TerminatesWith {} decoded idx b (.i32 (encNat y) :: .i32 (encNat x) :: tail)
          (fun final vs => final = b' ∧ vs = .i32 (UInt32.ofNat addr.value) :: tail))) := by
  obtain ⟨inst, core, same⟩ := power_rows compiled d frontier power
  obtain ⟨t, mem, _⟩ := rel.1.store.memory
  refine ⟨core.powIdx, core.powAt, ?_⟩
  by_cases small : x ^ y ≤ maxImmediatePayload
  · exact .inl ⟨small, decoded_call d (terminatesWith_powFunction_immediate core mem hx hy small)⟩
  have large := Nat.lt_of_not_ge small
  have cost := NatAllocation.result_le_charge (x ^ y)
  have room : a.host.runtime.heap.heapCursor + naturalAllocationBytes (x ^ y) < wordModulus := by omega
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < heapBase) (Nat.le_trans rel.1.startBase rel.1.startLe)
  obtain ⟨_, _, _, allocation, delta⟩ := NatAllocation.allocate_in_bound rel.1.frontier
    (x ^ y) a.host.runtime.heap.released ⟨pos, room.le⟩
  have report := reportDescriptor_eq_of_memory_eq (agreement d).memory
  have info := reportDescriptor_eq_linked d
  rw [← report] at info
  have startFits := Nat.le_trans rel.1.startLe rel.1.store.lists.fits.le
  have allocating := roomAllocating (T := T) (init := init) (g := g)
    (world0 := init.world) (dispatch := dispatch) (descriptors := descriptors)
    rel.1.startBase (info.1.symm ▸ linkedReportStart_ge_heapBase art.linked)
    (by change 8 ≤ align8 (8 + 65536); decide) info.2.le startFits
  obtain ⟨count, within, pages⟩ := roomStore_natural_no_oom rel large room
  have dispatchRun := natural_allocBlock_dispatch allocating rel inst.allocAdapted
    (by simp [inst.closed]) (by simpa [inst.closed] using inst.allocFound)
    inst.memory32 large count
  rcases dispatchRun with hit | miss
  · obtain ⟨s', rest, addr, b₁, ok, address, inBounds, _, _, _, _, _, run, next⟩ := hit
    have extent := (naturalAllocationBytes_heap_eq large).2
    rw [extent, (naturalLimbs_length_eq_one_iff _).mpr fits, Nat.mul_one] at address inBounds run
    have mk := makeNatural_oneLimb_runs (idx := inst.core.makeNaturalIdx) (tail := [])
      inst.closed inst.oneLimbCall inst.allocCall inst.makeNatAdapted inst.makeNatFound
      inst.oneLimbAdapted inst.oneLimbFound large fits run
      (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; exact address.le)
      (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; exact inBounds)
    have index : core.makeNaturalIdx = inst.core.makeNaturalIdx := by rw [← same]
    rw [← index] at mk
    have low : (UInt64.ofNat (x ^ y)).toUInt32 = UInt32.ofNat (x ^ y) := by simp
    have high : (UInt64.ofNat (x ^ y) >>> (32 : UInt64)).toUInt32 =
        UInt32.ofNat (x ^ y / 2^32) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat', UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
        UInt64.toNat_ofNat_of_lt' fits, Nat.shiftRight_eq_div_pow]
      rfl
    rw [high, low] at mk
    refine .inr ⟨large, s', rest, addr, _, ok, ?_, next, decoded_call d
      (terminatesWith_powFunction_word core mem hx hy fits ?_ mk)⟩
    · cases Except.ok.inj (allocation.symm.trans ok)
      omega
    · intro h
      exact False.elim (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (by decide : 1 ≤ maxImmediatePayload) large) h)
  · obtain ⟨_, tooBig, _⟩ := miss
    rcases tooBig with endBad | ⟨_, capBad⟩ <;> omega

end FirTalos.Linking.NatMulDiv

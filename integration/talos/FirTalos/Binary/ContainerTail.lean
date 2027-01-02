module

public import Fir.Wasm.Emit.ResidentContainerLayout
public import FirTalos.Correctness.Adapter
public import FirTalos.ResidentArrayReads
public import FirTalos.Binary.LinkerAllocBlock

/-!
# Adaptation of shared resident-container tail clearing

The three emitters share the source loops in `ResidentContainerLayout`. This
module gives that source one lowering equation and one semantic proof for each
shape. Caller memories are arbitrary. A successful body clears exactly its
half-open tail, preserves all other bytes and leaves the caller cursor at the
end offset. Only cursor and end offsets need the indicated alignment.
The models of the Wasm stores allow any in-bounds base address.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ContainerTail

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete FirTalos.Correctness
open Fir.Wasm.Emit.ResidentContainerLayout

/-- Compose two total-correctness proofs when the first program returns the
exact fallthrough state consumed by the second. -/
theorem wp_append_exact_fallthrough {host : Type} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {initial next : Wasm.Store host}
    {locals nextLocals : Wasm.Locals} {first suffix : Wasm.Program}
    {Q : Wasm.Assertion host}
    (hFirst : Wasm.wp module first
      (fun result => result = .Fallthrough next nextLocals) initial locals env)
    (hSuffix : Wasm.wp module suffix Q next nextLocals env) :
    Wasm.wp module (first ++ suffix) Q initial locals env := by
  have execAppend : ∀ program fuel initialStore initialLocals,
      Wasm.exec fuel module initialStore initialLocals (program ++ suffix) env =
        match Wasm.exec fuel module initialStore initialLocals program env with
        | .Fallthrough nextStore nextFrame =>
            Wasm.exec fuel module nextStore nextFrame suffix env
        | other => other := by
    intro program fuel initialStore initialLocals
    induction program generalizing initialStore initialLocals with
    | nil => simp [Wasm.exec]
    | cons instruction rest ih =>
        simp only [List.cons_append, Wasm.exec]
        cases executed : Wasm.execOne fuel module initialStore initialLocals
            instruction env <;> simp [ih]
  unfold Wasm.wp at hFirst hSuffix ⊢
  obtain ⟨firstFuel, hFirst⟩ := hFirst
  obtain ⟨suffixFuel, hSuffix⟩ := hSuffix
  refine ⟨max firstFuel suffixFuel, fun fuel enough => ?_⟩
  rw [execAppend first]
  rw [hFirst fuel (by omega)]
  exact hSuffix fuel (by omega)

private theorem mem_eq_of_pages_bytes {left right : Wasm.Mem}
    (pages : left.pages = right.pages) (bytes : ∀ i, left.bytes i = right.bytes i) :
    left = right := by
  cases left; cases right
  simp only [Mem.mk.injEq] at *
  exact ⟨pages, funext bytes⟩

private theorem fill_zero_extend (memory : Wasm.Mem) (start n k : Nat) :
    (memory.fill start n 0).fill (start + n) k 0 = memory.fill start (n + k) 0 := by
  apply mem_eq_of_pages_bytes (left := (memory.fill start n 0).fill (start + n) k 0)
    (right := memory.fill start (n + k) 0) rfl
  intro i
  by_cases first : start ≤ i ∧ i < start + n
  · have whole : start ≤ i ∧ i < start + (n + k) := by omega
    simp [Mem.fill, first, whole]
  · by_cases second : start + n ≤ i ∧ i < start + n + k
    · have whole : start ≤ i ∧ i < start + (n + k) := by omega
      simp [Mem.fill, second, whole]
    · have whole : ¬ (start ≤ i ∧ i < start + (n + k)) := by omega
      simp [Mem.fill, first, second, whole]

private theorem write8_zero_as_fill (memory : Wasm.Mem) (address : UInt32) :
    memory.write8 address 0 = memory.fill address.toNat 1 0 := by
  apply mem_eq_of_pages_bytes (left := memory.write8 address 0)
    (right := memory.fill address.toNat 1 0) rfl
  intro i
  by_cases inside : i = address.toNat
  · subst i
    simp [Mem.write8, Mem.fill]
  · change (if i = address.toNat then 0 else memory.bytes i) =
      (if address.toNat ≤ i ∧ i < address.toNat + 1 then 0 else memory.bytes i)
    by_cases hFill : address.toNat ≤ i ∧ i < address.toNat + 1
    · have hEq : i = address.toNat := by omega
      exact False.elim (inside hEq)
    · rw [ite_eq_right inside, ite_eq_right hFill]

private theorem write32_zero_as_fill (memory : Wasm.Mem) (address : UInt32) :
    memory.write32 address 0 = memory.fill address.toNat 4 0 := by
  apply mem_eq_of_pages_bytes (left := memory.write32 address 0)
    (right := memory.fill address.toNat 4 0) rfl
  intro i
  by_cases inside : address.toNat ≤ i ∧ i < address.toNat + 4
  · obtain ⟨r, hr, rfl⟩ : ∃ r, r < 4 ∧ i = address.toNat + r := by
      refine ⟨i - address.toNat, ?_, ?_⟩ <;> omega
    rw [FirTalos.Linking.mem_write32_byte_inside hr]
    simp [Mem.fill, LinearMemory.byte32, hr]
  · have outside : i < address.toNat ∨ address.toNat + 4 ≤ i := by omega
    rw [FirTalos.Linking.mem_write32_byte_outside outside]
    simp [Mem.fill, inside]

private theorem write64_zero_as_fill (memory : Wasm.Mem) (address : UInt32) :
    memory.write64 address 0 = memory.fill address.toNat 8 0 := by
  apply mem_eq_of_pages_bytes (left := memory.write64 address 0)
    (right := memory.fill address.toNat 8 0) rfl
  intro i
  by_cases inside : address.toNat ≤ i ∧ i < address.toNat + 8
  · obtain ⟨r, hr, rfl⟩ : ∃ r, r < 8 ∧ i = address.toNat + r := by
      refine ⟨i - address.toNat, ?_, ?_⟩ <;> omega
    rw [FirTalos.Linking.mem_write64_byte_inside hr]
    simp [Mem.fill, LinearMemory.byte32, hr]
  · have outside : i < address.toNat ∨ address.toNat + 8 ≤ i := by omega
    rw [FirTalos.Linking.mem_write64_byte_outside outside]
    simp [Mem.fill, inside]

private theorem locals_set?_self {locals : Wasm.Locals} {index : Nat} {value : Wasm.Value}
    (get : locals.get index = some value) : locals.set? index value = some locals := by
  cases locals with
  | mk params values stack =>
    by_cases inParams : index < params.length
    · have hGet : params[index]? = some value := by simpa [Locals.get, inParams] using get
      obtain ⟨valid, rfl⟩ := List.getElem?_eq_some_iff.mp hGet
      simp [Locals.set?, inParams, List.set_getElem_self valid]
    · by_cases inLocals : index < params.length + values.length
      · have hGet : values[index - params.length]? = some value := by
          simpa [Locals.get, inParams, inLocals] using get
        obtain ⟨valid, rfl⟩ := List.getElem?_eq_some_iff.mp hGet
        have valid' : index - params.length < values.length := by omega
        simp [Locals.set?, inParams, inLocals, List.set_getElem_self valid']
      · simp [Locals.get, inParams, inLocals] at get

private theorem locals_get_after_set?_self {locals current : Wasm.Locals}
    {index : Nat} {value : Wasm.Value}
    (set : locals.set? index value = some current) :
    current.get index = some value := by
  cases locals with
  | mk params values stack =>
    by_cases inParams : index < params.length
    · simp only [Locals.set?, inParams, ↓reduceIte] at set
      cases set
      simp [Locals.get, inParams]
    · by_cases inLocals : index < params.length + values.length
      · simp only [Locals.set?, inParams, inLocals, ↓reduceIte] at set
        cases set
        have valid : index - params.length < values.length := by omega
        simp [Locals.get, inParams, inLocals, valid]
      · simp [Locals.set?, inParams, inLocals] at set

private theorem locals_get_values (locals : Wasm.Locals) (values : List Wasm.Value)
    (index : Nat) : ({ locals with values := values }).get index = locals.get index := rfl

private theorem locals_set?_values (locals : Wasm.Locals) (index : Nat)
    (value : Wasm.Value) (values : List Wasm.Value) :
    ({ locals with values := values }).set? index value =
      (locals.set? index value).map (fun changed => { changed with values := values }) := by
  cases locals with
  | mk params slots stack =>
    by_cases inParams : index < params.length
    · simp [Locals.set?, inParams]
    · by_cases inLocals : index < params.length + slots.length
      · simp [Locals.set?, inParams, inLocals]
      · simp [Locals.set?, inParams, inLocals]

private theorem locals_set?_valid {locals : Wasm.Locals} {index : Nat}
    {old new : Wasm.Value} (get : locals.get index = some old) :
    ∃ changed, locals.set? index new = some changed := by
  cases locals with
  | mk params values stack =>
    by_cases inParams : index < params.length
    · exact ⟨{ params := params.set index new, locals := values, values := stack }, by
        simp [Locals.set?, inParams]⟩
    · by_cases inLocals : index < params.length + values.length
      · let changed : Wasm.Locals :=
          { params := params, locals := values.set (index - params.length) new, values := stack }
        exact ⟨changed, by simp [Locals.set?, inParams, inLocals, changed]⟩
      · simp [Locals.get, inParams, inLocals] at get

private theorem locals_values_after_set? {locals current : Wasm.Locals}
    {index : Nat} {value : Wasm.Value}
    (set : locals.set? index value = some current) : current.values = locals.values := by
  cases locals with
  | mk params values stack =>
    by_cases inParams : index < params.length
    · simp only [Locals.set?, inParams, ↓reduceIte] at set
      cases set
      rfl
    · by_cases inLocals : index < params.length + values.length
      · simp only [Locals.set?, inParams, inLocals, ↓reduceIte] at set
        cases set
        rfl
      · simp [Locals.set?, inParams, inLocals] at set

private theorem locals_get_after_set?_other {locals current : Wasm.Locals}
    {index other : Nat} {value : Wasm.Value}
    (set : locals.set? index value = some current) (distinct : index ≠ other) :
    current.get other = locals.get other := by
  cases locals with
  | mk params values stack =>
    by_cases inParams : index < params.length
    · simp only [Locals.set?, inParams, ↓reduceIte] at set
      cases set
      by_cases otherInParams : other < params.length
      · have kept : (params.set index value)[other]'(by simpa using otherInParams) =
            params[other]'(otherInParams) :=
          List.getElem_set_ne distinct (by simpa using otherInParams)
        simpa [Locals.get, otherInParams] using kept
      · by_cases otherInLocals : other < params.length + values.length
        · simp [Locals.get, otherInParams, otherInLocals]
        · simp [Locals.get, otherInParams, otherInLocals]
    · by_cases inLocals : index < params.length + values.length
      · simp only [Locals.set?, inParams, inLocals, ↓reduceIte] at set
        cases set
        by_cases otherInParams : other < params.length
        · simp [Locals.get, otherInParams]
        · by_cases otherInLocals : other < params.length + values.length
          · have distinct' : index - params.length ≠ other - params.length := by omega
            simp [Locals.get, otherInParams, otherInLocals, List.getElem?_set_ne distinct']
          · simp [Locals.get, otherInParams, otherInLocals]
      · simp [Locals.set?, inParams, inLocals] at set

private theorem locals_set?_replace (locals : Wasm.Locals) (index : Nat)
    (first second : Wasm.Value) :
    (locals.set? index first).bind (fun changed => changed.set? index second) =
      locals.set? index second := by
  cases locals with
  | mk params values stack =>
    by_cases inParams : index < params.length
    · simp [Locals.set?, inParams, List.set_set]
    · by_cases inLocals : index < params.length + values.length
      · simp [Locals.set?, inParams, inLocals, List.set_set]
      · simp [Locals.set?, inParams, inLocals]

/-- The expected complete memory after clearing the interval starting at the
current cursor and ending at the allocation boundary. -/
def zeroTailFill (memory : Wasm.Mem) (address cursor endOffset : UInt32) : Wasm.Mem :=
  memory.fill (address.toNat + cursor.toNat) (endOffset.toNat - cursor.toNat) 0

@[simp] theorem zeroTailFill_pages (memory : Wasm.Mem) (address cursor endOffset : UInt32) :
    (zeroTailFill memory address cursor endOffset).pages = memory.pages := by
  rfl

theorem zeroTailFill_bytes (memory : Wasm.Mem) (address cursor endOffset : UInt32) (i : Nat) :
    (zeroTailFill memory address cursor endOffset).bytes i =
      if address.toNat + cursor.toNat ≤ i ∧ i < address.toNat + endOffset.toNat then
        0 else memory.bytes i := by
  by_cases ordered : cursor.toNat ≤ endOffset.toNat
  · have lengthEq : address.toNat + cursor.toNat + (endOffset.toNat - cursor.toNat) =
        address.toNat + endOffset.toNat := by omega
    simp [zeroTailFill, Mem.fill, lengthEq]
  · have endLe : endOffset.toNat ≤ cursor.toNat := by omega
    have lengthZero : endOffset.toNat - cursor.toNat = 0 := Nat.sub_eq_zero_of_le endLe
    have intervalEmpty : ¬ (address.toNat + cursor.toNat ≤ i ∧
        i < address.toNat + endOffset.toNat) := by omega
    simp [zeroTailFill, Mem.fill, lengthZero, intervalEmpty]

@[simp] theorem zeroTailFill_byte (memory : Wasm.Mem) (address cursor endOffset : UInt32)
    (i : UInt32) (inside : address.toNat + cursor.toNat ≤ i.toNat ∧
      i.toNat < address.toNat + endOffset.toNat) :
    (zeroTailFill memory address cursor endOffset).read8 i = 0 := by
  simp [Mem.read8, zeroTailFill_bytes, inside]

@[simp] theorem zeroTailFill_byte_out (memory : Wasm.Mem) (address cursor endOffset : UInt32)
    (i : UInt32) (outside : ¬ (address.toNat + cursor.toNat ≤ i.toNat ∧
      i.toNat < address.toNat + endOffset.toNat)) :
    (zeroTailFill memory address cursor endOffset).read8 i = memory.read8 i := by
  simp [Mem.read8, zeroTailFill_bytes, outside]

/-- Clearing a prefix and then its adjacent suffix is the same exact fill as
clearing the combined interval. -/
theorem zeroTailFill_extend (memory : Wasm.Mem) (address cursor middle endOffset : UInt32)
    (cursorLeMiddle : cursor.toNat ≤ middle.toNat)
    (middleLeEnd : middle.toNat ≤ endOffset.toNat) :
    zeroTailFill (zeroTailFill memory address cursor middle) address middle endOffset =
      zeroTailFill memory address cursor endOffset := by
  unfold zeroTailFill
  calc
    (memory.fill (address.toNat + cursor.toNat) (middle.toNat - cursor.toNat) 0).fill
        (address.toNat + middle.toNat) (endOffset.toNat - middle.toNat) 0 =
      (memory.fill (address.toNat + cursor.toNat) (middle.toNat - cursor.toNat) 0).fill
        (address.toNat + cursor.toNat + (middle.toNat - cursor.toNat))
        (endOffset.toNat - middle.toNat) 0 := by congr 1; omega
    _ = memory.fill (address.toNat + cursor.toNat)
        ((middle.toNat - cursor.toNat) + (endOffset.toNat - middle.toNat)) 0 :=
          fill_zero_extend _ _ _ _
    _ = memory.fill (address.toNat + cursor.toNat) (endOffset.toNat - cursor.toNat) 0 := by
          congr 1; omega

private theorem zeroTailLowBitsNat (cursor : UInt32) :
    (cursor &&& (7 : UInt32)).toNat = cursor.toNat % 8 := by
  have maskNat : (7 : UInt32).toNat = 7 :=
    UInt32.toNat_ofNat_of_lt' (by decide : 7 < UInt32.size)
  rw [UInt32.toNat_and, maskNat]
  exact Nat.and_two_pow_sub_one_eq_mod cursor.toNat 3

private theorem zeroTailLowBitsEqZero (cursor : UInt32) :
    cursor &&& (7 : UInt32) = 0 ↔ cursor.toNat % 8 = 0 := by
  constructor
  · intro maskZero
    have natZero := congrArg UInt32.toNat maskZero
    rw [zeroTailLowBitsNat] at natZero
    exact natZero
  · intro modZero
    apply UInt32.toNat_inj.mp
    rw [zeroTailLowBitsNat, modZero]
    rfl

private theorem zeroTailNatAndFour (n : Nat) : n &&& 4 = n % 8 &&& 4 := by
  calc
    n &&& 4 = n &&& (7 &&& 4) := by norm_num
    _ = (n &&& 7) &&& 4 := by rw [Nat.and_assoc]
    _ = n % 8 &&& 4 := by rw [Nat.and_two_pow_sub_one_eq_mod n 3]

private theorem zeroTailResidue8OfMultiple4 (n : Nat) (multiple4 : n % 4 = 0) :
    n % 8 = 0 ∨ n % 8 = 4 := by
  have modMod : n % 8 % 4 = 0 := by
    rw [Nat.mod_mod_of_dvd n (by norm_num : 4 ∣ 8)]
    exact multiple4
  omega

private theorem zeroTailBit4EqZero (cursor : UInt32) (aligned4 : cursor.toNat % 4 = 0) :
    (cursor &&& (4 : UInt32)).toNat = 0 ↔ cursor.toNat % 8 = 0 := by
  have maskNat : (cursor &&& (4 : UInt32)).toNat = cursor.toNat % 8 &&& 4 := by
    rw [UInt32.toNat_and, show (4 : UInt32).toNat = 4 from rfl]
    exact zeroTailNatAndFour cursor.toNat
  have residue := zeroTailResidue8OfMultiple4 cursor.toNat aligned4
  constructor
  · intro maskZero
    rcases residue with residueZero | residueFour
    · exact residueZero
    · have lowBitZero : cursor.toNat &&& 4 = 0 := by simpa using maskZero
      rw [zeroTailNatAndFour, residueFour] at lowBitZero
      norm_num at lowBitZero
  · intro residueZero
    rw [residueZero] at maskNat
    simpa using maskNat

private theorem zeroTailBit4Nonzero {cursor : UInt32} (aligned4 : cursor.toNat % 4 = 0)
    (maskNonzero : cursor &&& (4 : UInt32) ≠ 0) : cursor.toNat % 8 = 4 := by
  have residue := zeroTailResidue8OfMultiple4 cursor.toNat aligned4
  rcases residue with residueZero | residueFour
  · have bitZero : (cursor &&& (4 : UInt32)).toNat = 0 :=
      (zeroTailBit4EqZero cursor aligned4).mpr residueZero
    exact False.elim (maskNonzero (UInt32.toNat_inj.mp bitZero))
  · exact residueFour

/-- The target-level loop produced by lowering `zeroTailAligned64Body`. The
loop branch is depth one inside its conditional. -/
def zeroTailAligned64Program (address cursor endOffset : Nat) : Wasm.Program :=
  [.loop 0 0 [
    .localGet cursor, .localGet endOffset, .ltU,
    .iff 0 0 [
      .localGet address, .localGet cursor, .add, .constI64 0, .store64 0,
      .localGet cursor, .const 8, .add, .localSet cursor, .br 1] []]]

/-- The byte-prefix loop followed by the shared aligned 64-bit loop. -/
def zeroTailBytesProgram (address cursor endOffset : Nat) : Wasm.Program :=
  [.loop 0 0 [
    .localGet cursor, .const 7, .and,
    .iff 0 0 [
      .localGet address, .localGet cursor, .add, .const 0, .store8 0,
      .localGet cursor, .const 1, .add, .localSet cursor, .br 1] []]] ++
    zeroTailAligned64Program address cursor endOffset

/-- The optional 32-bit prefix store followed by the shared aligned
64-bit loop. -/
def zeroTailWords32Program (address cursor endOffset : Nat) : Wasm.Program :=
  [.localGet cursor, .const 4, .and,
   .iff 0 0 [
      .localGet address, .localGet cursor, .add, .const 0, .store32 0,
      .localGet cursor, .const 4, .add, .localSet cursor] []] ++
    zeroTailAligned64Program address cursor endOffset

private theorem aligned_lowered
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {labels : FirTalos.LabelContext}
    {address cursor endOffset loopLabel : Lean.FVarId} {a c e : Nat}
    (addressFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) address = some a)
    (cursorFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) cursor = some c)
    (endFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) endOffset = some e) :
    FirTalos.instructions sm f labels (zeroTailAligned64Body address cursor endOffset loopLabel) =
      .ok (zeroTailAligned64Program a c e) := by
  have target : FirTalos.findLabel? (none :: some loopLabel :: labels) loopLabel = some 1 := by
    simp [FirTalos.findLabel?]
  simp only [zeroTailAligned64Body, zeroTailAligned64Program,
    FirTalos.instructions, FirTalos.instruction,
    addressFound, cursorFound, endFound, target,
    Bind.bind, Except.bind, pure, Except.pure]

theorem instructions_zeroTailAligned64Body
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {labels : FirTalos.LabelContext}
    {address cursor endOffset loopLabel : Lean.FVarId} {a c e : Nat}
    (addressFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) address = some a)
    (cursorFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) cursor = some c)
    (endFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) endOffset = some e) :
    FirTalos.instructions sm f labels (zeroTailAligned64Body address cursor endOffset loopLabel) =
      .ok (zeroTailAligned64Program a c e) :=
  aligned_lowered addressFound cursorFound endFound

theorem instructions_zeroTailBytesBody
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {labels : FirTalos.LabelContext}
    {address cursor endOffset byteLoopLabel wordLoopLabel : Lean.FVarId} {a c e : Nat}
    (addressFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) address = some a)
    (cursorFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) cursor = some c)
    (endFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) endOffset = some e) :
    FirTalos.instructions sm f labels
      (zeroTailBytesBody address cursor endOffset byteLoopLabel wordLoopLabel) =
      .ok (zeroTailBytesProgram a c e) := by
  have byteTarget : FirTalos.findLabel? (none :: some byteLoopLabel :: labels) byteLoopLabel = some 1 := by
    simp [FirTalos.findLabel?]
  have hPrefix : FirTalos.instructions sm f labels
      [.loop byteLoopLabel [
        .localGet cursor, .i32Const .uint32 7, .i32And,
        .ifElse [
          .localGet address, .localGet cursor, .i32Add, .i32Const .uint32 0,
          .i32Store8 .uint32 0, .localGet cursor, .i32Const .uint32 1,
          .i32Add, .localSet cursor, .br byteLoopLabel] []]] =
    .ok [.loop 0 0 [
      .localGet c, .const 7, .and,
      .iff 0 0 [
        .localGet a, .localGet c, .add, .const 0, .store8 0,
        .localGet c, .const 1, .add, .localSet c, .br 1] []]] := by
    simp only [FirTalos.instructions, FirTalos.instruction,
      addressFound, cursorFound, byteTarget,
      Bind.bind, Except.bind, pure, Except.pure]
  unfold zeroTailBytesBody zeroTailBytesProgram
  exact FirTalos.ResidentArrayReads.instructions_append hPrefix
    (aligned_lowered addressFound cursorFound endFound)

theorem instructions_zeroTailWords32Body
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {labels : FirTalos.LabelContext}
    {address cursor endOffset wordLoopLabel : Lean.FVarId} {a c e : Nat}
    (addressFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) address = some a)
    (cursorFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) cursor = some c)
    (endFound : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) endOffset = some e) :
    FirTalos.instructions sm f labels
      (zeroTailWords32Body address cursor endOffset wordLoopLabel) =
      .ok (zeroTailWords32Program a c e) := by
  have hPrefix : FirTalos.instructions sm f labels
      [.localGet cursor, .i32Const .uint32 4, .i32And,
       .ifElse [
         .localGet address, .localGet cursor, .i32Add, .i32Const .uint32 0,
         .i32Store .uint32 0, .localGet cursor, .i32Const .uint32 4,
         .i32Add, .localSet cursor] []] =
    .ok [.localGet c, .const 4, .and,
      .iff 0 0 [
        .localGet a, .localGet c, .add, .const 0, .store32 0,
        .localGet c, .const 4, .add, .localSet c] []] := by
    simp only [FirTalos.instructions, FirTalos.instruction,
      addressFound, cursorFound,
      Bind.bind, Except.bind, pure, Except.pure]
  unfold zeroTailWords32Body zeroTailWords32Program
  exact FirTalos.ResidentArrayReads.instructions_append hPrefix
    (aligned_lowered addressFound cursorFound endFound)

/-- Exact fallthrough state for a successful tail-clear body. -/
def zeroTailPost {host : Type} (initial : Wasm.Store host) (locals : Wasm.Locals)
    (cursorIndex : Nat) (address cursor endOffset : UInt32) : Wasm.Assertion host :=
  fun result => ∃ locals',
    locals.set? cursorIndex (.i32 endOffset) = some locals' ∧
    result = .Fallthrough
      { initial with mem := zeroTailFill initial.mem address cursor endOffset } locals'

/-- Compose two adjacent tail-clear postconditions while retaining the
original frame and exact caller memory. -/
theorem zeroTailPost_extend {host : Type} {initial state : Wasm.Store host}
    {locals frame : Wasm.Locals} {cursorIndex : Nat}
    {address cursor middle endOffset : UInt32} {result : Wasm.Continuation host}
    (cursorSet : locals.set? cursorIndex (.i32 middle) = some frame)
    (stateEq : state = { initial with mem := zeroTailFill initial.mem address cursor middle })
    (cursorLeMiddle : cursor.toNat ≤ middle.toNat)
    (middleLeEnd : middle.toNat ≤ endOffset.toNat)
    (suffix : zeroTailPost state frame cursorIndex address middle endOffset result) :
    zeroTailPost initial locals cursorIndex address cursor endOffset result := by
  rcases suffix with ⟨finalLocals, finalSet, resultEq⟩
  have localReplace := locals_set?_replace locals cursorIndex (.i32 middle) (.i32 endOffset)
  rw [cursorSet] at localReplace
  have finalSetInitial : locals.set? cursorIndex (.i32 endOffset) = some finalLocals := by
    calc
      locals.set? cursorIndex (.i32 endOffset) = frame.set? cursorIndex (.i32 endOffset) :=
        localReplace.symm
      _ = some finalLocals := finalSet
  have memoryEq : state.mem.fill (address.toNat + middle.toNat)
      (endOffset.toNat - middle.toNat) 0 =
      zeroTailFill initial.mem address cursor endOffset := by
    rw [stateEq]
    exact zeroTailFill_extend initial.mem address cursor middle endOffset cursorLeMiddle middleLeEnd
  have finalStateEq :
      { state with mem := zeroTailFill state.mem address middle endOffset } =
        { initial with mem := zeroTailFill initial.mem address cursor endOffset } := by
    cases stateEq
    simpa [zeroTailFill] using memoryEq
  refine ⟨finalLocals, finalSetInitial, ?_⟩
  rw [resultEq, finalStateEq]

private def tailRemaining (endOffset : UInt32) (locals : Wasm.Locals)
    (cursorIndex : Nat) : Nat :=
  match locals.get cursorIndex with
  | some (.i32 cursor) => endOffset.toNat - cursor.toNat
  | _ => 0

/-- The aligned i64 loop clears its exact suffix in any memory placement and
leaves the caller frame as if only the cursor local had been set to `endOffset`.
The source-body adapter above identifies the actual emitted body with this
target program. -/
theorem wp_zeroTailAligned64Body {host : Type} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {initial : Wasm.Store host} {locals : Wasm.Locals}
    {addressIndex cursorIndex endIndex : Nat} {address cursor endOffset : UInt32}
    (addressGet : locals.get addressIndex = some (.i32 address))
    (cursorGet : locals.get cursorIndex = some (.i32 cursor))
    (endGet : locals.get endIndex = some (.i32 endOffset))
    (indicesDistinct : addressIndex ≠ cursorIndex ∧ addressIndex ≠ endIndex ∧ cursorIndex ≠ endIndex)
    (emptyStack : locals.values = [])
    (cursorLeEnd : cursor.toNat ≤ endOffset.toNat)
    (cursorAligned : cursor.toNat % 8 = 0)
    (endAligned : endOffset.toNat % 8 = 0)
    (addressNoWrap : address.toNat + endOffset.toNat ≤ UInt32.size)
    (memoryBound : address.toNat + endOffset.toNat ≤ initial.mem.pages * wasmPageBytes) :
    Wasm.wp module (zeroTailAligned64Program addressIndex cursorIndex endIndex)
      (zeroTailPost initial locals cursorIndex address cursor endOffset) initial locals env := by
  let invariant : Wasm.AssertionF host := fun state frame =>
    ∃ current, locals.set? cursorIndex (.i32 current) = some frame ∧
      frame.values = [] ∧
      frame.get addressIndex = some (.i32 address) ∧
      frame.get endIndex = some (.i32 endOffset) ∧
      cursor.toNat ≤ current.toNat ∧ current.toNat ≤ endOffset.toNat ∧
      current.toNat % 8 = 0 ∧
      state = { initial with mem := zeroTailFill initial.mem address cursor current }
  let measure : Wasm.Store host → Wasm.Locals → Nat :=
    fun _ frame => tailRemaining endOffset frame cursorIndex
  have init : invariant initial locals := by
    refine ⟨cursor, locals_set?_self cursorGet, emptyStack, addressGet, endGet,
      le_rfl, cursorLeEnd, cursorAligned, ?_⟩
    simp [zeroTailFill, Mem.fill_zero]
  apply Wasm.wp_loop_cons invariant measure init
  intro state frame inv
  rcases inv with ⟨current, cursorSet, frameStack, frameAddress, frameEnd,
    initialLeCurrent, currentLeEnd, currentAligned, stateEq⟩
  have currentGet : frame.get cursorIndex = some (.i32 current) :=
    locals_get_after_set?_self cursorSet
  have frameWithSameStack : { frame with values := frame.values } = frame := by
    rfl
  have endGetAfter : ({ frame with values := .i32 current :: frame.values }).get endIndex =
      some (.i32 endOffset) := by simpa [Locals.get] using frameEnd
  by_cases currentLt : current.toNat < endOffset.toNat
  · have currentLtU : current < endOffset := UInt32.lt_iff_toNat_lt.mpr currentLt
    have cursorPlusEightLeEnd : current.toNat + 8 ≤ endOffset.toNat := by
      have currentEqMultiple : current.toNat = 8 * (current.toNat / 8) := by
        have h := Nat.mod_add_div current.toNat 8
        rw [currentAligned] at h
        omega
      have endEqMultiple : endOffset.toNat = 8 * (endOffset.toNat / 8) := by
        have h := Nat.mod_add_div endOffset.toNat 8
        rw [endAligned] at h
        omega
      rw [currentEqMultiple, endEqMultiple]
      omega
    have nextCursor : (current + 8).toNat = current.toNat + 8 := by
      rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]
      exact Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt cursorPlusEightLeEnd endOffset.toNat_lt)
    have addressPlusCursorNoWrap : address.toNat + current.toNat < UInt32.size := by
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left currentLt address.toNat) addressNoWrap
    have storeAddressNat : (current + address).toNat = current.toNat + address.toNat := by
      rw [UInt32.toNat_add]
      exact Nat.mod_eq_of_lt (by simpa [Nat.add_comm] using addressPlusCursorNoWrap)
    have storeBound : (current + address).toNat + 8 ≤ state.mem.pages * wasmPageBytes := by
      rw [storeAddressNat, stateEq]
      simp only [zeroTailFill_pages]
      calc
        current.toNat + address.toNat + 8 = address.toNat + (current.toNat + 8) := by omega
        _ ≤ address.toNat + endOffset.toNat := Nat.add_le_add_left cursorPlusEightLeEnd _
        _ ≤ initial.mem.pages * wasmPageBytes := memoryBound
    have storeFits : (current + address).toNat + 8 ≤ state.mem.pages * 65536 := by
      simpa [wasmPageBytes] using storeBound
    have storeInBounds : ¬((current + address).toNat + 8 > state.mem.pages * 65536) :=
      Nat.not_lt_of_ge storeFits
    have stepMemory : state.mem.write64 (current + address) 0 =
        zeroTailFill initial.mem address cursor (current + 8) := by
      have storeStart : current.toNat + address.toNat =
          address.toNat + cursor.toNat + (current.toNat - cursor.toNat) := by omega
      calc
        state.mem.write64 (current + address) 0 =
            (zeroTailFill initial.mem address cursor current).write64 (current + address) 0 := by
              rw [stateEq]
        _ = (initial.mem.fill (address.toNat + cursor.toNat)
              (current.toNat - cursor.toNat) 0).fill
                (address.toNat + cursor.toNat + (current.toNat - cursor.toNat)) 8 0 := by
              simp only [zeroTailFill]
              rw [write64_zero_as_fill, storeAddressNat, storeStart]
        _ = initial.mem.fill (address.toNat + cursor.toNat)
              ((current.toNat - cursor.toNat) + 8) 0 :=
              fill_zero_extend _ _ _ _
        _ = zeroTailFill initial.mem address cursor (current + 8) := by
              simp only [zeroTailFill]
              rw [nextCursor]
              congr 1; omega
    obtain ⟨nextFrame, nextSetFrame⟩ :=
      locals_set?_valid (old := .i32 current) (new := .i32 (current + 8)) currentGet
    have nextSet : locals.set? cursorIndex (.i32 (current + 8)) = some nextFrame := by
      have replace := locals_set?_replace locals cursorIndex
        (.i32 current) (.i32 (current + 8))
      rw [cursorSet] at replace
      exact replace.symm.trans nextSetFrame
    have nextGet : nextFrame.get cursorIndex = some (.i32 (current + 8)) :=
      locals_get_after_set?_self nextSetFrame
    have nextAddress : nextFrame.get addressIndex = some (.i32 address) :=
      calc
        nextFrame.get addressIndex = locals.get addressIndex :=
          locals_get_after_set?_other nextSet indicesDistinct.1.symm
        _ = some (.i32 address) := addressGet
    have nextEnd : nextFrame.get endIndex = some (.i32 endOffset) :=
      calc
        nextFrame.get endIndex = locals.get endIndex :=
          locals_get_after_set?_other nextSet indicesDistinct.2.2
        _ = some (.i32 endOffset) := endGet
    have nextStack : nextFrame.values = [] := by
      rw [locals_values_after_set? nextSetFrame]
      rw [frameStack]
    have nextAdd : (8 : UInt32) + current = current + 8 := UInt32.add_comm _ _
    have zeroNat : (0 : UInt32).toNat = 0 := rfl
    have setWithStack :
        ({ frame with values := .i32 (current + 8) :: frame.values }).set?
          cursorIndex (.i32 (current + 8)) =
          some { nextFrame with values := .i32 (current + 8) :: frame.values } := by
      rw [locals_set?_values, nextSetFrame]
      rfl
    have nextFrameTrim : { nextFrame with values := frame.values } = nextFrame := by
      cases nextFrame; simp_all
    have nextFrameWithoutStack :
        ({ params := nextFrame.params, locals := nextFrame.locals } : Wasm.Locals) = nextFrame := by
      cases nextFrame; simp_all
    have stateAfter : { state with mem := state.mem.write64 (current + address) 0 } =
        { initial with mem := zeroTailFill initial.mem address cursor (current + 8) } := by
      cases stateEq
      simpa using stepMemory
    have stepInvariant : invariant
        { state with mem := state.mem.write64 (current + address) 0 } nextFrame := by
      refine ⟨current + 8, nextSet, nextStack, nextAddress, nextEnd, ?_, ?_, ?_, stateAfter⟩
      · omega
      · rw [nextCursor]
        omega
      · rw [nextCursor]
        omega
    have measureBefore : measure state frame = endOffset.toNat - current.toNat := by
      unfold measure tailRemaining
      rw [currentGet]
    have measureAfter :
        measure { state with mem := state.mem.write64 (current + address) 0 } nextFrame =
          endOffset.toNat - (current + 8).toNat := by
      unfold measure tailRemaining
      rw [nextGet]
    simp only [Wasm.wp_localGet_cons, currentGet,
      endGetAfter, Wasm.wp_ltU_cons, currentLtU]
    apply Wasm.wp_iff_cons (c := (1 : UInt32)) (vs := frame.values)
      (hStack := by simp [frameStack])
    simp only [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [locals_get_values,
      Wasm.wp_localGet_cons, frameAddress,
      Wasm.wp_add_cons, Wasm.wp_constI64_cons, Wasm.wp_store64_cons,
      UInt32.add_zero, Nat.add_zero, zeroNat, storeInBounds, ↓reduceIte,
      Wasm.wp_localGet_cons, currentGet, Wasm.wp_const_cons, Wasm.wp_add_cons,
      nextAdd, Wasm.wp_localSet_cons, setWithStack, nextFrameTrim, Wasm.wp_br_cons,
      measureBefore]
    constructor
    · simpa [nextFrameWithoutStack, frameStack] using stepInvariant
    · have hMeasure :
          measure { state with mem := state.mem.write64 (current + address) 0 } nextFrame <
            measure state frame := by
        rw [measureAfter, measureBefore, nextCursor]
        omega
      simpa [nextFrameWithoutStack, frameStack, measureBefore] using hMeasure
  · have currentEqNat : current.toNat = endOffset.toNat := by omega
    have currentEq : current = endOffset := UInt32.toNat_inj.mp currentEqNat
    have endGetAfterEq : ({ frame with values := .i32 endOffset :: frame.values }).get endIndex =
        some (.i32 endOffset) := by simpa [currentEq] using endGetAfter
    simp only [Wasm.wp_localGet_cons, currentGet,
      endGetAfterEq, Wasm.wp_ltU_cons, currentEq]
    apply Wasm.wp_iff_cons (c := (0 : UInt32)) (vs := frame.values)
      (hStack := by simp [frameStack])
    simp [Wasm.wp_nil]
    have frameSetEnd : locals.set? cursorIndex (.i32 endOffset) = some frame := by
      simpa [currentEq] using cursorSet
    unfold zeroTailPost
    refine ⟨frame, frameSetEnd, ?_⟩
    rw [stateEq, currentEq, frameWithSameStack]

/-- The byte-prefix loop followed by the shared aligned i64 loop clears any
valid suffix, including an unaligned starting cursor. -/
theorem wp_zeroTailBytesBody {host : Type} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {initial : Wasm.Store host} {locals : Wasm.Locals}
    {addressIndex cursorIndex endIndex : Nat} {address cursor endOffset : UInt32}
    (addressGet : locals.get addressIndex = some (.i32 address))
    (cursorGet : locals.get cursorIndex = some (.i32 cursor))
    (endGet : locals.get endIndex = some (.i32 endOffset))
    (indicesDistinct : addressIndex ≠ cursorIndex ∧ addressIndex ≠ endIndex ∧ cursorIndex ≠ endIndex)
    (emptyStack : locals.values = [])
    (cursorLeEnd : cursor.toNat ≤ endOffset.toNat)
    (endAligned : endOffset.toNat % 8 = 0)
    (addressNoWrap : address.toNat + endOffset.toNat ≤ UInt32.size)
    (memoryBound : address.toNat + endOffset.toNat ≤ initial.mem.pages * wasmPageBytes) :
    Wasm.wp module (zeroTailBytesProgram addressIndex cursorIndex endIndex)
      (zeroTailPost initial locals cursorIndex address cursor endOffset) initial locals env := by
  let invariant : Wasm.AssertionF host := fun state frame =>
    ∃ current, locals.set? cursorIndex (.i32 current) = some frame ∧
      frame.values = [] ∧
      frame.get addressIndex = some (.i32 address) ∧
      frame.get endIndex = some (.i32 endOffset) ∧
      cursor.toNat ≤ current.toNat ∧ current.toNat ≤ endOffset.toNat ∧
      state = { initial with mem := zeroTailFill initial.mem address cursor current }
  let measure : Wasm.Store host → Wasm.Locals → Nat :=
    fun _ frame => tailRemaining endOffset frame cursorIndex
  have init : invariant initial locals := by
    refine ⟨cursor, locals_set?_self cursorGet, emptyStack, addressGet, endGet,
      le_rfl, cursorLeEnd, ?_⟩
    simp [zeroTailFill, Mem.fill_zero]
  change Wasm.wp module
    (.loop 0 0 [
      .localGet cursorIndex, .const 7, .and,
      .iff 0 0 [
        .localGet addressIndex, .localGet cursorIndex, .add, .const 0, .store8 0,
        .localGet cursorIndex, .const 1, .add, .localSet cursorIndex, .br 1] []] ::
      zeroTailAligned64Program addressIndex cursorIndex endIndex)
    (zeroTailPost initial locals cursorIndex address cursor endOffset) initial locals env
  apply Wasm.wp_loop_cons invariant measure init
  intro state frame inv
  rcases inv with ⟨current, cursorSet, frameStack, frameAddress, frameEnd,
    initialLeCurrent, currentLeEnd, stateEq⟩
  have currentGet : frame.get cursorIndex = some (.i32 current) :=
    locals_get_after_set?_self cursorSet
  have frameWithSameStack : { frame with values := frame.values } = frame := by
    rfl
  have maskNat : (current &&& (7 : UInt32)).toNat = current.toNat % 8 :=
    zeroTailLowBitsNat current
  have maskComm : (7 : UInt32) &&& current = current &&& (7 : UInt32) :=
    UInt32.and_comm _ _
  by_cases maskZero : current &&& (7 : UInt32) = 0
  · have currentAligned : current.toNat % 8 = 0 :=
      (zeroTailLowBitsEqZero current).mp maskZero
    have memoryBoundState :
        address.toNat + endOffset.toNat ≤ state.mem.pages * wasmPageBytes := by
      rw [stateEq]
      simp only [zeroTailFill_pages]
      exact memoryBound
    have alignedWP := wp_zeroTailAligned64Body
      (module := module) (env := env) (initial := state) (locals := frame)
      frameAddress currentGet frameEnd indicesDistinct frameStack currentLeEnd
      currentAligned endAligned addressNoWrap memoryBoundState
    have postImp : ∀ result,
        zeroTailPost state frame cursorIndex address current endOffset result →
          zeroTailPost initial locals cursorIndex address cursor endOffset result := by
      intro result resultPost
      exact zeroTailPost_extend cursorSet stateEq initialLeCurrent currentLeEnd resultPost
    have restWP : Wasm.wp module
        (zeroTailAligned64Program addressIndex cursorIndex endIndex)
        (zeroTailPost initial locals cursorIndex address cursor endOffset) state frame env :=
      Wasm.wp.conseq postImp alignedWP
    simp only [Wasm.wp_localGet_cons, currentGet, Wasm.wp_const_cons, Wasm.wp_and_cons,
      maskComm]
    apply Wasm.wp_iff_cons (c := current &&& (7 : UInt32)) (vs := frame.values)
      (hStack := by simp [frameStack])
    simp [maskZero, Wasm.wp_nil]
    simpa [frameWithSameStack] using restWP
  · have maskNonzero : current &&& (7 : UInt32) ≠ 0 := maskZero
    have currentModNe : current.toNat % 8 ≠ 0 := by
      intro modZero
      exact maskNonzero ((zeroTailLowBitsEqZero current).mpr modZero)
    have currentNeEnd : current.toNat ≠ endOffset.toNat := by
      intro currentEqEnd
      apply currentModNe
      rw [currentEqEnd, endAligned]
    have currentLt : current.toNat < endOffset.toNat := by omega
    have currentLtU : current < endOffset := UInt32.lt_iff_toNat_lt.mpr currentLt
    have cursorPlusOneLeEnd : current.toNat + 1 ≤ endOffset.toNat := by omega
    have nextCursor : (current + 1).toNat = current.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt cursorPlusOneLeEnd endOffset.toNat_lt)
    have addressPlusCursorNoWrap : address.toNat + current.toNat < UInt32.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left currentLt address.toNat) addressNoWrap
    have storeAddressNat : (current + address).toNat = current.toNat + address.toNat := by
      rw [UInt32.toNat_add]
      exact Nat.mod_eq_of_lt (by simpa [Nat.add_comm] using addressPlusCursorNoWrap)
    have storeBound : (current + address).toNat + 1 ≤ state.mem.pages * wasmPageBytes := by
      rw [storeAddressNat, stateEq]
      simp only [zeroTailFill_pages]
      calc
        current.toNat + address.toNat + 1 = address.toNat + (current.toNat + 1) := by omega
        _ ≤ address.toNat + endOffset.toNat := Nat.add_le_add_left cursorPlusOneLeEnd _
        _ ≤ initial.mem.pages * wasmPageBytes := memoryBound
    have storeFits : (current + address).toNat + 1 ≤ state.mem.pages * 65536 := by
      simpa [wasmPageBytes] using storeBound
    have storeInBounds : ¬((current + address).toNat + 1 > state.mem.pages * 65536) :=
      Nat.not_lt_of_ge storeFits
    have stepMemory : state.mem.write8 (current + address) 0 =
        zeroTailFill initial.mem address cursor (current + 1) := by
      have storeStart : current.toNat + address.toNat =
          address.toNat + cursor.toNat + (current.toNat - cursor.toNat) := by omega
      calc
        state.mem.write8 (current + address) 0 =
            (zeroTailFill initial.mem address cursor current).write8 (current + address) 0 := by
              rw [stateEq]
        _ = (initial.mem.fill (address.toNat + cursor.toNat)
              (current.toNat - cursor.toNat) 0).fill
                (address.toNat + cursor.toNat + (current.toNat - cursor.toNat)) 1 0 := by
              simp only [zeroTailFill]
              rw [write8_zero_as_fill, storeAddressNat, storeStart]
        _ = initial.mem.fill (address.toNat + cursor.toNat)
              ((current.toNat - cursor.toNat) + 1) 0 :=
                fill_zero_extend _ _ _ _
        _ = zeroTailFill initial.mem address cursor (current + 1) := by
              simp only [zeroTailFill]
              rw [nextCursor]
              congr 1; omega
    obtain ⟨nextFrame, nextSetFrame⟩ :=
      locals_set?_valid (old := .i32 current) (new := .i32 (current + 1)) currentGet
    have nextSet : locals.set? cursorIndex (.i32 (current + 1)) = some nextFrame := by
      have replace := locals_set?_replace locals cursorIndex
        (.i32 current) (.i32 (current + 1))
      rw [cursorSet] at replace
      exact replace.symm.trans nextSetFrame
    have nextGet : nextFrame.get cursorIndex = some (.i32 (current + 1)) :=
      locals_get_after_set?_self nextSetFrame
    have nextAddress : nextFrame.get addressIndex = some (.i32 address) :=
      calc
        nextFrame.get addressIndex = locals.get addressIndex :=
          locals_get_after_set?_other nextSet indicesDistinct.1.symm
        _ = some (.i32 address) := addressGet
    have nextEnd : nextFrame.get endIndex = some (.i32 endOffset) :=
      calc
        nextFrame.get endIndex = locals.get endIndex :=
          locals_get_after_set?_other nextSet indicesDistinct.2.2
        _ = some (.i32 endOffset) := endGet
    have nextStack : nextFrame.values = [] := by
      rw [locals_values_after_set? nextSetFrame, frameStack]
    have nextAdd : (1 : UInt32) + current = current + 1 := UInt32.add_comm _ _
    have zeroNat : (0 : UInt32).toNat = 0 := rfl
    have setWithStack :
        ({ frame with values := .i32 (current + 1) :: frame.values }).set?
          cursorIndex (.i32 (current + 1)) =
          some { nextFrame with values := .i32 (current + 1) :: frame.values } := by
      rw [locals_set?_values, nextSetFrame]
      rfl
    have nextFrameTrim : { nextFrame with values := frame.values } = nextFrame := by
      cases nextFrame; simp_all
    have nextFrameWithoutStack :
        ({ params := nextFrame.params, locals := nextFrame.locals } : Wasm.Locals) = nextFrame := by
      cases nextFrame; simp_all
    have stateAfter : { state with mem := state.mem.write8 (current + address) 0 } =
        { initial with mem := zeroTailFill initial.mem address cursor (current + 1) } := by
      cases stateEq
      simpa using stepMemory
    have stepInvariant : invariant
        { state with mem := state.mem.write8 (current + address) 0 } nextFrame := by
      refine ⟨current + 1, nextSet, nextStack, nextAddress, nextEnd, ?_, ?_, stateAfter⟩
      · omega
      · rw [nextCursor]
        omega
    have measureBefore : measure state frame = endOffset.toNat - current.toNat := by
      unfold measure tailRemaining
      rw [currentGet]
    have measureAfter :
        measure { state with mem := state.mem.write8 (current + address) 0 } nextFrame =
          endOffset.toNat - (current + 1).toNat := by
      unfold measure tailRemaining
      rw [nextGet]
    simp only [Wasm.wp_localGet_cons, currentGet, Wasm.wp_const_cons, Wasm.wp_and_cons,
      maskComm]
    apply Wasm.wp_iff_cons (c := current &&& (7 : UInt32)) (vs := frame.values)
      (hStack := by simp [frameStack])
    simp only [ite_eq_left maskNonzero]
    simp only [locals_get_values,
      Wasm.wp_localGet_cons, frameAddress,
      Wasm.wp_add_cons, Wasm.wp_const_cons, Wasm.wp_store8_cons,
      UInt32.add_zero, Nat.add_zero, zeroNat, storeInBounds, ↓reduceIte,
      Wasm.wp_localGet_cons, currentGet, Wasm.wp_const_cons, Wasm.wp_add_cons,
      nextAdd, Wasm.wp_localSet_cons, setWithStack, nextFrameTrim, Wasm.wp_br_cons]
    constructor
    · simpa [nextFrameWithoutStack, frameStack] using stepInvariant
    · have hMeasure :
          measure { state with mem := state.mem.write8 (current + address) 0 } nextFrame <
            measure state frame := by
        rw [measureAfter, measureBefore, nextCursor]
        omega
      simpa [nextFrameWithoutStack, frameStack, measureBefore] using hMeasure

/-- The optional i32 prefix store followed by the shared aligned i64 loop
clears any suffix whose starting cursor is word-aligned. -/
theorem wp_zeroTailWords32Body {host : Type} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {initial : Wasm.Store host} {locals : Wasm.Locals}
    {addressIndex cursorIndex endIndex : Nat} {address cursor endOffset : UInt32}
    (addressGet : locals.get addressIndex = some (.i32 address))
    (cursorGet : locals.get cursorIndex = some (.i32 cursor))
    (endGet : locals.get endIndex = some (.i32 endOffset))
    (indicesDistinct : addressIndex ≠ cursorIndex ∧ addressIndex ≠ endIndex ∧ cursorIndex ≠ endIndex)
    (emptyStack : locals.values = [])
    (cursorLeEnd : cursor.toNat ≤ endOffset.toNat)
    (cursorAligned4 : cursor.toNat % 4 = 0)
    (endAligned : endOffset.toNat % 8 = 0)
    (addressNoWrap : address.toNat + endOffset.toNat ≤ UInt32.size)
    (memoryBound : address.toNat + endOffset.toNat ≤ initial.mem.pages * wasmPageBytes) :
    Wasm.wp module (zeroTailWords32Program addressIndex cursorIndex endIndex)
      (zeroTailPost initial locals cursorIndex address cursor endOffset) initial locals env := by
  change Wasm.wp module
    ([.localGet cursorIndex, .const 4, .and,
      .iff 0 0 [
        .localGet addressIndex, .localGet cursorIndex, .add, .const 0, .store32 0,
        .localGet cursorIndex, .const 4, .add, .localSet cursorIndex] []] ++
      zeroTailAligned64Program addressIndex cursorIndex endIndex)
    (zeroTailPost initial locals cursorIndex address cursor endOffset) initial locals env
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, cursorGet,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons (c := (4 : UInt32) &&& cursor) (vs := [])
    (hStack := by simp [emptyStack])
  have maskComm : (4 : UInt32) &&& cursor = cursor &&& (4 : UInt32) := UInt32.and_comm _ _
  by_cases maskZero : cursor &&& (4 : UInt32) = 0
  · have maskZeroNat : (cursor &&& (4 : UInt32)).toNat = 0 := by
      rw [maskZero]
      rfl
    have cursorAligned8 : cursor.toNat % 8 = 0 :=
      (zeroTailBit4EqZero cursor cursorAligned4).mp maskZeroNat
    have alignedWP := wp_zeroTailAligned64Body
      (module := module) (env := env) (initial := initial) (locals := locals)
      addressGet cursorGet endGet indicesDistinct emptyStack cursorLeEnd
      cursorAligned8 endAligned addressNoWrap memoryBound
    have localsWithoutStack :
        ({ params := locals.params, locals := locals.locals } : Wasm.Locals) = locals := by
      cases locals; simp_all
    simpa [maskComm, maskZero, Wasm.wp_nil, localsWithoutStack] using alignedWP
  · have maskNonzero : cursor &&& (4 : UInt32) ≠ 0 := maskZero
    have cursorResidue : cursor.toNat % 8 = 4 :=
      zeroTailBit4Nonzero cursorAligned4 maskNonzero
    have cursorLt : cursor.toNat < endOffset.toNat := by
      by_contra notLt
      have equal : cursor.toNat = endOffset.toNat := by omega
      rw [equal, endAligned] at cursorResidue
      omega
    have cursorLtU : cursor < endOffset := UInt32.lt_iff_toNat_lt.mpr cursorLt
    have cursorPlusFourLeEnd : cursor.toNat + 4 ≤ endOffset.toNat := by
      have cursorEq : cursor.toNat = 8 * (cursor.toNat / 8) + 4 := by
        have h := Nat.mod_add_div cursor.toNat 8
        rw [cursorResidue] at h
        omega
      have endEq : endOffset.toNat = 8 * (endOffset.toNat / 8) := by
        have h := Nat.mod_add_div endOffset.toNat 8
        rw [endAligned] at h
        omega
      rw [cursorEq, endEq]
      omega
    have nextCursor : (cursor + 4).toNat = cursor.toNat + 4 := by
      rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl]
      exact Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt cursorPlusFourLeEnd endOffset.toNat_lt)
    have nextAligned : (cursor + 4).toNat % 8 = 0 := by
      rw [nextCursor, Nat.add_mod, cursorResidue]
    have addressPlusCursorNoWrap : address.toNat + cursor.toNat < UInt32.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left cursorLt address.toNat) addressNoWrap
    have storeAddressNat : (cursor + address).toNat = cursor.toNat + address.toNat := by
      rw [UInt32.toNat_add]
      exact Nat.mod_eq_of_lt (by simpa [Nat.add_comm] using addressPlusCursorNoWrap)
    have storeBound : (cursor + address).toNat + 4 ≤ initial.mem.pages * wasmPageBytes := by
      rw [storeAddressNat]
      calc
        cursor.toNat + address.toNat + 4 = address.toNat + (cursor.toNat + 4) := by omega
        _ ≤ address.toNat + endOffset.toNat := Nat.add_le_add_left cursorPlusFourLeEnd _
        _ ≤ initial.mem.pages * wasmPageBytes := memoryBound
    have storeFits : (cursor + address).toNat + 4 ≤ initial.mem.pages * 65536 := by
      simpa [wasmPageBytes] using storeBound
    have storeInBounds : ¬((cursor + address).toNat + 4 > initial.mem.pages * 65536) :=
      Nat.not_lt_of_ge storeFits
    have storeStart : cursor.toNat + address.toNat =
        address.toNat + cursor.toNat + (cursor.toNat - cursor.toNat) := by omega
    have stepMemory : initial.mem.write32 (cursor + address) 0 =
        zeroTailFill initial.mem address cursor (cursor + 4) := by
      calc
        initial.mem.write32 (cursor + address) 0 =
            (initial.mem.fill (address.toNat + cursor.toNat)
              (cursor.toNat - cursor.toNat) 0).fill
                (address.toNat + cursor.toNat + (cursor.toNat - cursor.toNat)) 4 0 := by
              rw [write32_zero_as_fill, storeAddressNat, storeStart]
              simp [Mem.fill_zero]
        _ = initial.mem.fill (address.toNat + cursor.toNat)
              ((cursor.toNat - cursor.toNat) + 4) 0 :=
                fill_zero_extend _ _ _ _
        _ = zeroTailFill initial.mem address cursor (cursor + 4) := by
              simp only [zeroTailFill, nextCursor]
              congr 1; omega
    obtain ⟨nextFrame, nextSetFrame⟩ :=
      locals_set?_valid (old := .i32 cursor) (new := .i32 (cursor + 4)) cursorGet
    have nextSet : locals.set? cursorIndex (.i32 (cursor + 4)) = some nextFrame := by
      have replace := locals_set?_replace locals cursorIndex
        (.i32 cursor) (.i32 (cursor + 4))
      rw [locals_set?_self cursorGet] at replace
      exact replace.symm.trans nextSetFrame
    have nextGet : nextFrame.get cursorIndex = some (.i32 (cursor + 4)) :=
      locals_get_after_set?_self nextSetFrame
    have nextAddress : nextFrame.get addressIndex = some (.i32 address) :=
      calc
        nextFrame.get addressIndex = locals.get addressIndex :=
          locals_get_after_set?_other nextSet indicesDistinct.1.symm
        _ = some (.i32 address) := addressGet
    have nextEnd : nextFrame.get endIndex = some (.i32 endOffset) :=
      calc
        nextFrame.get endIndex = locals.get endIndex :=
          locals_get_after_set?_other nextSet indicesDistinct.2.2
        _ = some (.i32 endOffset) := endGet
    have nextStack : nextFrame.values = [] := by
      rw [locals_values_after_set? nextSetFrame, emptyStack]
    have nextAdd : (4 : UInt32) + cursor = cursor + 4 := UInt32.add_comm _ _
    have zeroNat : (0 : UInt32).toNat = 0 := rfl
    have setWithStack :
        ({ locals with values := .i32 (cursor + 4) :: [] }).set?
          cursorIndex (.i32 (cursor + 4)) =
          some { nextFrame with values := .i32 (cursor + 4) :: [] } := by
      rw [locals_set?_values, nextSetFrame]
      rfl
    have nextFrameTrim : { nextFrame with values := [] } = nextFrame := by
      cases nextFrame; simp_all
    have nextFrameWithoutStack :
        ({ params := nextFrame.params, locals := nextFrame.locals } : Wasm.Locals) = nextFrame := by
      cases nextFrame; simp_all
    let storeState : Wasm.Store host :=
      { initial with mem := initial.mem.write32 (cursor + address) 0 }
    have storeStateEq :
        storeState = { initial with mem := zeroTailFill initial.mem address cursor (cursor + 4) } := by
      simp [storeState, stepMemory]
    have alignedWP := wp_zeroTailAligned64Body
      (module := module) (env := env) (initial := storeState) (locals := nextFrame)
      nextAddress nextGet nextEnd indicesDistinct nextStack
      (by rw [nextCursor]; exact cursorPlusFourLeEnd)
      nextAligned endAligned addressNoWrap
      (by rw [storeStateEq]; simp only [zeroTailFill_pages]; exact memoryBound)
    have postImp : ∀ result,
        zeroTailPost storeState nextFrame cursorIndex address (cursor + 4) endOffset result →
          zeroTailPost initial locals cursorIndex address cursor endOffset result := by
      intro result resultPost
      exact zeroTailPost_extend nextSet storeStateEq (by omega)
        (by rw [nextCursor]; exact cursorPlusFourLeEnd) resultPost
    have restWP : Wasm.wp module
        (zeroTailAligned64Program addressIndex cursorIndex endIndex)
        (zeroTailPost initial locals cursorIndex address cursor endOffset)
        storeState nextFrame env :=
      Wasm.wp.conseq postImp alignedWP
    have conditionNonzero : (4 : UInt32) &&& cursor ≠ 0 := by
      rw [maskComm]
      exact maskNonzero
    simp only [ite_eq_left conditionNonzero]
    simp only [locals_get_values, Wasm.wp_localGet_cons, addressGet,
      Wasm.wp_add_cons, Wasm.wp_const_cons,
      Wasm.wp_store32_cons, UInt32.add_zero, Nat.add_zero, zeroNat,
      storeInBounds, ↓reduceIte, Wasm.wp_localGet_cons, cursorGet,
      Wasm.wp_const_cons, Wasm.wp_add_cons, nextAdd,
      Wasm.wp_localSet_cons, setWithStack, nextFrameTrim]
    simpa [nextFrameWithoutStack, emptyStack, storeState, stepMemory] using restWP

end FirTalos.Binary.ContainerTail

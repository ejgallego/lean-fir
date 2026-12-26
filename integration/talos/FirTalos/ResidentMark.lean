import FirTalos.ResidentIncrement
import FirTalos.ConcreteResidentRelease
import Fir.Wasm.Concrete.SpecHeapMarks
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

/-!
# The emitted `fir_mark_persistent`

The emitted function follows the steps that `Marks` records. It has no fuel:
the record is finite.
-/

namespace FirTalos.ResidentMark

open Lean (FVarId Name)
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ResidentArrayReads
open Fir.Wasm.Concrete.SpecHeap
open FirTalos.ResidentIncrement (wp_choose SameTail)

open private markPersistentName markPersistentFunction descriptorBody ownedBody liveBody alignedBody
  canonicalFreedBody opaqueBody descriptorOwnedFields markCaptureChild markSlots equalsConst trapWhenTrue requireTrue
  u32 constructorLoop arrayLoop objectParam addressLocal flagsLocal kindLocal countLocal captureCountLocal
  descriptorLocal allocationBytesLocal allocationEndLocal cursorLocal indexLocal from Fir.Wasm.Emit.ResidentCache

variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host} {st : Wasm.Store host}
  {Q : Wasm.Assertion host} {rest : Wasm.Program}

/-! ## The program -/

def slotLoop (self : Nat) : Wasm.Program := [
  .localGet 10, .localGet 4, .ltU,
  .iff 0 0 [
    .localGet 9, .load32 0, .call self,
    .localGet 9, .const (UInt32.ofNat objectSlotBytes), .add, .localSet 9,
    .localGet 10, .const 1, .add, .localSet 10, .br 1] []]

def slotsProgram (self : Nat) : Wasm.Program := [
  .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localSet 9, .const 0, .localSet 10,
  .loop 0 0 (slotLoop self), .ret]

def captureProgram (self : Nat) : Nat → List AbiKind → Wasm.Program
  | _, [] => []
  | i, k :: ks => (if k.isObjectField then
      [.localGet 1, .load32 (UInt32.ofNat (headerBytes + captureSlotBytes * i)), .call self] else []) ++
      captureProgram self (i + 1) ks

/-- One test for each closure shape of the module. -/
def shapeProgram (self : Nat) : Nat → List (Array AbiKind) → Wasm.Program
  | _, [] => [.unreachable]
  | i, d :: ds => [.localGet 6, .const (UInt32.ofNat i), .eq,
      .iff 0 0 [.localGet 5, .const (UInt32.ofNat d.size), .eq,
        .iff 0 0 (captureProgram self 0 d.toList ++ [.ret]) [.unreachable]] (shapeProgram self (i + 1) ds)]

def childrenProgram (self : Nat) (shapes : List (Array AbiKind)) : Wasm.Program := [
  .localGet 3, .const Fir.Wasm.Concrete.ObjectKind.constructor.code, .eq, .iff 0 0 (slotsProgram self) [
    .localGet 3, .const Fir.Wasm.Concrete.ObjectKind.closure.code, .eq, .iff 0 0 (shapeProgram self 0 shapes) [
      .localGet 3, .const Fir.Wasm.Concrete.ObjectKind.opaque.code, .eq, .iff 0 0 [
        .localGet 1, .load32 (UInt32.ofNat (4 * 4)), .const residentArrayMarker, .eq,
        .iff 0 0 (slotsProgram self) [.ret]] [.ret]]]]

def updateProgram : Wasm.Program := [
  .localGet 2, .const liveFlag, .eq, .iff 0 0 [] [.unreachable],
  .localGet 1, .load32 (UInt32.ofNat (4 * 0)), .localSet 3,
  .localGet 1, .load32 (UInt32.ofNat (4 * 5)), .localSet 4,
  .localGet 1, .load32 (UInt32.ofNat (4 * 6)), .localSet 5,
  .localGet 1, .load32 (UInt32.ofNat (4 * 7)), .localSet 6,
  .localGet 1, .const (liveFlag + persistentFlag), .store32 (UInt32.ofNat (4 * 1)),
  .localGet 1, .const 0, .store32 (UInt32.ofNat (4 * 2))]

def liveProgram (self : Nat) (shapes : List (Array AbiKind)) : Wasm.Program := [
  .localGet 2, .const persistentFlag, .and, .const persistentFlag, .eq,
  .iff 0 0 [.ret] (updateProgram ++ childrenProgram self shapes)]

def heapProgram (self : Nat) (shapes : List (Array AbiKind)) (dead : Wasm.Program) : Wasm.Program := [
  .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
  .localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
  .localGet 0, .const 0, .add, .localSet 1,
  .localGet 1, .load32 (UInt32.ofNat (4 * 1)), .localSet 2,
  .localGet 2, .const liveFlag, .and, .const liveFlag, .eq,
  .iff 0 0 (liveProgram self shapes) ([.localGet 1, .load32 (UInt32.ofNat (4 * 0)), .localSet 3] ++ dead)]

def markProgram (self : Nat) (shapes : List (Array AbiKind)) (dead : Wasm.Program) : Wasm.Program := [
  .localGet 0, .const 1, .and, .iff 0 0 [.ret] [
    .localGet 0, .const 0, .eq, .iff 0 0 [.ret] (heapProgram self shapes dead)]]

/-! ## The emitter produces it -/

theorem captures_adapted {sm : Fir.Wasm.Module} {f : Function} {self : Nat}
    (address : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal = some 1)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (labels : FirTalos.LabelContext) (ks : List AbiKind) (i : Nat) :
    FirTalos.instructions sm f labels ((ks.zipIdx i).flatMap fun (kind, index) =>
      if kind.isObjectField then markCaptureChild index else []) = .ok (captureProgram self i ks) := by
  induction ks generalizing i with
  | nil => simp [captureProgram, FirTalos.instructions, pure, Except.pure]
  | cons k ks ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, captureProgram]
    refine instructions_append ?_ (ih (i + 1))
    by_cases object : k.isObjectField = true
    · simp [object, markCaptureChild, u32, FirTalos.instructions, FirTalos.instruction, address, call,
        Bind.bind, Except.bind, pure, Except.pure]
    · simp [object, FirTalos.instructions, pure, Except.pure]

theorem shapes_adapted {sm : Fir.Wasm.Module} {f : Function} {self : Nat} {shapes : Array (Array AbiKind)}
    (address : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal = some 1)
    (count : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) captureCountLocal = some 5)
    (shape : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) descriptorLocal = some 6)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (n i : Nat) (left : shapes.size - i = n) {body : List Instruction}
    (emitted : descriptorBody shapes i = .ok body) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels body = .ok (shapeProgram self i (shapes.toList.drop i)) := by
  induction n generalizing i body labels with
  | zero =>
    rw [descriptorBody] at emitted
    split at emitted
    · omega
    · cases emitted
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp [shapeProgram, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  | succ n ih =>
    rw [descriptorBody] at emitted
    split at emitted
    · next lt =>
      simp only [Bind.bind, Except.bind] at emitted
      split at emitted
      · cases emitted
      · cases more : descriptorBody shapes (i + 1) with
        | error e => simp [more] at emitted
        | ok body' =>
          simp only [more, pure, Except.pure, Except.ok.injEq] at emitted
          subst emitted
          have tail := ih (i + 1) (by omega) more
          rw [List.drop_eq_getElem_cons (by simpa using lt), shapeProgram]
          have fields (labels : FirTalos.LabelContext) :
              FirTalos.instructions sm f labels (descriptorOwnedFields shapes[i]) =
                .ok (captureProgram self 0 shapes[i].toList) := captures_adapted address call labels _ 0
          have done (labels : FirTalos.LabelContext) := instructions_append (fields labels)
            (show FirTalos.instructions sm f labels [.ret] = .ok [.ret] by
              simp [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure])
          simp [equalsConst, u32, FirTalos.instructions, FirTalos.instruction, count, shape, tail, done,
            Bind.bind, Except.bind, pure, Except.pure]
    · omega

set_option maxRecDepth 4000 in
theorem slots_adapted {sm : Fir.Wasm.Module} {f : Function} {self : Nat} (loop : FVarId)
    (address : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal = some 1)
    (count : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) countLocal = some 4)
    (cursor : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) cursorLocal = some 9)
    (index : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) indexLocal = some 10)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels (markSlots loop) = .ok (slotsProgram self) := by
  simp [markSlots, slotsProgram, slotLoop, u32, FirTalos.instructions, FirTalos.instruction, FirTalos.findLabel?,
    address, count, cursor, index, call, Bind.bind, Except.bind, pure, Except.pure]

theorem append_inv {sm : Fir.Wasm.Module} {f : Function} {labels : FirTalos.LabelContext}
    {xs ys : List Instruction} {r : Wasm.Program} (ok : FirTalos.instructions sm f labels (xs ++ ys) = .ok r) :
    ∃ a b, FirTalos.instructions sm f labels xs = .ok a ∧ FirTalos.instructions sm f labels ys = .ok b ∧
      r = a ++ b := by
  induction xs generalizing r with
  | nil => exact ⟨[], r, by simp [FirTalos.instructions, pure, Except.pure], ok, rfl⟩
  | cons x xs ih =>
    simp only [FirTalos.instructions, List.cons_append, Bind.bind, Except.bind, pure, Except.pure] at ok ⊢
    cases one : FirTalos.instruction sm f labels x with
    | error e => simp [one] at ok
    | ok i =>
      cases more : FirTalos.instructions sm f labels (xs ++ ys) with
      | error e => simp [one, more] at ok
      | ok is =>
        obtain ⟨a, b, ha, hb, rfl⟩ := ih more
        simp only [one, more, Except.ok.injEq] at ok
        subst ok
        exact ⟨i :: a, b, by simp [ha], hb, rfl⟩

theorem branch_inv {sm : Fir.Wasm.Module} {f : Function} {labels : FirTalos.LabelContext}
    {yes no : List Instruction} {r : Wasm.Program}
    (ok : FirTalos.instructions sm f labels [.ifElse yes no] = .ok r) :
    ∃ a b, FirTalos.instructions sm f (none :: labels) yes = .ok a ∧
      FirTalos.instructions sm f (none :: labels) no = .ok b ∧ r = [.iff 0 0 a b] := by
  simp only [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] at ok
  cases ha : FirTalos.instructions sm f (none :: labels) yes with
  | error e => simp [ha] at ok
  | ok a =>
    cases hb : FirTalos.instructions sm f (none :: labels) no with
    | error e => simp [ha, hb] at ok
    | ok b =>
      simp only [ha, hb, Except.ok.injEq] at ok
      exact ⟨a, b, rfl, rfl, ok.symm⟩

theorem branch_adapted {sm : Fir.Wasm.Module} {f : Function} {labels : FirTalos.LabelContext}
    {yes no : List Instruction} {a b : Wasm.Program}
    (left : FirTalos.instructions sm f (none :: labels) yes = .ok a)
    (right : FirTalos.instructions sm f (none :: labels) no = .ok b) :
    FirTalos.instructions sm f labels [.ifElse yes no] = .ok [.iff 0 0 a b] := by
  simp only [FirTalos.instructions, FirTalos.instruction, left, right, Bind.bind, Except.bind, pure, Except.pure]

/-- The parameters and locals of the emitted function. -/
def names : List (FVarId × AbiKind) := [(objectParam, .tobject), (addressLocal, .uint32), (flagsLocal, .uint32),
  (kindLocal, .uint32), (countLocal, .uint32), (captureCountLocal, .uint32), (descriptorLocal, .uint32),
  (allocationBytesLocal, .uint32), (allocationEndLocal, .uint32), (cursorLocal, .uint32), (indexLocal, .uint32)]

theorem object_at : FirTalos.findFVar? names objectParam = some 0 := by decide
theorem address_at : FirTalos.findFVar? names addressLocal = some 1 := by decide
theorem flags_at : FirTalos.findFVar? names flagsLocal = some 2 := by decide
theorem kind_at : FirTalos.findFVar? names kindLocal = some 3 := by decide
theorem count_at : FirTalos.findFVar? names countLocal = some 4 := by decide
theorem captures_at : FirTalos.findFVar? names captureCountLocal = some 5 := by decide
theorem shape_at : FirTalos.findFVar? names descriptorLocal = some 6 := by decide
theorem cursor_at : FirTalos.findFVar? names cursorLocal = some 9 := by decide
theorem index_at : FirTalos.findFVar? names indexLocal = some 10 := by decide

/-- What the emitter wraps around the aligned body. -/
def outer (aligned : List Instruction) : List Instruction :=
  [.localGet objectParam, .i32Const .uint32 1, .i32And] ++ [.ifElse [.ret]
    ([.localGet objectParam, .i32Const .tobject 0, .i32Eq] ++ [.ifElse [.ret]
      ((trapWhenTrue [.localGet objectParam, .i32Const .uint32 (u32 heapBase), .i32LtU] ++
        trapWhenTrue [.localGet objectParam,
          .i32Const .uint32 (u32 (Fir.Wasm.Concrete.target.heapAlignment - 1)), .i32And]) ++ aligned)])]

theorem emitted_shape {f : Function} {shapes : Array (Array AbiKind)}
    (emitted : markPersistentFunction shapes = .ok f) :
    ∃ aligned, alignedBody shapes = .ok aligned ∧ f.body = outer aligned ∧
      f.params.toList ++ f.locals.toList = names ∧ f.params.size = 1 ∧ f.results.size = 0 ∧
      f.locals.toList.map (·.2) = List.replicate 10 .uint32 := by
  unfold markPersistentFunction at emitted
  simp only [Bind.bind, Except.bind] at emitted
  split at emitted
  · cases emitted
  split at emitted
  · cases emitted
  next aligned ok =>
  cases emitted
  exact ⟨aligned, ok, rfl, rfl, rfl, rfl, rfl⟩

section
variable {sm : Fir.Wasm.Module} {f : Function} {self : Nat} {shapes : Array (Array AbiKind)}

set_option maxRecDepth 4000 in
theorem update_adapted (vars : f.params.toList ++ f.locals.toList = names) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels (requireTrue ([.localGet flagsLocal] ++ equalsConst .uint32 liveFlag) ++
      [.localGet addressLocal, .i32Load .uint32 (u32 headerKindOffset), .localSet kindLocal,
        .localGet addressLocal, .i32Load .uint32 (u32 headerAux1Offset), .localSet countLocal,
        .localGet addressLocal, .i32Load .uint32 (u32 headerAux2Offset), .localSet captureCountLocal,
        .localGet addressLocal, .i32Load .uint32 (u32 headerAux3Offset), .localSet descriptorLocal,
        .localGet addressLocal, .i32Const .uint32 (liveFlag + persistentFlag),
        .i32Store .uint32 (u32 headerFlagsOffset),
        .localGet addressLocal, .i32Const .uint32 0, .i32Store .uint32 (u32 headerRefCountOffset)]) =
      .ok updateProgram := by
  simp only [requireTrue, equalsConst, List.cons_append, List.nil_append, FirTalos.instructions,
    FirTalos.instruction, vars, flags_at, address_at, kind_at, count_at, captures_at, shape_at, Bind.bind,
    Except.bind, pure, Except.pure]
  rfl

theorem marker_eq : Fir.Wasm.Emit.ResidentContainerLayout.arrayMarker = residentArrayMarker :=
  UInt32.toNat_inj.mp (by decide)

theorem owned_adapted (vars : f.params.toList ++ f.locals.toList = names)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self) {body : List Instruction}
    (emitted : ownedBody shapes = .ok body) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels body = .ok (childrenProgram self shapes.toList) := by
  unfold ownedBody at emitted
  cases shaped : descriptorBody shapes 0 with
  | error e => simp [shaped, Bind.bind, Except.bind] at emitted
  | ok cases_ =>
    simp only [shaped, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
    subst emitted
    have slots (loop : FVarId) (labels : FirTalos.LabelContext) :
        FirTalos.instructions sm f labels (markSlots loop) = .ok (slotsProgram self) :=
      slots_adapted loop (vars ▸ address_at) (vars ▸ count_at) (vars ▸ cursor_at) (vars ▸ index_at) call labels
    have closures (labels : FirTalos.LabelContext) :
        FirTalos.instructions sm f labels cases_ = .ok (shapeProgram self 0 shapes.toList) :=
      shapes_adapted (vars ▸ address_at) (vars ▸ captures_at) (vars ▸ shape_at) call shapes.size 0 rfl shaped
        labels
    have test (code : UInt32) (labels : FirTalos.LabelContext) :
        FirTalos.instructions sm f labels ([.localGet kindLocal] ++ equalsConst .uint32 code) =
          .ok [.localGet 3, .const code, .eq] := by
      simp only [equalsConst, List.cons_append, List.nil_append, FirTalos.instructions, FirTalos.instruction, vars,
        kind_at, Bind.bind, Except.bind, pure, Except.pure]
    have done (labels : FirTalos.LabelContext) : FirTalos.instructions sm f labels [.ret] = .ok [.ret] := by
      simp only [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
    have marker (labels : FirTalos.LabelContext) :
        FirTalos.instructions sm f labels ([.localGet addressLocal, .i32Load .uint32 (u32 headerAux0Offset)] ++
          equalsConst .uint32 Fir.Wasm.Emit.ResidentContainerLayout.arrayMarker) =
          .ok [.localGet 1, .load32 (UInt32.ofNat (4 * 4)), .const residentArrayMarker, .eq] := by
      rw [marker_eq]
      simp only [equalsConst, u32, headerAux0Offset, List.cons_append, List.nil_append, FirTalos.instructions,
        FirTalos.instruction, vars, address_at, Bind.bind, Except.bind, pure, Except.pure]
    exact instructions_append (test _ _) (branch_adapted (slots _ _)
      (instructions_append (test _ _) (branch_adapted (closures _)
        (instructions_append (test _ _) (branch_adapted
          (instructions_append (marker _) (branch_adapted (slots _ _) (done _))) (done _))))))

theorem live_adapted (vars : f.params.toList ++ f.locals.toList = names)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self) {body : List Instruction}
    (emitted : liveBody shapes = .ok body) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels body = .ok (liveProgram self shapes.toList) := by
  unfold liveBody at emitted
  cases owned : ownedBody shapes with
  | error e => simp [owned, Bind.bind, Except.bind] at emitted
  | ok own =>
    simp only [owned, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
    subst emitted
    have both (labels : FirTalos.LabelContext) :=
      instructions_append (update_adapted vars labels) (owned_adapted (sm := sm) vars call owned labels)
    refine instructions_append (a := [.localGet 2, .const persistentFlag, .and, .const persistentFlag, .eq]) ?_ ?_
    · simp only [equalsConst, List.cons_append, List.nil_append, FirTalos.instructions, FirTalos.instruction, vars,
        flags_at, Bind.bind, Except.bind, pure, Except.pure]
    · simp only [FirTalos.instructions, FirTalos.instruction, both, Bind.bind, Except.bind, pure, Except.pure]

/-- The emitted function, up to the code for a dead object, which marking a
related value never reaches. -/
theorem mark_adapted {tf : Wasm.Function} (emitted : markPersistentFunction shapes = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self) :
    ∃ dead, tf.body = markProgram self shapes.toList dead ++ FirTalos.functionTerminal sm f := by
  obtain ⟨aligned, alignedOk, source, vars, _⟩ := emitted_shape emitted
  obtain ⟨body, bodyOk, whole⟩ := FirTalos.Correctness.function_preserves_body adapted
  unfold alignedBody at alignedOk
  cases lived : liveBody shapes with
  | error e => simp [lived, Bind.bind, Except.bind] at alignedOk
  | ok live =>
    simp only [lived, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at alignedOk
    subst alignedOk
    rw [source] at bodyOk
    obtain ⟨p1, _, e1, b1, rfl⟩ := append_inv bodyOk
    obtain ⟨p2, _, e2, b2, rfl⟩ := branch_inv b1
    obtain ⟨p3, _, e3, b3, rfl⟩ := append_inv b2
    obtain ⟨p4, _, e4, b4, rfl⟩ := branch_inv b3
    obtain ⟨p5, _, e5, b5, rfl⟩ := append_inv b4
    obtain ⟨p6, _, e6, b6, rfl⟩ := append_inv b5
    obtain ⟨p7, _, e7, b7, rfl⟩ := branch_inv b6
    obtain ⟨p8, dead, e8, _, rfl⟩ := append_inv b7
    refine ⟨dead, ?_⟩
    cases e7.symm.trans (live_adapted vars call lived _)
    simp only [trapWhenTrue, equalsConst, List.cons_append, List.nil_append, FirTalos.instructions,
      FirTalos.instruction, vars, object_at, address_at, flags_at, kind_at, Bind.bind, Except.bind, pure,
      Except.pure, Except.ok.injEq] at e1 e2 e3 e4 e5 e6 e8
    subst e1 e2 e3 e4 e5 e6 e8
    rw [whole]
    rfl

end

/-! ## The header -/

/-- The two stores do what the model's header update does. -/
theorem writeMarked {s : MemoryState} {mem : Wasm.Mem} {a : Word32} {hdr : Header} {t : MemoryState}
    (related : ResidentMemoryRel s mem) (exact_ : hdr.ExactWords s.memory a) (live : hdr.live = true)
    (bound : a.value + headerBytes ≤ s.memory.size)
    (written : writeLiveHeader s a { hdr with persistent := true, refCount := 0 } = .ok t) :
    ResidentMemoryRel t ((mem.write32 (UInt32.ofNat a.value + UInt32.ofNat (4 * 1)) (liveFlag + persistentFlag)).write32
      (UInt32.ofNat a.value + UInt32.ofNat (4 * 2)) 0) := by
  unfold writeLiveHeader at written
  cases w : ({ hdr with persistent := true, refCount := 0 } : Header).write s.memory a with
  | error e => simp [w, liftMemory, Bind.bind, Except.bind] at written
  | ok result =>
    simp only [w, liftMemory, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at written
    subst written
    have full := ResidentRelease.writeUInt32sMemoryRel related
      (values := ({ hdr with persistent := true, refCount := 0 } : Header).words)
      (by simpa [Header.words, headerBytes] using bound) w
    have at_ := headerAt related exact_ bound
    have flags : ({ hdr with persistent := true, refCount := 0 } : Header).flags = liveFlag + persistentFlag := by
      simp only [Header.flags, live]; decide
    have headerFits : a.value + headerBytes ≤ UInt32.size := Nat.le_trans bound related.size_le
    have place (k : Nat) (small : k < 8) :
        (UInt32.ofNat a.value + UInt32.ofNat (4 * k)).toNat = a.value + 4 * k := by
      rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' (by unfold headerBytes at headerFits; omega)]
    generalize mem2 : (mem.write32 (UInt32.ofNat a.value + UInt32.ofNat (4 * 1)) (liveFlag + persistentFlag)).write32
      (UInt32.ofNat a.value + UInt32.ofNat (4 * 2)) 0 = after
    have keep (k : Nat) (word : UInt32) (large : 3 ≤ k) (small : k < 8) (is : hdr.words[k]? = some word) :
        after.write32 (UInt32.ofNat a.value + UInt32.ofNat (4 * k)) word = after := by
      have read : after.read32 (UInt32.ofNat a.value + UInt32.ofNat (4 * k)) = word := by
        rw [← mem2, ResidentMemoryRel.read32_write32_disjoint _ _ _ _
            (.inl (by rw [place 2 (by omega), place k small]; omega)),
          ResidentMemoryRel.read32_write32_disjoint _ _ _ _ (.inl (by rw [place 1 (by omega), place k small]; omega))]
        exact at_.word k word is
      rw [← read, ResidentMemoryRel.write32_read32_self]
    have first : mem.write32 (UInt32.ofNat a.value) hdr.kind.code = mem := by
      have read := at_.word 0 hdr.kind.code rfl
      rw [show UInt32.ofNat a.value + UInt32.ofNat (4 * 0) = UInt32.ofNat a.value by simp] at read
      rw [← read, ResidentMemoryRel.write32_read32_self]
    have next (k : Nat) : UInt32.ofNat a.value + UInt32.ofNat (4 * k) + 4 =
        UInt32.ofNat a.value + UInt32.ofNat (4 * (k + 1)) := by
      rw [UInt32.add_assoc, show (4 : UInt32) = UInt32.ofNat 4 from rfl, ← UInt32.ofNat_add]; rfl
    have same : ResidentMemoryRel.writeUInt32sMemory mem (UInt32.ofNat a.value)
        ({ hdr with persistent := true, refCount := 0 } : Header).words = after := by
      simp only [Header.words, ResidentMemoryRel.writeUInt32sMemory, flags]
      rw [first, show UInt32.ofNat a.value + 4 = UInt32.ofNat a.value + UInt32.ofNat (4 * 1) from rfl,
        next 1, mem2, next 2, keep 3 _ (by decide) (by decide) rfl, next 3, keep 4 _ (by decide) (by decide) rfl,
        next 4, keep 5 _ (by decide) (by decide) rfl, next 5, keep 6 _ (by decide) (by decide) rfl, next 6,
        keep 7 _ (by decide) (by decide) rfl]
    rwa [same] at full

/-- The two stores leave the later header words alone. -/
theorem kept {mem : Wasm.Mem} {a x y : UInt32} {hdr : Header} (at_ : HeaderAt mem a hdr)
    (fits : a.toNat + headerBytes ≤ UInt32.size) {k : Nat} {word : UInt32} (large : 3 ≤ k)
    (is : hdr.words[k]? = some word) :
    ((mem.write32 (a + UInt32.ofNat (4 * 1)) x).write32 (a + UInt32.ofNat (4 * 2)) y).read32
      (a + UInt32.ofNat (4 * k)) = word := by
  have small : k < 8 := by simpa [Header.words] using (List.getElem?_eq_some_iff.mp is).1
  have place (k : Nat) (small : k < 8) : (a + UInt32.ofNat (4 * k)).toNat = a.toNat + 4 * k := by
    unfold headerBytes at fits
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega),
      Nat.mod_eq_of_lt (by unfold UInt32.size at fits; omega)]
  rw [ResidentMemoryRel.read32_write32_disjoint _ _ _ _ (.inl (by rw [place 2 (by omega), place k small]; omega)),
    ResidentMemoryRel.read32_write32_disjoint _ _ _ _ (.inl (by rw [place 1 (by omega), place k small]; omega))]
  exact at_.word k word is

/-! ## Running it -/

/-- A memory that represents `t`. Behind its pages it is that of `st`. -/
structure Held (st : Wasm.Store host) (t : MemoryState) (mem : Wasm.Mem) : Prop extends ResidentMemoryRel t mem where
  tail : SameTail st.mem mem

/-- Every memory related to `t` is an acceptable result. -/
def Done (Q : Wasm.Assertion host) (st : Wasm.Store host) (t : MemoryState) : Prop :=
  ∀ mem, Held st t mem → Q (.Return { st with mem := mem } [])

/-- A branch whose paths all return. -/
theorem wp_into {c : UInt32} {vs : List Wasm.Value} {locals : Wasm.Locals} {yes no : Wasm.Program}
    {now : Wasm.Store host} {t : MemoryState} (done : Done Q st t)
    (body : ∀ R : Wasm.Assertion host, Done R st t →
      Wasm.wp module (if c ≠ 0 then yes else no) R now { locals with values := vs } env) :
    Wasm.wp module (.iff 0 0 yes no :: rest) Q now { locals with values := .i32 c :: vs } env := by
  apply Wasm.wp_iff_cons rfl
  exact body _ done

/-- What a call of the function on `w` does. -/
def Visits (module : Wasm.Module) (env : Wasm.HostEnv host) (self : Nat) (st : Wasm.Store host)
    (s : MemoryState) (w : Word32) (t : MemoryState) : Prop :=
  ∀ mem tail, Held st s mem →
    Wasm.TerminatesWith env module self { st with mem := mem } (.i32 (UInt32.ofNat w.value) :: tail)
      (fun final values => values = tail ∧ ∃ mem', final = { st with mem := mem' } ∧ Held st t mem')

/-- Load a child and mark it. -/
theorem wp_visit {s t : MemoryState} {mem : Wasm.Mem} {w : Word32} {at_ : Nat} {x off : UInt32} {self : Nat}
    {locals : Wasm.Locals} {vs : List Wasm.Value} (rel : Held st s mem)
    (read : s.memory.readWord32 at_ = .ok w) (place : x.toNat + off.toNat = at_)
    (visit : Visits module env self st s w t)
    (next : ∀ mem', Held st t mem' →
      Wasm.wp module rest Q { st with mem := mem' } { locals with values := vs } env) :
    Wasm.wp module (.load32 off :: .call self :: rest) Q { st with mem := mem }
      { locals with values := .i32 x :: vs } env := by
  have inside := read_inside read
  have size := rel.size_eq
  have most := rel.size_le
  have sum : x + off = UInt32.ofNat at_ := by
    rw [← place, UInt32.ofNat_add, UInt32.ofNat_toNat, UInt32.ofNat_toNat]
  simp only [Wasm.wp_load32_cons]
  rw [ite_eq_right (by unfold wasmPageBytes at size; omega), sum, rel.readWord32_eq_read32 (by omega) read]
  refine Wasm.wp_call_tw (visit mem vs rel) ?_
  rintro _ _ ⟨rfl, mem', rfl, rel'⟩
  exact next mem' rel'

/-- The locals once the header has been read. -/
def frame (a flags kind count captures shape cursor index : UInt32) : Wasm.Locals :=
  ⟨[.i32 a], [.i32 a, .i32 flags, .i32 kind, .i32 count, .i32 captures, .i32 shape, .i32 0, .i32 0,
    .i32 cursor, .i32 index], []⟩

section
variable {a : Word32} {flags kind count captures shape cursor index : UInt32} {u : Nat → MemoryState}
  {w : Nat → Word32} {self : Nat} {mem : Wasm.Mem}

/-- The loop over the slots of a constructor or an array. -/
theorem wp_slots
    (reads : ∀ i, i < count.toNat → (u i).memory.readWord32
      (a.value + (headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i)) = .ok (w i))
    (visits : ∀ i, i < count.toNat → Visits module env self st (u i) (w i) (u (i + 1)))
    (rel : Held st (u 0) mem) (done : Done Q st (u count.toNat)) :
    Wasm.wp module (slotsProgram self) Q { st with mem := mem }
      (frame (UInt32.ofNat a.value) flags kind count captures shape cursor index) env := by
  have four : Fir.Wasm.Concrete.target.semanticSlotBytes = 4 := rfl
  have slot : objectSlotBytes = 4 := rfl
  have head : headerBytes = 32 := rfl
  have countLt := count.toNat_lt
  simp only [slotsProgram, frame, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ite_true, ite_false]
  refine Wasm.wp_loop_cons
    (fun st' L => ∃ i mem, i ≤ count.toNat ∧ st' = { st with mem := mem } ∧ Held st (u i) mem ∧
      L = frame (UInt32.ofNat a.value) flags kind count captures shape (UInt32.ofNat (a.value + (32 + 4 * i)))
        (UInt32.ofNat i))
    (fun _ (L : Wasm.Locals) =>
      match L.locals[9]? with | some (Wasm.Value.i32 x) => count.toNat - x.toNat | _ => 0) ?_ ?_
  · refine ⟨0, mem, Nat.zero_le _, rfl, rel, ?_⟩
    simp only [frame, head, Nat.mul_zero, Nat.add_zero, UInt32.ofNat_add]
    simp [UInt32.add_comm]
  · rintro _ _ ⟨i, mem, le, rfl, rel, rfl⟩
    have small : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
    simp only [slotLoop, frame, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_true,
      ite_false, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases more : i < count.toNat
    · rw [ite_eq_left (c := UInt32.ofNat i < count) (by rw [UInt32.lt_iff_toNat_lt, small]; exact more),
        ite_eq_left (by decide)]
      have read := reads i more
      rw [head, four] at read
      have inside := read_inside read
      have most := rel.size_le
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_true,
        ite_false]
      refine wp_visit (locals := frame (UInt32.ofNat a.value) flags kind count captures shape
          (UInt32.ofNat (a.value + (32 + 4 * i))) (UInt32.ofNat i)) (vs := []) rel read ?_ (visits i more)
        fun mem' rel' => ?_
      · rw [UInt32.toNat_ofNat_of_lt' (by omega)]; rfl
      · simp only [frame, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd, Nat.reduceSub,
          Nat.reduceLT, ite_true, ite_false, Wasm.wp_br_cons, List.take_zero, List.drop_zero, List.nil_append]
        have next : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
          rw [UInt32.ofNat_add, UInt32.add_comm]; rfl
        have advance : UInt32.ofNat objectSlotBytes + UInt32.ofNat (a.value + (32 + 4 * i)) =
            UInt32.ofNat (a.value + (32 + 4 * (i + 1))) := by
          rw [← UInt32.ofNat_add, slot]; congr 1; omega
        have small' : (UInt32.ofNat (i + 1)).toNat = i + 1 :=
          UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
        rw [next, advance, small', small]
        exact ⟨⟨i + 1, mem', more, rfl, rel', rfl⟩, by omega⟩
    · have last : i = count.toNat := by omega
      rw [ite_eq_right (c := UInt32.ofNat i < count) (by rw [UInt32.lt_iff_toNat_lt, small]; exact more),
        ite_eq_right (by decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
      exact done mem (last ▸ rel)

/-- The captures of a closure, one after the other. -/
theorem wp_captures (ks : List AbiKind) {locals : Wasm.Locals} (i n : Nat) (all : i + ks.length = n)
    (object : ∀ k ∈ ks, k.isObjectField = true) (values : locals.values = [])
    (address : locals.get 1 = some (.i32 (UInt32.ofNat a.value)))
    (reads : ∀ i, i < n → (u i).memory.readWord32 (a.value + (headerBytes + captureSlotBytes * i)) = .ok (w i))
    (visits : ∀ i, i < n → Visits module env self st (u i) (w i) (u (i + 1)))
    (rel : Held st (u i) mem) (done : Done Q st (u n)) :
    Wasm.wp module (captureProgram self i ks ++ [.ret]) Q { st with mem := mem } locals env := by
  induction ks generalizing i mem with
  | nil =>
    cases all
    rw [captureProgram, List.nil_append, Wasm.wp_ret_cons, values]
    exact done mem rel
  | cons k ks ih =>
    rw [List.length_cons] at all
    rw [captureProgram, ite_eq_left (object k (List.mem_cons_self ..))]
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, address]
    have read := reads i (by omega)
    have inside := read_inside read
    have most := rel.size_le
    refine wp_visit (locals := locals) (vs := locals.values) rel read ?_ (visits i (by omega)) fun mem' rel' => ?_
    · rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    · exact ih (i + 1) (by omega) (fun k mem => object k (List.mem_cons_of_mem _ mem)) rel'

/-- The chain of shape tests ends in the arm of the closure's shape. -/
theorem wp_shapes (ds : List (Array AbiKind)) {kinds : Array AbiKind} (i : Nat) (le : i ≤ shape.toNat)
    (here : ds[shape.toNat - i]? = some kinds) (size : captures.toNat = kinds.size)
    (object : ∀ k ∈ kinds, k.isObjectField = true)
    (reads : ∀ i, i < kinds.size → (u i).memory.readWord32
      (a.value + (headerBytes + captureSlotBytes * i)) = .ok (w i))
    (visits : ∀ i, i < kinds.size → Visits module env self st (u i) (w i) (u (i + 1)))
    (rel : Held st (u 0) mem) (done : Done Q st (u kinds.size)) :
    Wasm.wp module (shapeProgram self i ds) Q { st with mem := mem }
      (frame (UInt32.ofNat a.value) flags kind count captures shape cursor index) env := by
  induction ds generalizing i Q with
  | nil => simp at here
  | cons d ds ih =>
    have shapeLt := shape.toNat_lt
    have small : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
    simp only [shapeProgram, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      show (frame (UInt32.ofNat a.value) flags kind count captures shape cursor index).get 6 =
        some (.i32 shape) from rfl]
    refine wp_into done fun R done => ?_
    by_cases same : shape = UInt32.ofNat i
    · have zero : shape.toNat - i = 0 := by rw [same, small]; omega
      rw [zero, List.getElem?_cons_zero] at here
      obtain rfl := Option.some.inj here
      have sizeEq : captures = UInt32.ofNat d.size := by rw [← size, UInt32.ofNat_toNat]
      rw [ite_eq_left (c := shape = _) same, ite_eq_left (by decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
        show ({ frame (UInt32.ofNat a.value) flags kind count captures shape cursor index with values :=
          (frame (UInt32.ofNat a.value) flags kind count captures shape cursor index).values } : Wasm.Locals).get 5 =
          some (.i32 captures) from rfl]
      refine wp_into done fun R done => ?_
      rw [ite_eq_left (c := captures = _) sizeEq, ite_eq_left (by decide)]
      exact wp_captures d.toList 0 d.size (by simp) (fun k mem => object k (Array.mem_toList_iff.mp mem)) rfl rfl
        reads visits rel done
    · have ne : shape.toNat ≠ i := fun e => same (by rw [← e, UInt32.ofNat_toNat])
      rw [ite_eq_right (c := shape = _) same, ite_eq_right (by decide)]
      refine ih (i + 1) (by omega) ?_ done
      rw [show shape.toNat - i = (shape.toNat - (i + 1)) + 1 by omega, List.getElem?_cons_succ] at here
      exact here

/-- Which code runs for the children of each kind of object. -/
theorem wp_children {tables : ClosureTables} {hdr : Header} {n : Nat} {at_ : Nat → Nat}
    (slots : ChildSlots tables hdr n at_)
    (reads : ∀ i, i < n → (u i).memory.readWord32 (a.value + at_ i) = .ok (w i))
    (visits : ∀ i, i < n → Visits module env self st (u i) (w i) (u (i + 1)))
    (bound : (UInt32.ofNat a.value).toNat + headerBytes ≤ mem.pages * wasmPageBytes)
    (marker : mem.read32 (UInt32.ofNat a.value + UInt32.ofNat (4 * 4)) = hdr.aux0)
    (rel : Held st (u 0) mem) (done : Done Q st (u n)) :
    Wasm.wp module (childrenProgram self tables.descriptors.toList) Q { st with mem := mem }
      (frame (UInt32.ofNat a.value) flags hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 cursor index) env := by
  have code (k k' : Fir.Wasm.Concrete.ObjectKind) (ne : k ≠ k') : k.code ≠ k'.code := by
    cases k <;> cases k' <;> first | exact absurd rfl ne | decide
  let L := frame (UInt32.ofNat a.value) flags hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 cursor index
  have test (k : Fir.Wasm.Concrete.ObjectKind) {yes no : Wasm.Program} {R : Wasm.Assertion host}
      (done : Done R st (u n))
      (same : hdr.kind = k → ∀ R, Done R st (u n) → Wasm.wp module yes R { st with mem := mem } L env)
      (other : hdr.kind ≠ k → ∀ R, Done R st (u n) → Wasm.wp module no R { st with mem := mem } L env) :
      Wasm.wp module [.localGet 3, .const k.code, .eq, .iff 0 0 yes no] R { st with mem := mem } L env := by
    simp only [Wasm.wp_localGet_cons, show L.get 3 = some (.i32 hdr.kind.code) from rfl, Wasm.wp_const_cons,
      Wasm.wp_eq_cons]
    refine wp_into done fun R done => ?_
    rcases Classical.em (hdr.kind = k) with is | isNot
    · rw [ite_eq_left (c := hdr.kind.code = _) (by rw [is]), ite_eq_left (by decide)]
      exact same is R done
    · rw [ite_eq_right (c := hdr.kind.code = _) (code _ _ isNot), ite_eq_right (by decide)]
      exact other isNot R done
  have clash {k k' : Fir.Wasm.Concrete.ObjectKind} {P : Prop} (is : hdr.kind = k) (is' : hdr.kind = k')
      (ne : k.code ≠ k'.code) : P := absurd (by rw [← is, ← is']) ne
  have bodyRuns : ∀ R, Done R st (u n) → (hdr.kind = .constructor ∨ (hdr.kind = .opaque ∧ hdr.aux0 =
      residentArrayMarker)) → Wasm.wp module (slotsProgram self) R { st with mem := mem } L env := by
    intro R done kind
    cases slots with
    | words _ => exact wp_slots reads visits rel done
    | captures _ is => rcases kind with kind | ⟨kind, _⟩ <;> exact clash is kind (by decide)
    | leaf _ no _ no' => rcases kind with kind | ⟨kind, _⟩; exacts [absurd kind no, absurd kind no']
  unfold childrenProgram
  refine test .constructor done (fun is R done => bodyRuns R done (.inl is)) fun noCtor R done =>
    test .closure done (fun is R done => ?_) fun noClosure R done =>
      test .opaque done (fun is R done => ?_) fun noOpaque R done => ?_
  · cases slots with
    | words kind => rcases kind with kind | ⟨kind, _⟩ <;> exact clash is kind (by decide)
    | captures kinds _ look size object =>
      refine wp_shapes _ 0 (Nat.zero_le _) ?_ size object reads visits rel done
      rw [Nat.sub_zero, Array.getElem?_toList]
      exact look
    | leaf _ _ no => exact absurd is no
  · have mark : hdr.aux0 = residentArrayMarker := by
      cases slots with
      | words kind => rcases kind with kind | ⟨_, mark⟩; exacts [absurd kind noCtor, mark]
      | captures _ kind => exact absurd kind noClosure
      | leaf _ _ _ no => exact absurd is no
    have small : (UInt32.ofNat (4 * 4)).toNat = 16 := rfl
    simp only [Wasm.wp_localGet_cons, show L.get 1 = some (.i32 (UInt32.ofNat a.value)) from rfl,
      Wasm.wp_load32_cons, small]
    rw [ite_eq_right (by unfold headerBytes wasmPageBytes at bound; omega), marker, mark]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
    refine wp_into done fun R done => ?_
    rw [ite_eq_left (by decide)]
    exact bodyRuns R done (.inr ⟨is, mark⟩)
  · rw [Wasm.wp_ret_cons]
    cases slots with
    | words kind => rcases kind with kind | ⟨kind, _⟩; exacts [absurd kind noCtor, absurd kind noOpaque]
    | captures _ kind => exact absurd kind noClosure
    | leaf => exact done mem rel

end

theorem classify_shape (a : Word32) : match a.classify with
    | .immediate => a.value % 2 = 1
    | .sentinel => a.value = 0
    | .heap => a.value ≠ 0 ∧ a.value % 2 ≠ 1 ∧ a.value % 8 = 0
    | .invalid => True := by
  unfold Word32.classify
  by_cases zero : a.value = 0
  · simp [zero]
  by_cases odd : a.value % 2 = 1
  · simp [zero, odd]
  by_cases low : a.value % Fir.Wasm.Concrete.target.heapAlignment = 0
  · simp only [zero, odd, low, ite_true, ite_false]
    exact ⟨zero, odd, low⟩
  · simp [zero, odd, low]

/-- Every recorded marking is what a function with the generated body does, whatever follows that body. -/
theorem generated_runs {tf : Wasm.Function} {self : Nat} {tables : ClosureTables} {dead after : Wasm.Program}
    {s t : MemoryState} {a : Word32}
    (notImport : module.imports[self]? = none) (found : module.funcs[self - module.imports.length]? = some tf)
    (params : tf.params.length = 1) (results : tf.results.length = 0)
    (locals_ : tf.locals.map Wasm.ValueType.zero = List.replicate 10 (.i32 0))
    (body : tf.body = markProgram self tables.descriptors.toList dead ++ after)
    (marks : Marks tables s a t) : Visits module env self st s a t := by
  -- enter the function, and treat the odd and the zero words
  have enter (s : MemoryState) (a : Word32) (t : MemoryState)
      (small : a.value % 2 = 1 ∨ a.value = 0 → s = t)
      (large : a.value % 2 ≠ 1 → a.value ≠ 0 → ∀ mem (Q : Wasm.Assertion host), Held st s mem →
        Done Q st t → Wasm.wp module (heapProgram self tables.descriptors.toList dead) Q { st with mem := mem }
          ⟨[.i32 (UInt32.ofNat a.value)], List.replicate 10 (.i32 0), []⟩ env) :
      Visits module env self st s a t := by
    intro mem tail rel
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
    have word : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have finish : Done (FirTalos.Correctness.FunctionBodyPost tf (.i32 (UInt32.ofNat a.value) :: tail)
        (fun final values => values = tail ∧ ∃ mem', final = { st with mem := mem' } ∧ Held st t mem'))
        st t := by
      intro mem' rel'
      simp only [FirTalos.Correctness.FunctionBodyPost, results, Wasm.Function.numParams, params, List.take_zero,
        List.nil_append, List.drop_succ_cons, List.drop_zero]
      exact ⟨trivial, mem', rfl, rel'⟩
    rw [body]
    simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
      List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
    simp only [markProgram, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
      Wasm.wp_and_cons]
    have odd : ((1 : UInt32) &&& UInt32.ofNat a.value) = if a.value % 2 = 1 then 1 else 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, word, Nat.and_comm]
      have : a.value &&& (1 : UInt32).toNat = a.value % 2 := Nat.and_two_pow_sub_one_eq_mod a.value 1
      rw [this]
      split <;> simp <;> omega
    rw [odd]
    refine wp_into (locals := ⟨[.i32 (UInt32.ofNat a.value)], List.replicate 10 (.i32 0), []⟩) finish
      fun R finish => ?_
    by_cases isOdd : a.value % 2 = 1
    · rw [ite_eq_left (c := a.value % 2 = 1) isOdd, ite_eq_left (by decide), Wasm.wp_ret_cons]
      exact finish mem (small (.inl isOdd) ▸ rel)
    rw [ite_eq_right (c := a.value % 2 = 1) isOdd, ite_eq_right (by decide)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
      List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    refine wp_into (locals := ⟨[.i32 (UInt32.ofNat a.value)], List.replicate 10 (.i32 0), []⟩) finish
      fun R finish => ?_
    by_cases zero : a.value = 0
    · rw [ite_eq_left (c := _ = _) (by rw [zero]; rfl), ite_eq_left (by decide), Wasm.wp_ret_cons]
      exact finish mem (small (.inr zero) ▸ rel)
    rw [ite_eq_right (c := _ = _) (fun e => zero (by rw [← word, e]; rfl)), ite_eq_right (by decide)]
    exact large isOdd zero mem R rel finish
  -- a heap object: read its flags
  have object (s : MemoryState) (a : Word32) (t : MemoryState) (hdr : Header)
      (read : s.readLiveHeader a = .ok hdr) (base : heapBase ≤ a.value) (exact_ : hdr.ExactWords s.memory a)
      (next : ∀ mem (Q : Wasm.Assertion host), Held st s mem →
        HeaderAt mem (UInt32.ofNat a.value) hdr → Done Q st t →
        Wasm.wp module (liveProgram self tables.descriptors.toList) Q { st with mem := mem }
          (frame (UInt32.ofNat a.value) hdr.flags 0 0 0 0 0 0) env) :
      Visits module env self st s a t := by
    obtain ⟨heap, _, live, minimum, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
    have shape := classify_shape a
    rw [heap] at shape
    obtain ⟨nonzero, even, aligned⟩ := shape
    refine enter s a t (fun no => absurd no (by omega)) fun _ _ mem Q rel done => ?_
    have at_ := headerAt rel.toResidentMemoryRel exact_ (by omega)
    have word : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have above : ¬ UInt32.ofNat a.value < UInt32.ofNat heapBase := by
      rw [UInt32.lt_iff_toNat_lt, word, show (UInt32.ofNat heapBase).toNat = heapBase from
        UInt32.toNat_ofNat_of_lt' (by decide)]
      exact Nat.not_lt.mpr base
    have low : UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) &&& UInt32.ofNat a.value = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.and_comm, UInt32.toNat_and, word]
      exact (Nat.and_two_pow_sub_one_eq_mod a.value 3).trans aligned
    have flagsLive : liveFlag &&& hdr.flags = liveFlag := by
      unfold Header.flags; rw [live]; cases hdr.persistent <;> decide
    let L : Wasm.Locals := ⟨[.i32 (UInt32.ofNat a.value)], List.replicate 10 (.i32 0), []⟩
    have get (vs : List Wasm.Value) : ({ L with values := vs } : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat a.value)) := rfl
    unfold heapProgram
    show Wasm.wp module _ Q _ { L with values := [] } env
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    rw [ite_eq_right (c := _ < _) above]
    refine wp_when (locals := L) ?_
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
    rw [low]
    refine wp_when (locals := L) ?_
    rw [Wasm.wp_localGet_cons, get]
    simp only []
    rw [Wasm.wp_const_cons, Wasm.wp_add_cons]
    simp only [UInt32.zero_add]
    rw [Wasm.wp_localSet_cons]
    show Wasm.wp module _ Q _ { frame (UInt32.ofNat a.value) 0 0 0 0 0 0 0 with values := [] } env
    refine wp_field (i := 1) at_ rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ Q _ (frame (UInt32.ofNat a.value) hdr.flags 0 0 0 0 0 0) env
    simp only [Wasm.wp_localGet_cons, show (frame (UInt32.ofNat a.value) hdr.flags 0 0 0 0 0 0).get 2 =
      some (.i32 hdr.flags) from rfl, Wasm.wp_const_cons, Wasm.wp_and_cons, flagsLive, Wasm.wp_eq_cons, ite_true]
    refine wp_into done fun R done => ?_
    rw [ite_eq_left (by decide)]
    exact next mem R rel at_ done
  induction marks with
  | @skip s a word =>
    refine enter s a s (fun _ => rfl) fun even nonzero => ?_
    have shape := classify_shape a
    rcases word with word | word <;> rw [word] at shape
    · exact absurd shape even
    · exact absurd shape nonzero
  | @done s a hdr read base exact_ per =>
    refine object s a s hdr read base exact_ fun mem Q rel at_ done => ?_
    have live := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.1
    have flagsPer : persistentFlag &&& hdr.flags = persistentFlag := by
      unfold Header.flags; rw [live, per]; decide
    unfold liveProgram
    simp only [Wasm.wp_localGet_cons, show (frame (UInt32.ofNat a.value) hdr.flags 0 0 0 0 0 0).get 2 =
      some (.i32 hdr.flags) from rfl, Wasm.wp_const_cons, Wasm.wp_and_cons, flagsPer, Wasm.wp_eq_cons, ite_true]
    refine wp_into done fun R done => ?_
    rw [ite_eq_left (by decide), Wasm.wp_ret_cons]
    exact done mem rel
  | @mark s a hdr n at_ u w read base exact_ counted written slots reads _ visits =>
    refine object s a (u n) hdr read base exact_ fun mem Q rel header done => ?_
    obtain ⟨_, _, live, minimum, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
    have flags : hdr.flags = liveFlag := by unfold Header.flags; rw [live, counted]; decide
    have word : (UInt32.ofNat a.value).toNat = a.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
    have bound := header.bound
    have fits : (UInt32.ofNat a.value).toNat + headerBytes ≤ UInt32.size := by
      rw [word]; exact Nat.le_trans (by omega) rel.size_le
    have rel' := writeMarked rel.toResidentMemoryRel exact_ live (by omega) written
    have inside (k : Nat) (small : k < 8) : (UInt32.ofNat a.value + UInt32.ofNat (4 * k)).toNat + 4 ≤ mem.pages * wasmPageBytes := by
      unfold headerBytes at fits bound
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (n := 4 * k) (by unfold UInt32.size; omega),
        Nat.mod_eq_of_lt (by unfold UInt32.size at fits; omega)]
      omega
    have rel' : Held st _ _ := ⟨rel', rel.tail.trans ((SameTail.write32 (inside 1 (by decide))).trans
      (SameTail.write32 (by rw [ResidentMemoryRel.write32_pages]; exact inside 2 (by decide))))⟩
    have marker := kept (x := liveFlag + persistentFlag) (y := 0) header fits (k := 4) (by decide) rfl
    rw [flags]
    unfold liveProgram
    simp only [Wasm.wp_localGet_cons, show (frame (UInt32.ofNat a.value) liveFlag 0 0 0 0 0 0).get 2 =
      some (.i32 liveFlag) from rfl, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
    rw [ite_eq_right (c := persistentFlag &&& liveFlag = persistentFlag) (by decide)]
    refine wp_into done fun R done => ?_
    rw [ite_eq_right (by decide)]
    unfold updateProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons,
      show (frame (UInt32.ofNat a.value) liveFlag 0 0 0 0 0 0).get 2 = some (.i32 liveFlag) from rfl,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
    refine wp_unless (by decide) (wp_field (i := 0) header rfl rfl ?_)
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code 0 0 0 0 0 with
      values := [] } env
    refine wp_field (i := 5) header rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 0 0 0 0 with
      values := [] } env
    refine wp_field (i := 6) header rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2 0 0 0 with
      values := [] } env
    refine wp_field (i := 7) header rfl rfl ?_
    simp only [Wasm.wp_localSet_cons]
    show Wasm.wp module _ R _ (frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 0 0)
      env
    have one : (UInt32.ofNat (4 * 1)).toNat = 4 := rfl
    have two : (UInt32.ofNat (4 * 2)).toNat = 8 := rfl
    have get (vs : List Wasm.Value) : ({ frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2
      hdr.aux3 0 0 with values := vs } : Wasm.Locals).get 1 = some (.i32 (UInt32.ofNat a.value)) := rfl
    show Wasm.wp module _ R _ { frame (UInt32.ofNat a.value) liveFlag hdr.kind.code hdr.aux1 hdr.aux2 hdr.aux3 0 0
      with values := [] } env
    simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_store32_cons, one, two,
      ResidentMemoryRel.write32_pages]
    rw [ite_eq_right (by unfold headerBytes wasmPageBytes at bound; omega),
      ite_eq_right (by unfold headerBytes wasmPageBytes at bound; omega)]
    exact wp_children slots reads visits bound marker rel' done

/-- Every recorded marking is what the emitted function does. -/
theorem mark_runs {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {self : Nat} {tables : ClosureTables}
    {s t : MemoryState} {a : Word32}
    (emitted : markPersistentFunction tables.descriptors = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (notImport : module.imports[self]? = none)
    (found : module.funcs[self - module.imports.length]? = some tf)
    (marks : Marks tables s a t) : Visits module env self st s a t := by
  obtain ⟨dead, body⟩ := mark_adapted emitted adapted call
  obtain ⟨_, _, _, _, p, r, l⟩ := emitted_shape emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have params : tf.params.length = 1 := by rw [paramsEq]; simpa using p
  have results : tf.results.length = 0 := by rw [resultsEq]; simpa using r
  have locals_ : tf.locals.map Wasm.ValueType.zero = List.replicate 10 (.i32 0) := by
    rw [localsEq, show f.locals.toList.map _ = (f.locals.toList.map (·.2)).map _ from (List.map_map ..).symm, l]; rfl
  exact generated_runs notImport found params results locals_ body marks

/-- Marking a constant's value: when the source marks `v` and everything
reachable from it, the emitted function returns nothing and leaves a memory
that represents the marked heap, with every object at its old address. -/
theorem persist_implements {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {self : Nat}
    {tables : ClosureTables} {s : MemoryState} {m : AddrMap} {h h' : Fir.LeanIR.Spec.Heap .bits32}
    {v : Fir.LeanIR.Spec.Value .bits32} {a : Word32} {tail : List Wasm.Value}
    (emitted : markPersistentFunction tables.descriptors = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (call : FirTalos.callIndex? sm (.declaration markPersistentName) = some self)
    (notImport : module.imports[self]? = none)
    (found : module.funcs[self - module.imports.length]? = some tf)
    (rel : HeapRel tables h s m) (canonical : CanonicalHeaders h s m) (val : SpecObjectRel m a v)
    (memory : ResidentMemoryRel s st.mem) (step : Fir.LeanIR.Spec.persistAt h.size h v = .ok h') :
    ∃ t, HeapRel tables h' t m ∧ CanonicalHeaders h' t m ∧ t.heapCursor = s.heapCursor ∧
      Wasm.TerminatesWith env module self st (.i32 (UInt32.ofNat a.value) :: tail)
        (fun final values => values = tail ∧ ∃ mem, final = { st with mem := mem } ∧ Held st t mem) := by
  obtain ⟨t, _, marks, cursor, next, canonical'⟩ := rel.persist_marks canonical val step
  exact ⟨t, next, canonical', cursor,
    mark_runs emitted adapted call notImport found marks st.mem tail ⟨memory, .refl _⟩⟩

end FirTalos.ResidentMark

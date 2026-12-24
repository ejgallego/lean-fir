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
open FirTalos.ResidentIncrement (wp_choose)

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
      shapes_adapted (vars ▸ address_at) (vars ▸ captures_at) (vars ▸ shape_at) call shapes.size 0 rfl shaped labels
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
        rw [← mem2, ResidentMemoryRel.read32_write32_disjoint _ _ _ _ (.inl (by rw [place 2 (by omega), place k small]; omega)),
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

end FirTalos.ResidentMark

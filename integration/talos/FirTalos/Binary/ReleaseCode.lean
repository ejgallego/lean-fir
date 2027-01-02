module

public import FirTalos.Binary.HostedDelete
import all Fir.Wasm.Emit.ResidentRelease

/-!
# The code of the recursive decrement

`decrementProgram` is the translated body of `fir_dec_once` when the allocator is
present: after the children, every branch gives the block to the recycler. The
code for closures stays a parameter, because it depends on the descriptor table.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FirTalos.Linking
open Lean Wasm FirTalos.Concrete Fir.Wasm.Concrete
open FirTalos.Concrete.ResidentRelease Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentAllocator (recycleName)
open private arrayReleaseLoop constructorReleaseLoop from Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (objectParam checkParam addressLocal kindLocal countLocal
  captureCountLocal descriptorLocal refCountLocal flagsLocal markerLocal arrayCursorLocal
  arrayIndexLocal)

/-- The end of a release: the recycler gets the block. -/
def recycleEnd (recycle : Nat) : Program := [.localGet addressIndex, .call recycle, .ret]

/-- Release the slots behind the header, then the block. -/
def slotsProgram (self recycle : Nat) : Program :=
  [.localGet addressIndex, .const (UInt32.ofNat headerBytes), .add, .localSet arrayCursorIndex, .const 0, .localSet arrayIndex,
    .loop 0 0 (arrayReleaseLoopBody self)] ++ recycleEnd recycle

def opaqueProgram (self recycle : Nat) : Program :=
  [.localGet markerIndex, .const Fir.Wasm.Emit.ResidentContainerLayout.arrayMarker, .eq,
    .iff 0 0 (slotsProgram self recycle) (recycleEnd recycle)]

/-- The three object-kind branches; every other kind has no children. -/
def ownedProgram (self recycle : Nat) (closure : Program) : Program :=
  [.localGet kindIndex, .const ObjectKind.constructor.code, .eq, .iff 0 0 (slotsProgram self recycle)
    [.localGet kindIndex, .const ObjectKind.closure.code, .eq, .iff 0 0 closure
      [.localGet kindIndex, .const ObjectKind.opaque.code, .eq, .iff 0 0 (opaqueProgram self recycle) (recycleEnd recycle)]]]

/-- The code of the recursive decrement of the linked module. -/
def decrementProgram (self release recycle : Nat) (closure : Program) : Program :=
  decrementOnceProgram persistentReleaseProgram (lastReferenceProgram release (ownedProgram self recycle closure))

/-- The parameters and locals of the emitted function have the expected positions. -/
structure LocalsAt (f : Fir.Wasm.Function) : Prop where
  x0 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0
  x1 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) checkParam = some 1
  x2 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) addressLocal = some 2
  x3 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) kindLocal = some 3
  x4 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) countLocal = some 4
  x5 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) captureCountLocal = some 5
  x6 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) descriptorLocal = some 6
  x7 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) refCountLocal = some 7
  x8 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) flagsLocal = some 8
  x9 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) markerLocal = some 9
  x10 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) arrayCursorLocal = some 10
  x11 : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) arrayIndexLocal = some 11

theorem localsAt {descriptors : Array (Array Fir.Wasm.AbiKind)} {f : Fir.Wasm.Function}
    (made : decrementOnceFunction descriptors true = .ok f) : LocalsAt f := by
  have vars : f.params.toList ++ f.locals.toList = [(objectParam, Fir.Wasm.AbiKind.tobject), (checkParam, Fir.Wasm.AbiKind.uint32), (addressLocal, Fir.Wasm.AbiKind.uint32), (kindLocal, Fir.Wasm.AbiKind.uint32), (countLocal, Fir.Wasm.AbiKind.uint32), (captureCountLocal, Fir.Wasm.AbiKind.uint32), (descriptorLocal, Fir.Wasm.AbiKind.uint32), (refCountLocal, Fir.Wasm.AbiKind.uint32), (flagsLocal, Fir.Wasm.AbiKind.uint32), (markerLocal, Fir.Wasm.AbiKind.uint32), (arrayCursorLocal, Fir.Wasm.AbiKind.uint32), (arrayIndexLocal, Fir.Wasm.AbiKind.uint32)] := by
    unfold decrementOnceFunction at made
    split at made
    · cases made
    simp only [Bind.bind, Except.bind] at made
    split at made <;> cases made
    rfl
  constructor <;> rw [vars] <;> simp [FirTalos.findFVar?, objectParam, checkParam, addressLocal, kindLocal, countLocal, captureCountLocal, descriptorLocal, refCountLocal, flagsLocal, markerLocal, arrayCursorLocal, arrayIndexLocal]

variable {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {self release recycle : Nat}

theorem noop_adapted (at_ : LocalsAt f) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels (checkedNoop) = .ok (checkedNoopProgram) := by
  simp [checkedNoop, checkedNoopProgram, at_.x1, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

theorem end_adapted (at_ : LocalsAt f) (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels (finishReleaseBody true) = .ok (recycleEnd recycle) := by
  simp [finishReleaseBody, recycleEnd, two, at_.x2, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

theorem persistent_adapted (at_ : LocalsAt f) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels (persistentReleaseBody) = .ok (persistentReleaseProgram) := by
  simp [persistentReleaseBody, persistentReleaseProgram, noop_adapted at_, at_.x2, at_.x3, at_.x9, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

theorem above_adapted (at_ : LocalsAt f) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels (decrementAboveOneBody) = .ok (decrementAboveOneProgram) := by
  simp [decrementAboveOneBody, decrementAboveOneProgram, at_.x2, at_.x7, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

theorem slots_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle) (loop : FVarId) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels (slotReleaseBody loop true) = .ok (slotsProgram self recycle) := by
  unfold slotReleaseBody
  rw [FirTalos.Correctness.instructions_append, end_adapted at_ two]
  simp [slotsProgram, arrayReleaseLoopBody, FirTalos.findLabel?, own, at_.x2, at_.x4, at_.x10, at_.x11, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]
  rfl

theorem opaque_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self) (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle) (labels : FirTalos.LabelContext) :
    FirTalos.instructions sm f labels (opaqueReleaseBody true) = .ok (opaqueProgram self recycle) := by
  simp [opaqueReleaseBody, arrayReleaseBody, opaqueProgram, slots_adapted at_ own two, end_adapted at_ two, at_.x9, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

variable {descriptors : Array (Array Fir.Wasm.AbiKind)} {source : List Fir.Wasm.Instruction} {closure : Program}

/-- One comparison of a local with a constant. -/
theorem dispatch_adapted {x : FVarId} {i : Nat} {kind : Fir.Wasm.AbiKind} {word : UInt32} {yes no : List Fir.Wasm.Instruction} {yes' no' : Program}
    (labels : FirTalos.LabelContext) (at_ : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) x = some i)
    (left : ∀ labels, FirTalos.instructions sm f labels yes = .ok yes') (right : ∀ labels, FirTalos.instructions sm f labels no = .ok no') :
    FirTalos.instructions sm f labels ([.localGet x] ++ equalsConst kind word ++ [.ifElse yes no]) =
      .ok [.localGet i, .const word, .eq, .iff 0 0 yes' no'] := by
  simp [equalsConst, FirTalos.instructions, FirTalos.instruction, at_, left, right, Bind.bind, Except.bind, pure, Except.pure]

theorem owned_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (closures : descriptorReleaseBody true descriptors.toList 0 = .ok source)
    (adapted : ∀ labels, FirTalos.instructions sm f labels source = .ok closure) :
    ∃ body, ownedReleaseBody descriptors true = .ok body ∧ ∀ labels, FirTalos.instructions sm f labels body = .ok (ownedProgram self recycle closure) := by
  refine ⟨_, by unfold ownedReleaseBody; rw [closures]; rfl, fun labels => ?_⟩
  exact dispatch_adapted labels at_.x3 (slots_adapted at_ own two _) fun labels => dispatch_adapted labels at_.x3 adapted fun labels =>
    dispatch_adapted labels at_.x3 (opaque_adapted at_ own two) (end_adapted at_ two)

theorem last_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (closures : descriptorReleaseBody true descriptors.toList 0 = .ok source)
    (adapted : ∀ labels, FirTalos.instructions sm f labels source = .ok closure) :
    ∃ body, lastReferenceReleaseBody descriptors true = .ok body ∧ ∀ labels, FirTalos.instructions sm f labels body = .ok (lastReferenceProgram release (ownedProgram self recycle closure)) := by
  obtain ⟨inner, made, code⟩ := owned_adapted at_ own two closures adapted
  refine ⟨_, by unfold lastReferenceReleaseBody; rw [made]; rfl, fun labels => ?_⟩
  simp [FirTalos.Correctness.instructions_append, lastReferenceReleaseBody, made, lastReferenceProgram, one, code, at_.x2, at_.x3, at_.x4, at_.x5, at_.x9, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

theorem ordinary_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (closures : descriptorReleaseBody true descriptors.toList 0 = .ok source)
    (adapted : ∀ labels, FirTalos.instructions sm f labels source = .ok closure) :
    ∃ body, ordinaryReleaseBody descriptors true = .ok body ∧ ∀ labels, FirTalos.instructions sm f labels body = .ok (ordinaryReleaseProgram (lastReferenceProgram release (ownedProgram self recycle closure))) := by
  obtain ⟨inner, made, code⟩ := last_adapted at_ own one two closures adapted
  refine ⟨_, by unfold ordinaryReleaseBody; rw [made]; rfl, fun labels => ?_⟩
  simp [FirTalos.Correctness.instructions_append, ordinaryReleaseBody, made, ordinaryReleaseProgram, above_adapted at_, code, at_.x2, at_.x7, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

theorem live_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (closures : descriptorReleaseBody true descriptors.toList 0 = .ok source)
    (adapted : ∀ labels, FirTalos.instructions sm f labels source = .ok closure) :
    ∃ body, liveReleaseBody descriptors true = .ok body ∧ ∀ labels, FirTalos.instructions sm f labels body = .ok (liveReleaseProgram persistentReleaseProgram (lastReferenceProgram release (ownedProgram self recycle closure))) := by
  obtain ⟨inner, made, code⟩ := ordinary_adapted at_ own one two closures adapted
  refine ⟨_, by unfold liveReleaseBody; rw [made]; rfl, fun labels => ?_⟩
  simp [FirTalos.Correctness.instructions_append, liveReleaseBody, made, probeCompleteHeader, probeCompleteHeaderProgram, liveReleaseProgram, persistent_adapted at_, code, at_.x2, at_.x6, at_.x8, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

theorem aligned_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (closures : descriptorReleaseBody true descriptors.toList 0 = .ok source)
    (adapted : ∀ labels, FirTalos.instructions sm f labels source = .ok closure) :
    ∃ body, alignedReleaseBody descriptors true = .ok body ∧ ∀ labels, FirTalos.instructions sm f labels body = .ok (alignedReleaseProgram persistentReleaseProgram (lastReferenceProgram release (ownedProgram self recycle closure))) := by
  obtain ⟨inner, made, code⟩ := live_adapted at_ own one two closures adapted
  refine ⟨_, by unfold alignedReleaseBody; rw [made]; rfl, fun labels => ?_⟩
  simp [FirTalos.Correctness.instructions_append, alignedReleaseBody, made, alignedReleaseProgram, code, at_.x0, at_.x2, at_.x8, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

theorem decrement_adapted (at_ : LocalsAt f) (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (closures : descriptorReleaseBody true descriptors.toList 0 = .ok source)
    (adapted : ∀ labels, FirTalos.instructions sm f labels source = .ok closure) :
    ∃ body, decrementOnceBody descriptors true = .ok body ∧ ∀ labels, FirTalos.instructions sm f labels body = .ok (decrementProgram self release recycle closure) := by
  obtain ⟨inner, made, code⟩ := aligned_adapted at_ own one two closures adapted
  refine ⟨_, by unfold decrementOnceBody; rw [made]; rfl, fun labels => ?_⟩
  simp [FirTalos.Correctness.instructions_append, decrementOnceBody, made, decrementProgram, decrementOnceProgram, noop_adapted at_, code, at_.x0, FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32, objectIndex, checkIndex, addressIndex, kindIndex, countIndex, captureCountIndex, descriptorIndex, refCountIndex, flagsIndex, markerIndex, arrayCursorIndex, arrayIndex]

/-- The emitter gives exactly `decrementProgram`. -/
theorem decrementOnce_adapted (made : decrementOnceFunction descriptors true = .ok f)
    (own : FirTalos.callIndex? sm (.declaration decrementOnceName) = some self)
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (closures : descriptorReleaseBody true descriptors.toList 0 = .ok source)
    (adapted : ∀ labels, FirTalos.instructions sm f labels source = .ok closure) :
    FirTalos.instructions sm f [] f.body = .ok (decrementProgram self release recycle closure) := by
  obtain ⟨body, ok, code⟩ := decrement_adapted (localsAt made) own one two closures adapted
  unfold decrementOnceFunction at made
  split at made
  · cases made
  simp only [ok, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at made
  have same := congrArg Fir.Wasm.Function.body made
  rw [← same]
  exact code []

end FirTalos.Linking

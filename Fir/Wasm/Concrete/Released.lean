module

public import Fir.Wasm.Concrete.ClosureRuntime

/-!
# Operations keep the list of released blocks

`MemoryState.released` is changed only by the host functions that reuse blocks.
Every other operation of the runtime returns a state with the same list.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Wasm.Concrete

/-- The operation returns only states with the list of `s`. -/
def Keeps {ε β : Type} (list : β → List ReleasedBlock) (s : MemoryState) (r : Except ε β) : Prop :=
  ∀ t, r = .ok t → list t = s.released

abbrev KeepsReleased {ε : Type} : MemoryState → Except ε MemoryState → Prop := Keeps (·.released)
abbrev KeepsAlloc {ε : Type} : MemoryState → Except ε (MemoryState × Word32) → Prop := Keeps (·.1.released)

namespace Keeps

variable {ε α β : Type} {list : β → List ReleasedBlock} {s t : MemoryState} {a : Word32}

theorem error {e : ε} : Keeps list s (.error e) := by rintro _ ⟨⟩
theorem ok {t : β} (same : list t = s.released) : Keeps list s (Except.ok (ε := ε) t) := by rintro _ ⟨⟩; exact same

theorem bind {x : Except ε α} {f : α → Except ε β} (keeps : ∀ v, x = .ok v → Keeps list s (f v)) : Keeps list s (x >>= f) := by
  cases x with
  | error => exact error
  | ok v => exact keeps v rfl

theorem trans {r : Except ε β} (first : t.released = s.released) (next : Keeps list t r) : Keeps list s r :=
  fun u ok => (next u ok).trans first

theorem lift {r : Except MemoryError β} (keeps : Keeps list s r) : Keeps list s (liftMemory r) := by
  cases r with
  | error => exact error
  | ok => exact ok (keeps _ rfl)

/-! ## Allocation -/

theorem allocate {n : Nat} : KeepsAlloc s (s.allocate n) := by
  rintro ⟨t, a⟩ found
  unfold MemoryState.allocate at found
  dsimp only [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind, Pure.pure, Except.pure] at found
  repeat' split at found
  all_goals first | cases found; rfl | cases found

theorem allocateObject {k : ObjectKind} {n : Nat} {p : Bool} {x y z w : UInt32} :
    KeepsAlloc s (s.allocateObject k n p x y z w) :=
  bind fun r found => have same := allocate r found; bind fun _ _ => ok same

/-- Close the goal for an operation that allocates an object and then fills it. -/
local macro "filled" : tactic =>
  `(tactic| exact bind fun r found => have same := lift allocateObject r found; bind fun _ _ => ok same)

/-- Follow every path of a `do` block. -/
local macro "keeps" : tactic =>
  `(tactic| repeat' first
    | exact error | exact ok rfl | filled | dsimp only | split | refine bind fun _ _ => ?_)

theorem encodeTagged {n : UInt64} : KeepsAlloc s (encodeTagged s n) := by
  unfold Concrete.encodeTagged
  split
  · exact ok rfl
  · exact error

theorem allocateBoxedScalar {x : BoxedScalar} : KeepsAlloc s (allocateBoxedScalar s x) := by filled

theorem boxScalar {x : BoxedScalar} : KeepsAlloc s (boxScalar s x) := by
  unfold Concrete.boxScalar
  split
  · exact encodeTagged
  · exact allocateBoxedScalar

theorem allocateNatural {n : Nat} : KeepsAlloc s (allocateNatural s n) := by
  unfold Concrete.allocateNatural
  split
  · exact encodeTagged
  · refine bind fun _ _ => ?_
    filled

theorem allocateInteger {z : Int} : KeepsAlloc s (allocateInteger s z) := by
  refine bind fun _ _ => ?_
  filled

theorem allocateString {x : String} : KeepsAlloc s (allocateString s x) := by
  refine bind fun _ _ => ?_
  filled

theorem allocateResidentArray {xs : Array Word32} {n : Nat} : KeepsAlloc s (allocateResidentArray s xs n) := by
  unfold Concrete.allocateResidentArray
  keeps

theorem allocateConstructor {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array Word32} :
    KeepsAlloc s (allocateConstructor s info fields) := by
  unfold Concrete.allocateConstructor Concrete.encodeTagged
  keeps

theorem allocateClosure {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable} {f : Lean.Name} {n : Nat}
    {kinds : Array AbiKind} {lanes : Array LaneValue} :
    KeepsAlloc s (allocateClosure s dispatch descriptors f n kinds lanes) := by
  unfold Concrete.allocateClosure
  keeps

/-! ## Updates -/

theorem writeLiveHeader {hdr : Header} : KeepsReleased s (writeLiveHeader s a hdr) := bind fun _ _ => ok rfl

theorem incrementReference {n : Nat} {check : Bool} : KeepsReleased s (incrementReference s a n check) := by
  unfold Concrete.incrementReference Concrete.writeLiveHeader
  keeps

theorem writeObjectField {i : Nat} {w : Word32} : KeepsReleased s (writeObjectField s a i w) :=
  bind fun _ _ => bind fun _ _ => ok rfl

theorem writeTag {tag : Nat} : KeepsReleased s (writeTag s a tag) :=
  bind fun _ _ => bind fun _ _ => bind fun _ _ => ok rfl

theorem writeUSizeSlot {slot : Nat} {v : UInt32} : KeepsReleased s (writeUSizeSlot s a slot v) := by
  unfold Concrete.writeUSizeSlot writeUSizeField
  keeps

theorem writeUInt8 {i j : Nat} {v : UInt8} : KeepsReleased s (writeScalarUInt8Field s a i j v) :=
  bind fun _ _ => bind fun _ _ => bind fun _ _ => ok rfl
theorem writeUInt16 {i j : Nat} {v : UInt16} : KeepsReleased s (writeScalarUInt16Field s a i j v) :=
  bind fun _ _ => bind fun _ _ => bind fun _ _ => ok rfl
theorem writeUInt32 {i j : Nat} {v : UInt32} : KeepsReleased s (writeScalarUInt32Field s a i j v) :=
  bind fun _ _ => bind fun _ _ => bind fun _ _ => ok rfl
theorem writeUInt64 {i j : Nat} {v : UInt64} : KeepsReleased s (writeScalarUInt64Field s a i j v) :=
  bind fun _ _ => bind fun _ _ => bind fun _ _ => ok rfl

private theorem deadNoOp : KeepsReleased s (persistenceDeadNoOp s a) := by
  unfold persistenceDeadNoOp
  refine bind fun _ _ => ?_
  split
  · exact ok rfl
  · exact error

private theorem fold {op : MemoryState → Word32 → Except ConcreteError MemoryState}
    (keeps : ∀ s a, KeepsReleased s (op s a)) : ∀ (list : List Word32) (s : MemoryState), KeepsReleased s (list.foldlM op s)
  | [], _ => ok rfl
  | a :: list, s => bind fun t ok => trans (keeps s a t ok) (fold keeps list t)

private theorem markFuel (descriptors : ClosureDescriptorTable) :
    ∀ (fuel : Nat) (s : MemoryState) (a : Word32), KeepsReleased s (markPersistentFuel fuel s a descriptors) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s a
    unfold markPersistentFuel
    split
    · split
      · exact deadNoOp
      · exact error
      · split
        · exact ok rfl
        · exact error
    · exact ok rfl
    · exact ok rfl
    · exact error
  | succ fuel ih =>
    intro s a
    unfold markPersistentFuel
    split
    · split
      · exact deadNoOp
      · exact error
      · split
        · exact ok rfl
        · exact bind fun owned _ => bind fun t ok => trans (writeLiveHeader t ok) (fold ih owned t)
    · exact ok rfl
    · exact ok rfl
    · exact error

theorem markPersistent {descriptors : ClosureDescriptorTable} : KeepsReleased s (markPersistent s a descriptors) :=
  markFuel _ _ _ _

end Keeps
end Fir.Wasm.Concrete

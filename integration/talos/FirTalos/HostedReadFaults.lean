import FirTalos.HostedAllocation

/-!
# Concrete reads cannot exhaust linear memory

All read paths are covered here, including the ones that reject malformed
data. A checked word read decodes a UInt32, which always fits a Word32.
-/

namespace FirTalos.HostedSteps.ReadSafety

open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

private def Avoid {ε α : Type} (bad : Nat → ε) (x : Except ε α) : Prop :=
  ∀ n, x ≠ .error (bad n)

private theorem seq {ε α β : Type} {bad : Nat → ε} {x : Except ε α} {f : α → Except ε β}
    (a : Avoid bad x) (b : ∀ y, Avoid bad (f y)) : Avoid bad (x >>= f) := by
  cases x with
  | ok y => exact b y
  | error e => intro n eq; cases eq; exact a n rfl

private abbrev Mem {α : Type} (x : Except MemoryError α) :=
  Avoid MemoryError.addressSpaceExhausted x

private abbrev Safe {α : Type} (x : Except ConcreteError α) :=
  Avoid (fun n => .target (.addressSpaceExhausted n)) x

private theorem lift {α : Type} {x : Except MemoryError α} (ok : Mem x) :
    Safe (liftMemory x) := by
  intro n eq
  cases x with
  | ok => cases eq
  | error e =>
    cases e <;> cases eq
    exact ok n rfl

variable (m : LinearMemory) (a : Nat) (s : MemoryState) (w : Word32)
  (i off : Nat) (h : Header)

private theorem byte : Mem (m.readByte a) := by
  unfold LinearMemory.readByte
  split <;> intro _ eq <;> cases eq

private theorem u16 : Mem (m.readUInt16 a) := by
  unfold LinearMemory.readUInt16
  repeat' first | exact byte _ _ | refine seq ?_ (fun _ => ?_) | (intro _ eq; cases eq)

private theorem u32 : Mem (m.readUInt32 a) := by
  unfold LinearMemory.readUInt32
  repeat' first | exact byte _ _ | refine seq ?_ (fun _ => ?_) | (intro _ eq; cases eq)

private theorem u64 : Mem (m.readUInt64 a) := by
  unfold LinearMemory.readUInt64
  repeat' first | exact u32 _ _ | refine seq ?_ (fun _ => ?_) | (intro _ eq; cases eq)

private theorem word : Mem (m.readWord32 a) := by
  unfold LinearMemory.readWord32
  refine seq (u32 _ _) ?_
  intro v
  have bound : v.toNat < wordModulus := v.toNat_lt
  simp only [Word32.ofNat?, bound, ↓reduceDIte]
  intro _ eq
  cases eq

private theorem header : Mem (Header.read m w) := by
  unfold Header.read
  repeat' first | exact u32 _ _ | refine seq ?_ (fun _ => ?_) | split | (intro _ eq; cases eq)

private theorem live : Mem (s.readLiveHeader w) := by
  unfold MemoryState.readLiveHeader
  repeat' first | exact header _ _ | refine seq ?_ (fun _ => ?_) | dsimp only | split | (intro _ eq; cases eq)

private theorem ctor : Safe (readConstructorHeader s w) := by
  unfold readConstructorHeader
  repeat' first | apply lift | exact live _ _ | refine seq ?_ (fun _ => ?_) | dsimp only | split | (intro _ eq; cases eq)

private theorem tag : Safe (readTag s w) := by
  unfold readTag
  repeat' first
    | exact lift (live _ _) | exact lift (u64 _ _)
    | refine seq ?_ (fun _ => ?_)
    | split
    | (intro _ eq; cases eq)

private theorem boxed : Safe (readHeapBoxedScalar s w h) := by
  unfold readHeapBoxedScalar
  repeat' first
    | exact lift (u64 _ _)
    | refine seq ?_ (fun _ => ?_)
    | dsimp only
    | split
    | (intro _ eq; cases eq)

private theorem unbox (kind : BoxedScalarKind) : Safe (readBoxedScalar s kind w) := by
  unfold readBoxedScalar
  repeat' first
    | exact lift (live _ _) | exact tag _ _ | exact boxed _ _ _
    | refine seq ?_ (fun _ => ?_)
    | dsimp only
    | split
    | (intro _ eq; cases eq)

private theorem shared : Safe (readIsShared s w) := by
  unfold readIsShared
  repeat' first
    | exact lift (live _ _)
    | refine seq ?_ (fun _ => ?_)
    | split
    | (intro _ eq; cases eq)

private theorem field : Safe (readObjectField s w i) := by
  unfold readObjectField
  repeat' first
    | exact ctor _ _ | exact lift (word _ _)
    | refine seq ?_ (fun _ => ?_)
    | dsimp only
    | split
    | (intro _ eq; cases eq)

private theorem usize : Safe (readUSizeSlot s w i) := by
  unfold readUSizeSlot readUSizeField
  repeat' first
    | exact ctor _ _ | exact lift (u32 _ _)
    | refine seq ?_ (fun _ => ?_)
    | dsimp only
    | split
    | (intro _ eq; cases eq)

private theorem addr (n : Nat) : Safe (scalarFieldAddress w h i off n) := by
  unfold scalarFieldAddress
  repeat' first
    | refine seq ?_ (fun _ => ?_)
    | dsimp only
    | split
    | (intro _ eq; cases eq)

private theorem scalar8 : Safe (readScalarUInt8Field s w i off) := by
  unfold readScalarUInt8Field
  exact seq (ctor _ _) fun _ => seq (addr _ _ _ _ _) fun _ => lift (byte _ _)

private theorem scalar16 : Safe (readScalarUInt16Field s w i off) := by
  unfold readScalarUInt16Field
  exact seq (ctor _ _) fun _ => seq (addr _ _ _ _ _) fun _ => lift (u16 _ _)

private theorem scalar32 : Safe (readScalarUInt32Field s w i off) := by
  unfold readScalarUInt32Field
  exact seq (ctor _ _) fun _ => seq (addr _ _ _ _ _) fun _ => lift (u32 _ _)

private theorem scalar64 : Safe (readScalarUInt64Field s w i off) := by
  unfold readScalarUInt64Field
  exact seq (ctor _ _) fun _ => seq (addr _ _ _ _ _) fun _ => lift (u64 _ _)


/-- Includes failures with a diagnostic, excluding a fabricated allocation
request. No precondition on the stack, cursor or memory contents. -/
def Plain (store : Wasm.Store Host) : Prop :=
  ∀ n, store.host.failure? ≠ some (.runtime (.target (.memory (.addressSpaceExhausted n))))

def PlainResult : Wasm.HostResult Host → Prop
  | .Return _ store | .Trap store _ | .Throw store _ _ => Plain store

def PlainInvoke (hf : Wasm.HostFn Host) : Prop :=
  ∀ store args, PlainResult (hf.invoke store args)

private theorem ordinary {α : Type} {x : Except ConcreteError α}
    {err : ConcreteError} (ok : Safe x) (result : x = .error err)
    (store : Wasm.Store Host) :
    PlainResult (trap store (.runtime err.toTrap)) := by
  intro n eq
  cases err <;> cases eq
  exact ok n result

theorem objectProj_safe (index : Nat) : PlainInvoke (objectProjFn index) := by
  intro store args
  change PlainResult (objectProjStep index store args)
  unfold objectProjStep
  dsimp only
  split
  · split
    · intro n eq; cases eq
    · exact ordinary (field _ _ _) (by assumption) _
  all_goals intro n eq; cases eq

theorem usizeProj_safe (index : Nat) : PlainInvoke (usizeProjFn index) := by
  intro store args
  change PlainResult (usizeProjStep index store args)
  unfold usizeProjStep
  dsimp only
  split
  · split
    · intro n eq; cases eq
    · exact ordinary (usize _ _ _) (by assumption) _
  all_goals intro n eq; cases eq

theorem isShared_safe : PlainInvoke isSharedFn := by
  intro store args
  change PlainResult (isSharedStep store args)
  unfold isSharedStep
  dsimp only
  split
  · split
    · intro n eq; cases eq
    · exact ordinary (shared _ _) (by assumption) _
  all_goals intro n eq; cases eq

theorem unbox_safe (kind : BoxedScalarKind) : PlainInvoke (unboxFn kind) := by
  intro store args
  change PlainResult (unboxStep kind store args)
  unfold unboxStep
  dsimp only
  split
  · split
    · intro n eq; cases eq
    · exact ordinary (unbox _ _ _) (by assumption) _
  all_goals intro n eq; cases eq

theorem scalarProj_safe (width offset : Nat) (kind : AbiKind) :
    PlainInvoke (scalarProjFn width offset kind) := by
  intro store args
  change PlainResult (scalarProjStep width offset kind store args)
  unfold scalarProjStep
  dsimp only
  repeat' first
    | split
    | (intro _ eq; cases eq)
    | exact ordinary (scalar8 _ _ _ _) (by assumption) _
    | exact ordinary (scalar16 _ _ _ _) (by assumption) _
    | exact ordinary (scalar32 _ _ _ _) (by assumption) _
    | exact ordinary (scalar64 _ _ _ _) (by assumption) _


end FirTalos.HostedSteps.ReadSafety

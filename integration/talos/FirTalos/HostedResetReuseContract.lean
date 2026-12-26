import Batteries.Tactic.OpenPrivate
import FirTalos.HostedResetReuseExec
import FirTalos.HostedReadFaults
import FirTalos.HostedReadControl

/-!
# Hosted Reset/Reuse, Constructor Updates, & `isShared` Branching `MeetsContract`

Proves:
1. Target-side resource safety and genuine `ValidCut` construction for every
   `ResetReuseBody` (`ResetReuseBody.ends_or_validCut`), independent of source
   safety (covering Tier 1 `Accepted` programs even when a legal input faults on
   a malformed shape).
2. Universally quantified **`ResetReuseProgram.meetsContract`** for any Tier 1
   `Accepted` regular entry with closed returns (`ClosedReturn`), ordinary trap
   policy, and static allocation budget fitting in the 4 GiB Wasm32 address
   space headroom (`heapBase + floorBytes + b ≤ wordModulus`).
3. Universally quantified **`ResetReuseProgram.meetsContract_of_checkOwnership`**
   for any strictly ownership-checked (`Spec.checkOwnership .bits32 mod entry = .ok ()`)
   regular entry, requiring no external `ClosedReturn`, `OrdinaryTraps`, or
   static budget bound.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program Elided.lower from FirTalos.HostedContinuation
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private Push scalar_shape from FirTalos.HostedConstants
open private load_constructor from FirTalos.HostedConstructors
open private split_read from FirTalos.HostedReads
open private no_fields from FirTalos.HostedInline
open private validator_bind_ok from FirTalos.HostedReadResolver
open private hostedLookupExport_source_fields from FirTalos.HostedBackend
open private validationContext_localKind?_eq_findLocalKind? from Fir.Compiler.Coverage
open private source_inc_step' source_dec_step from FirTalos.HostedDecrement
open private source_oset_step source_uset_step source_sset_step source_setTag_step
  source_del_step from FirTalos.HostedUpdateSteps
open private PersistentPreserved genuineCaches_of_persistentPreserved spec_stopped
  step_ret_nil_stops step_return_next return_progress literal_progress_rt enum_source_rt
  refCtor_progress read_progress_rt inc_progress dec_progress skip_progress_rt
  from FirTalos.HostedBalancedRC
open private compileJump_prefix_simple resetReuseAlts_mem
  oset_progress uset_progress sset_progress setTag_progress del_progress
  cases_progress jmp_progress
  from FirTalos.HostedResetReuseExec

/-! ## Section 1: Concrete host budget safety (`HostBudgetSafe`) -/

/-- A concrete host function is budget-safe for `delta` bytes when:
- every successful `.Return` clears `failure?` and increases `heapCursor` by at
  most `delta` bytes; and
- an allocation exhaustion implies `heapCursor + delta > wordModulus`; and
- an external host exhaustion is impossible. -/
def HostBudgetSafe (hf : Wasm.HostFn Host) (delta : Nat) : Prop :=
  ∀ store args,
    match hf.invoke store args with
    | .Return _ last =>
        last.host.failure? = none ∧
        last.host.runtime.heap.heapCursor ≤ store.host.runtime.heap.heapCursor + delta
    | .Trap last _ =>
        ∀ fault : CapacityFault,
          last.host.failure? = some (.runtime fault.error.toTrap) →
          match fault with
          | .allocation _ => wordModulus < store.host.runtime.heap.heapCursor + delta
          | .external _ => False
    | .Throw _ _ _ => True

private def NoExhMem {α : Type} (x : Except MemoryError α) : Prop :=
  ∀ n, x ≠ .error (.addressSpaceExhausted n)

private def capacityFaultOfIndex : Nat ⊕ ExhaustionWitness → CapacityFault
  | .inl n => .allocation n
  | .inr witness => .external witness

private def NoExhErr {α : Type} (x : Except ConcreteError α) : Prop :=
  ∀ index, x ≠ .error (capacityFaultOfIndex index).error

private def NoExternalExh {α : Type} (x : Except ConcreteError α) : Prop :=
  ∀ witness, x ≠ .error (.hostExhausted witness)

private theorem noExh_pure {ι ε α : Type} {bad : ι → ε} (a : α) :
    ∀ i, (pure a : Except ε α) ≠ .error (bad i) := by
  intro _ h; cases h

private theorem noExh_bind {ι ε α β : Type} {bad : ι → ε}
    {x : Except ε α} {f : α → Except ε β}
    (hx : ∀ i, x ≠ .error (bad i)) (hf : ∀ y i, f y ≠ .error (bad i)) :
    ∀ i, (x >>= f) ≠ .error (bad i) := by
  cases x with
  | ok y => exact hf y
  | error e => intro i h; cases h; exact hx i rfl

private theorem noExternalExh_pure {α : Type} (a : α) :
    NoExternalExh (pure a : Except ConcreteError α) := by
  intro _ h; cases h

private theorem noExternalExh_bind {α β : Type}
    {x : Except ConcreteError α} {f : α → Except ConcreteError β}
    (hx : NoExternalExh x) (hf : ∀ y, NoExternalExh (f y)) :
    NoExternalExh (x >>= f) := by
  cases x with
  | ok y => exact hf y
  | error e => intro w h; cases h; exact hx w rfl

private theorem noExternalExh_error {α : Type} {err : ConcreteError}
    (h : ∀ witness, err ≠ .hostExhausted witness) :
    NoExternalExh (Except.error err : Except ConcreteError α) := by
  intro witness heq
  exact h witness (Except.error.inj heq)

private theorem noExternalExh_liftMemory {α : Type} {x : Except MemoryError α} :
    NoExternalExh (liftMemory x) := by
  intro witness h
  cases x with
  | ok _ => cases h
  | error e => cases e <;> simp [liftMemory, ConcreteError.ofMemory] at h

private theorem noExh_liftMemory {α : Type} {x : Except MemoryError α}
    (hx : NoExhMem x) : NoExhErr (liftMemory x) := by
  intro fault h
  cases x with
  | ok _ => cases h
  | error e =>
      cases fault with
      | inl n =>
          cases e with
          | addressSpaceExhausted requestedEnd =>
              have same : requestedEnd = n := by
                simpa [liftMemory, ConcreteError.ofMemory, capacityFaultOfIndex, CapacityFault.error] using h
              subst requestedEnd
              exact hx n rfl
          | _ => simp [liftMemory, ConcreteError.ofMemory, capacityFaultOfIndex, CapacityFault.error] at h
      | inr witness =>
          cases e <;> simp [liftMemory, ConcreteError.ofMemory, capacityFaultOfIndex, CapacityFault.error] at h

private theorem noExh_writeByte (m : LinearMemory) (a : Nat) (v : UInt8) :
    NoExhMem (m.writeByte a v) := by
  unfold LinearMemory.writeByte; split <;> intro _ h <;> cases h

private theorem noExh_writeUInt16 (m : LinearMemory) (a : Nat) (v : UInt16) :
    NoExhMem (m.writeUInt16 a v) := by
  unfold LinearMemory.writeUInt16
  exact noExh_bind (noExh_writeByte _ _ _) fun _ => noExh_writeByte _ _ _

private theorem noExh_writeUInt32 (m : LinearMemory) (a : Nat) (v : UInt32) :
    NoExhMem (m.writeUInt32 a v) := by
  unfold LinearMemory.writeUInt32
  repeat' first | exact noExh_writeByte _ _ _ | refine noExh_bind ?_ (fun _ => ?_)

private theorem noExh_writeUInt32s (m : LinearMemory) (a : Nat) (vs : List UInt32) :
    NoExhMem (m.writeUInt32s a vs) := by
  induction vs generalizing m a with
  | nil => exact noExh_pure _
  | cons v vs ih =>
      unfold LinearMemory.writeUInt32s
      exact noExh_bind (noExh_writeUInt32 _ _ _) fun _ => ih _ _

private theorem noExh_writeUInt64 (m : LinearMemory) (a : Nat) (v : UInt64) :
    NoExhMem (m.writeUInt64 a v) := by
  unfold LinearMemory.writeUInt64
  exact noExh_bind (noExh_writeUInt32 _ _ _) fun _ => noExh_writeUInt32 _ _ _

private theorem noExh_writeWord32 (m : LinearMemory) (a : Nat) (v : Word32) :
    NoExhMem (m.writeWord32 a v) :=
  noExh_writeUInt32 _ _ _

private theorem noExh_writeHeader (m : LinearMemory) (w : Word32) (h : Header) :
    NoExhMem (h.write m w) :=
  noExh_writeUInt32s _ _ _

private theorem noExh_readByte (m : LinearMemory) (a : Nat) :
    NoExhMem (m.readByte a) := by
  unfold LinearMemory.readByte; split <;> intro _ h <;> cases h

private theorem noExh_readUInt32 (m : LinearMemory) (a : Nat) :
    NoExhMem (m.readUInt32 a) := by
  unfold LinearMemory.readUInt32
  repeat' first | exact noExh_readByte _ _ | refine noExh_bind ?_ (fun _ => ?_) | exact noExh_pure _

private theorem noExh_readUInt64 (m : LinearMemory) (a : Nat) :
    NoExhMem (m.readUInt64 a) := by
  unfold LinearMemory.readUInt64
  exact noExh_bind (noExh_readUInt32 _ _) fun _ =>
    noExh_bind (noExh_readUInt32 _ _) fun _ => noExh_pure _

private theorem noExh_readWord32 (m : LinearMemory) (a : Nat) :
    NoExhMem (m.readWord32 a) := by
  unfold LinearMemory.readWord32
  refine noExh_bind (noExh_readUInt32 _ _) fun v => ?_
  have bound : v.toNat < wordModulus := v.toNat_lt
  simp only [Word32.ofNat?, bound, ↓reduceDIte]
  exact noExh_pure _

private theorem noExh_readClosureCapture (m : LinearMemory) (a : Nat) (k : AbiKind) :
    NoExhMem (m.readClosureCapture a k) := by
  unfold LinearMemory.readClosureCapture
  cases k.valueType with
  | i32 =>
      refine noExh_bind (noExh_readWord32 _ _) fun _ =>
        noExh_bind (noExh_readUInt32 _ _) fun _ => ?_
      split <;> first | exact noExh_pure _ | (intro _ h; cases h)
  | i64 => exact noExh_bind (noExh_readUInt64 _ _) fun _ => noExh_pure _
  | f32 =>
      refine noExh_bind (noExh_readUInt32 _ _) fun _ =>
        noExh_bind (noExh_readUInt32 _ _) fun _ => ?_
      split <;> first | exact noExh_pure _ | (intro _ h; cases h)
  | f64 => exact noExh_bind (noExh_readUInt64 _ _) fun _ => noExh_pure _

private theorem noExh_readHeader (m : LinearMemory) (w : Word32) :
    NoExhMem (Header.read m w) := by
  unfold Header.read
  repeat' first | exact noExh_readUInt32 _ _ | refine noExh_bind ?_ (fun _ => ?_) | split | (intro _ h; cases h) | exact noExh_pure _

private theorem noExh_readLiveHeader (s : MemoryState) (w : Word32) :
    NoExhMem (s.readLiveHeader w) := by
  unfold MemoryState.readLiveHeader
  repeat' first | exact noExh_readHeader _ _ | refine noExh_bind ?_ (fun _ => ?_) | dsimp only | split | (intro _ h; cases h) | exact noExh_pure _

private theorem noExh_readCtorHeader (s : MemoryState) (w : Word32) :
    NoExhErr (readConstructorHeader s w) := by
  unfold readConstructorHeader
  repeat' first | apply noExh_liftMemory | exact noExh_readLiveHeader _ _ | refine noExh_bind ?_ (fun _ => ?_) | dsimp only | split | (intro i h; cases i <;> cases h) | exact noExh_pure _

private theorem noExh_readTag (s : MemoryState) (w : Word32) :
    NoExhErr (readTag s w) := by
  unfold readTag
  repeat' first | exact noExh_liftMemory (noExh_readLiveHeader _ _) | exact noExh_liftMemory (noExh_readUInt64 _ _) | refine noExh_bind ?_ (fun _ => ?_) | split | (intro i h; cases i <;> cases h) | exact noExh_pure _

private theorem noExh_readObjectField (s : MemoryState) (w : Word32) (i : Nat) :
    NoExhErr (readObjectField s w i) := by
  unfold readObjectField
  repeat' first | exact noExh_readCtorHeader _ _ | exact noExh_liftMemory (noExh_readWord32 _ _) | refine noExh_bind ?_ (fun _ => ?_) | dsimp only | split | (intro i h; cases i <;> cases h) | exact noExh_pure _

private theorem noExh_scalarFieldAddress (w : Word32) (h : Header) (slot off width : Nat) :
    NoExhErr (scalarFieldAddress w h slot off width) := by
  unfold scalarFieldAddress
  repeat' first | refine noExh_bind ?_ (fun _ => ?_) | dsimp only | split | (intro i h; cases i <;> cases h) | exact noExh_pure _

private theorem noExh_uint32Field (field : String) (v : Nat) :
    NoExhErr (uint32Field field v) := by
  unfold uint32Field
  split
  · exact noExh_pure _
  · intro i h
    cases i <;> simp [capacityFaultOfIndex, CapacityFault.error] at h

private theorem noExternalExh_uint32Field (field : String) (v : Nat) :
    NoExternalExh (uint32Field field v) := by
  unfold uint32Field
  split
  · exact noExternalExh_pure _
  · exact noExternalExh_error (by intro witness; simp)

private theorem noExternalExh_encodeTagged (state : MemoryState) (payload : UInt64) :
    NoExternalExh (encodeTagged state payload) := by
  unfold encodeTagged
  split
  · exact noExternalExh_pure _
  · exact noExternalExh_error (by intro witness; simp)

private theorem noExternalExh_allocateConstructor (state : MemoryState)
    (info : LCNF.CtorInfo) (fields : Array Word32) :
    NoExternalExh (allocateConstructor state info fields) := by
  unfold allocateConstructor
  repeat' first
    | refine noExternalExh_bind ?_ (fun _ => ?_)
    | exact noExternalExh_uint32Field _ _
    | exact noExternalExh_encodeTagged _ _
    | exact noExternalExh_liftMemory
    | exact noExternalExh_pure _
    | exact noExternalExh_error (by intro witness; simp)
    | dsimp only
    | split

private theorem noExh_listOfFnM {α : Type} {n : Nat} {f : Fin n → Except ConcreteError α}
    (hf : ∀ i, NoExhErr (f i)) : NoExhErr (List.ofFnM f) := by
  induction n with
  | zero => rw [List.ofFnM_zero]; exact noExh_pure _
  | succ k ih =>
      rw [List.ofFnM_succ]
      exact noExh_bind (hf 0) fun _ =>
        noExh_bind (ih (fun i => hf i.succ)) fun _ => noExh_pure _

private theorem noExh_readClosureOwned (s : MemoryState) (w : Word32) (idx : Nat) (ks : List AbiKind) :
    NoExhErr (readClosureOwnedReferences s w idx ks) := by
  induction ks generalizing idx with
  | nil => exact noExh_pure _
  | cons k ks ih =>
      unfold readClosureOwnedReferences
      split
      · refine noExh_bind (noExh_liftMemory (noExh_readClosureCapture _ _ _)) fun lane => ?_
        cases lane with
        | word32 _ => exact noExh_bind (ih _) fun _ => noExh_pure _
        | word64 _ | float32Bits _ | float64Bits _ => intro i h; cases i <;> cases h
      · exact ih _

private theorem noExh_readResidentArrayOwned (s : MemoryState) (w : Word32) (h : Header) :
    NoExhErr (readResidentArrayOwnedReferences s w h) := by
  unfold readResidentArrayOwnedReferences
  by_cases hc : (h.kind == .opaque && h.aux0 == residentArrayMarker &&
      h.aux3 == 0 && h.aux1.toNat ≤ h.aux2.toNat &&
      h.allocationBytes.toNat == residentArrayAllocationBytes h.aux2.toNat) = true
  · simp only [hc, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    exact noExh_listOfFnM fun _ => noExh_liftMemory (noExh_readWord32 _ _)
  · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    intro i eq; cases i <;> cases eq

private theorem noExh_readOwnedReferences (s : MemoryState) (w : Word32) (h : Header)
    (descs : ClosureDescriptorTable) : NoExhErr (readOwnedReferences s w h descs) := by
  unfold readOwnedReferences
  cases h.kind with
  | constructor => exact noExh_listOfFnM fun _ => noExh_readObjectField _ _ _
  | closure =>
      cases hL : descs.lookup? h.aux3 with
      | none => simp [hL, throw, throwThe, MonadExceptOf.throw]; intro i eq; cases i <;> cases eq
      | some ks =>
          simp only [hL]
          by_cases hc : (ks.size == h.aux2.toNat) = true
          · simp only [hc, ↓reduceIte, bind, Except.bind, pure, Except.pure]
            exact noExh_readClosureOwned _ _ _ _
          · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
            intro i eq; cases i <;> cases eq
  | «opaque» =>
      by_cases hM : (h.aux0 == residentArrayMarker) = true
      · simp only [hM, ↓reduceIte]; exact noExh_readResidentArrayOwned _ _ _
      · simp only [hM, ↓reduceIte]; exact noExh_pure _
  | freed => intro i eq; cases i <;> cases eq
  | boxed | string | natural | integer | byteArray => exact noExh_pure _

private theorem noExh_writeObjectFields (m : LinearMemory) (base idx : Nat) (fs : List Word32) :
    NoExhMem (writeObjectFields m base idx fs) := by
  induction fs generalizing m idx with
  | nil => exact noExh_pure _
  | cons f fs ih =>
      unfold writeObjectFields
      exact noExh_bind (noExh_writeWord32 _ _ _) fun _ => ih _ _

private theorem writeLiveHeader_safe (s : MemoryState) (w : Word32) (h : Header) :
    NoExhErr (writeLiveHeader s w h) ∧
    ∀ s', writeLiveHeader s w h = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold writeLiveHeader
  constructor
  · exact noExh_bind (noExh_liftMemory (noExh_writeHeader _ _ _)) fun _ => noExh_pure _
  · intro s' ok
    cases hW : liftMemory (h.write s.memory w) with
    | error _ => simp [hW, bind, Except.bind] at ok
    | ok mem =>
        simp only [hW, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
        subst ok; rfl

private theorem incrementReference_safe (s : MemoryState) (w : Word32) (amt : Nat) (chk : Bool) :
    NoExhErr (incrementReference s w amt chk) ∧
    ∀ s', incrementReference s w amt chk = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold incrementReference
  cases w.classify with
  | immediate | sentinel =>
      cases chk with
      | true => exact ⟨noExh_pure _, fun s' h => by cases h; rfl⟩
      | false => exact ⟨(fun i h => by cases i <;> cases h), (fun _ h => by cases h)⟩
  | invalid => exact ⟨(fun i h => by cases i <;> cases h), (fun _ h => by cases h)⟩
  | heap =>
      constructor
      · refine noExh_bind (noExh_liftMemory (noExh_readLiveHeader _ _)) fun hdr => ?_
        split
        · cases chk with
          | true => exact noExh_pure _
          | false => intro i h; cases i <;> cases h
        · split
          · exact noExh_pure _
          · split <;> exact (writeLiveHeader_safe _ _ _).1
      · intro s' ok
        cases hR : liftMemory (s.readLiveHeader w) with
        | error _ => simp [hR, bind, Except.bind] at ok
        | ok hdr =>
            simp only [hR, bind, Except.bind] at ok
            split at ok
            · cases chk with
              | true => cases ok; rfl
              | false => simp [throw, throwThe, MonadExceptOf.throw] at ok
            · split at ok
              · cases ok; rfl
              · split at ok <;> exact (writeLiveHeader_safe _ _ _).2 _ ok

private theorem decrementReferenceOnceFuel_safe (fuel : Nat) (s : MemoryState) (w : Word32)
    (chk : Bool) (descs : ClosureDescriptorTable) :
    NoExhErr (decrementReferenceOnceFuel fuel s w chk descs) ∧
    ∀ s', decrementReferenceOnceFuel fuel s w chk descs = .ok s' →
      s'.heapCursor = s.heapCursor := by
  induction fuel generalizing s w chk with
  | zero =>
      unfold decrementReferenceOnceFuel
      cases w.classify with
      | immediate | sentinel =>
          cases chk with
          | true => exact ⟨noExh_pure _, fun s' h => by cases h; rfl⟩
          | false => exact ⟨(fun i h => by cases i <;> cases h), (fun _ h => by cases h)⟩
      | invalid => exact ⟨(fun i h => by cases i <;> cases h), (fun _ h => by cases h)⟩
      | heap =>
          constructor
          · refine noExh_bind (noExh_liftMemory (noExh_readLiveHeader _ _)) fun _ => ?_
            split
            · cases chk with
              | true => exact noExh_pure _
              | false => intro i h; cases i <;> cases h
            · intro i h; cases i <;> cases h
          · intro s' ok
            cases hR : liftMemory (s.readLiveHeader w) with
            | error _ => simp [hR, bind, Except.bind] at ok
            | ok hdr =>
                simp only [hR, bind, Except.bind] at ok
                split at ok
                · cases chk with
                  | true => cases ok; rfl
                  | false => simp [throw, throwThe, MonadExceptOf.throw] at ok
                · simp [throw, throwThe, MonadExceptOf.throw] at ok
  | succ fuel ih =>
      unfold decrementReferenceOnceFuel
      cases w.classify with
      | immediate | sentinel =>
          cases chk with
          | true => exact ⟨noExh_pure _, fun s' h => by cases h; rfl⟩
          | false => exact ⟨(fun i h => by cases i <;> cases h), (fun _ h => by cases h)⟩
      | invalid => exact ⟨(fun i h => by cases i <;> cases h), (fun _ h => by cases h)⟩
      | heap =>
          have hFold : ∀ (xs : List Word32) (s0 : MemoryState),
              NoExhErr (xs.foldlM (fun st child => decrementReferenceOnceFuel fuel st child true descs) s0) ∧
              ∀ s1, xs.foldlM (fun st child => decrementReferenceOnceFuel fuel st child true descs) s0 = .ok s1 →
                s1.heapCursor = s0.heapCursor := by
            intro xs
            induction xs with
            | nil => intro s0; exact ⟨noExh_pure _, fun s1 h => by cases h; rfl⟩
            | cons c cs ihL =>
                intro s0
                simp only [List.foldlM_cons]
                constructor
                · exact noExh_bind (ih s0 c true).1 fun sMid => (ihL sMid).1
                · intro s1 ok
                  cases hStep : decrementReferenceOnceFuel fuel s0 c true descs with
                  | error _ => simp [hStep, bind, Except.bind] at ok
                  | ok sMid =>
                      simp only [hStep, bind, Except.bind] at ok
                      exact ((ihL sMid).2 s1 ok).trans ((ih s0 c true).2 sMid hStep)
          constructor
          · refine noExh_bind (noExh_liftMemory (noExh_readLiveHeader _ _)) fun hdr => ?_
            split
            · cases chk with
              | true => exact noExh_pure _
              | false => intro i h; cases i <;> cases h
            · split
              · exact noExh_pure _
              · split
                · intro i h; cases i <;> cases h
                · split
                  · exact (writeLiveHeader_safe _ _ _).1
                  · exact noExh_bind (noExh_readOwnedReferences _ _ _ _) fun owned =>
                      noExh_bind (writeLiveHeader_safe _ _ _).1 fun sMid => (hFold owned sMid).1
          · intro s' ok
            cases hR : liftMemory (s.readLiveHeader w) with
            | error _ => simp [hR, bind, Except.bind] at ok
            | ok hdr =>
                simp only [hR, bind, Except.bind] at ok
                split at ok
                · cases chk with
                  | true => cases ok; rfl
                  | false => simp [throw, throwThe, MonadExceptOf.throw] at ok
                · split at ok
                  · cases ok; rfl
                  · split at ok
                    · simp [throw, throwThe, MonadExceptOf.throw] at ok
                    · split at ok
                      · exact (writeLiveHeader_safe _ _ _).2 _ ok
                      · cases hO : readOwnedReferences s w hdr descs with
                        | error _ => simp [hO, bind, Except.bind] at ok
                        | ok owned =>
                            simp only [hO, bind, Except.bind] at ok
                            cases hW : writeLiveHeader s w hdr.forRelease with
                            | error _ => simp [hW, bind, Except.bind] at ok
                            | ok sMid =>
                                simp only [hW, bind, Except.bind] at ok
                                exact ((hFold owned sMid).2 s' ok).trans
                                  ((writeLiveHeader_safe _ _ _).2 sMid hW)

private theorem decrementReference_safe (s : MemoryState) (w : Word32) (amt : Nat)
    (chk : Bool) (descs : ClosureDescriptorTable) :
    NoExhErr (decrementReference s w amt chk descs) ∧
    ∀ s', decrementReference s w amt chk descs = .ok s' →
      s'.heapCursor = s.heapCursor := by
  unfold decrementReference
  generalize List.replicate amt w = xs
  induction xs generalizing s with
  | nil => exact ⟨noExh_pure _, fun s' h => by cases h; rfl⟩
  | cons x xs ih =>
      simp only [List.foldlM_cons]
      constructor
      · exact noExh_bind (decrementReferenceOnceFuel_safe _ _ _ _ _).1 fun sMid => (ih sMid).1
      · intro s' ok
        cases hStep : decrementReferenceOnce s x chk descs with
        | error _ => simp [hStep, bind, Except.bind] at ok
        | ok sMid =>
            simp only [hStep, bind, Except.bind] at ok
            exact ((ih sMid).2 s' ok).trans
              ((decrementReferenceOnceFuel_safe _ _ _ _ _).2 sMid hStep)

private theorem deleteObject_safe (s : MemoryState) (w : Word32) :
    NoExhErr (deleteObject s w) ∧
    ∀ s', deleteObject s w = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold deleteObject
  by_cases hz : (w == Word32.zero) = true
  · simp only [hz, ↓reduceIte]
    exact ⟨noExh_pure _, fun s' h => by cases h; rfl⟩
  · simp only [hz, ↓reduceIte]
    by_cases hcl : w.classify = .heap
    · simp only [hcl, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      constructor
      · refine noExh_bind (noExh_liftMemory (noExh_readLiveHeader _ _)) fun hdr => ?_
        cases hdr.isPromotedTag with
        | true => intro i h; cases i <;> cases h
        | false => exact (writeLiveHeader_safe _ _ _).1
      · intro s' ok
        cases hR : liftMemory (s.readLiveHeader w) with
        | error _ => simp [hR, bind, Except.bind] at ok
        | ok hdr =>
            simp only [hR, bind, Except.bind] at ok
            cases hP : hdr.isPromotedTag with
            | true => simp [hP, throw, throwThe, MonadExceptOf.throw] at ok
            | false =>
                simp only [hP, Bool.false_eq_true, ↓reduceIte] at ok
                exact (writeLiveHeader_safe _ _ _).2 s' ok
    · simp only [hcl, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      exact ⟨(fun i h => by cases i <;> cases h), (fun _ h => by cases h)⟩

private theorem writeTag_safe (s : MemoryState) (w : Word32) (tag : Nat) :
    NoExhErr (writeTag s w tag) ∧
    ∀ s', writeTag s w tag = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold writeTag
  constructor
  · exact noExh_bind (noExh_readCtorHeader _ _) fun _ =>
      noExh_bind (noExh_uint32Field _ _) fun _ =>
        noExh_bind (noExh_liftMemory (noExh_writeHeader _ _ _)) fun _ => noExh_pure _
  · intro s' ok
    cases hR : readConstructorHeader s w with
    | error _ => simp [hR, bind, Except.bind] at ok
    | ok hdr =>
        simp only [hR, bind, Except.bind] at ok
        cases hU : uint32Field "constructor tag" tag with
        | error _ => simp [hU, bind, Except.bind] at ok
        | ok enc =>
            simp only [hU, bind, Except.bind] at ok
            cases hW : liftMemory ({ hdr with aux0 := enc }.write s.memory w) with
            | error _ => simp [hW, bind, Except.bind] at ok
            | ok mem =>
                simp only [hW, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
                subst ok; rfl

private theorem writeObjectField_safe (s : MemoryState) (w : Word32) (i : Nat) (f : Word32) :
    NoExhErr (writeObjectField s w i f) ∧
    ∀ s', writeObjectField s w i f = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold writeObjectField
  constructor
  · exact noExh_bind (noExh_readObjectField _ _ _) fun _ =>
      noExh_bind (noExh_liftMemory (noExh_writeWord32 _ _ _)) fun _ => noExh_pure _
  · intro s' ok
    cases hR : readObjectField s w i with
    | error _ => simp [hR, bind, Except.bind] at ok
    | ok _ =>
        simp only [hR, bind, Except.bind] at ok
        cases hW : liftMemory (s.memory.writeWord32 (objectFieldAddress w.value i) f) with
        | error _ => simp [hW, bind, Except.bind] at ok
        | ok mem =>
            simp only [hW, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
            subst ok; rfl

private theorem writeUSizeField_safe (s : MemoryState) (w : Word32) (i : Nat) (v : UInt32) :
    NoExhErr (writeUSizeField s w i v) ∧
    ∀ s', writeUSizeField s w i v = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold writeUSizeField
  constructor
  · refine noExh_bind (noExh_readCtorHeader _ _) fun hdr => ?_
    by_cases hLt : i < hdr.aux2.toNat
    · simp only [hLt, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact noExh_bind (noExh_liftMemory (noExh_writeUInt32 _ _ _)) fun _ => noExh_pure _
    · simp only [hLt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      intro i h; cases i <;> cases h
  · intro s' ok
    cases hR : readConstructorHeader s w with
    | error _ => simp [hR, bind, Except.bind] at ok
    | ok hdr =>
        simp only [hR, bind, Except.bind] at ok
        by_cases hLt : i < hdr.aux2.toNat
        · simp only [hLt, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok
          cases hW : liftMemory (s.memory.writeUInt32
              (w.value + headerBytes + target.semanticSlotBytes * (hdr.aux1.toNat + i)) v) with
          | error _ => simp [hW] at ok
          | ok mem =>
              simp only [hW, Except.ok.injEq] at ok
              subst ok; rfl
        · simp [hLt, throw, throwThe, MonadExceptOf.throw] at ok

private theorem writeUSizeSlot_safe (s : MemoryState) (w : Word32) (slot : Nat) (v : UInt32) :
    NoExhErr (writeUSizeSlot s w slot v) ∧
    ∀ s', writeUSizeSlot s w slot v = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold writeUSizeSlot
  constructor
  · refine noExh_bind (noExh_readCtorHeader _ _) fun hdr => ?_
    by_cases hIn : hdr.aux1.toNat ≤ slot ∧ slot < hdr.aux1.toNat + hdr.aux2.toNat
    · simp only [hIn.1, hIn.2, decide_true, Bool.and_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact (writeUSizeField_safe _ _ _ _).1
    · have hFalse : (decide (hdr.aux1.toNat ≤ slot) && decide (slot < hdr.aux1.toNat + hdr.aux2.toNat)) = false := by
        cases h1 : decide (hdr.aux1.toNat ≤ slot) <;> cases h2 : decide (slot < hdr.aux1.toNat + hdr.aux2.toNat)
        all_goals first | rfl | (exfalso; exact hIn ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      intro i h; cases i <;> cases h
  · intro s' ok
    cases hR : readConstructorHeader s w with
    | error _ => simp [hR, bind, Except.bind] at ok
    | ok hdr =>
        simp only [hR, bind, Except.bind] at ok
        by_cases hIn : hdr.aux1.toNat ≤ slot ∧ slot < hdr.aux1.toNat + hdr.aux2.toNat
        · simp only [hIn.1, hIn.2, decide_true, Bool.and_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok
          exact (writeUSizeField_safe _ _ _ _).2 s' ok
        · have hFalse : (decide (hdr.aux1.toNat ≤ slot) && decide (slot < hdr.aux1.toNat + hdr.aux2.toNat)) = false := by
            cases h1 : decide (hdr.aux1.toNat ≤ slot) <;> cases h2 : decide (slot < hdr.aux1.toNat + hdr.aux2.toNat)
            all_goals first | rfl | (exfalso; exact hIn ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
          simp [hFalse, throw, throwThe, MonadExceptOf.throw] at ok

private theorem writeScalar8_safe (s : MemoryState) (w : Word32) (slot off : Nat) (v : UInt8) :
    NoExhErr (writeScalarUInt8Field s w slot off v) ∧
    ∀ s', writeScalarUInt8Field s w slot off v = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold writeScalarUInt8Field
  constructor
  · exact noExh_bind (noExh_readCtorHeader _ _) fun _ =>
      noExh_bind (noExh_scalarFieldAddress _ _ _ _ _) fun _ =>
        noExh_bind (noExh_liftMemory (noExh_writeByte _ _ _)) fun _ => noExh_pure _
  · intro s' ok
    cases hR : readConstructorHeader s w with
    | error _ => simp [hR, bind, Except.bind] at ok
    | ok hdr =>
        simp only [hR, bind, Except.bind] at ok
        cases hA : scalarFieldAddress w hdr slot off 1 with
        | error _ => simp [hA, bind, Except.bind] at ok
        | ok addr =>
            simp only [hA, bind, Except.bind] at ok
            cases hW : liftMemory (s.memory.writeByte addr v) with
            | error _ => simp [hW, bind, Except.bind] at ok
            | ok mem =>
                simp only [hW, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
                subst ok; rfl

private theorem writeScalar16_safe (s : MemoryState) (w : Word32) (slot off : Nat) (v : UInt16) :
    NoExhErr (writeScalarUInt16Field s w slot off v) ∧
    ∀ s', writeScalarUInt16Field s w slot off v = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold writeScalarUInt16Field
  constructor
  · exact noExh_bind (noExh_readCtorHeader _ _) fun _ =>
      noExh_bind (noExh_scalarFieldAddress _ _ _ _ _) fun _ =>
        noExh_bind (noExh_liftMemory (noExh_writeUInt16 _ _ _)) fun _ => noExh_pure _
  · intro s' ok
    cases hR : readConstructorHeader s w with
    | error _ => simp [hR, bind, Except.bind] at ok
    | ok hdr =>
        simp only [hR, bind, Except.bind] at ok
        cases hA : scalarFieldAddress w hdr slot off 2 with
        | error _ => simp [hA, bind, Except.bind] at ok
        | ok addr =>
            simp only [hA, bind, Except.bind] at ok
            cases hW : liftMemory (s.memory.writeUInt16 addr v) with
            | error _ => simp [hW, bind, Except.bind] at ok
            | ok mem =>
                simp only [hW, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
                subst ok; rfl

private theorem writeScalar32_safe (s : MemoryState) (w : Word32) (slot off : Nat) (v : UInt32) :
    NoExhErr (writeScalarUInt32Field s w slot off v) ∧
    ∀ s', writeScalarUInt32Field s w slot off v = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold writeScalarUInt32Field
  constructor
  · exact noExh_bind (noExh_readCtorHeader _ _) fun _ =>
      noExh_bind (noExh_scalarFieldAddress _ _ _ _ _) fun _ =>
        noExh_bind (noExh_liftMemory (noExh_writeUInt32 _ _ _)) fun _ => noExh_pure _
  · intro s' ok
    cases hR : readConstructorHeader s w with
    | error _ => simp [hR, bind, Except.bind] at ok
    | ok hdr =>
        simp only [hR, bind, Except.bind] at ok
        cases hA : scalarFieldAddress w hdr slot off 4 with
        | error _ => simp [hA, bind, Except.bind] at ok
        | ok addr =>
            simp only [hA, bind, Except.bind] at ok
            cases hW : liftMemory (s.memory.writeUInt32 addr v) with
            | error _ => simp [hW, bind, Except.bind] at ok
            | ok mem =>
                simp only [hW, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
                subst ok; rfl

private theorem writeScalar64_safe (s : MemoryState) (w : Word32) (slot off : Nat) (v : UInt64) :
    NoExhErr (writeScalarUInt64Field s w slot off v) ∧
    ∀ s', writeScalarUInt64Field s w slot off v = .ok s' → s'.heapCursor = s.heapCursor := by
  unfold writeScalarUInt64Field
  constructor
  · exact noExh_bind (noExh_readCtorHeader _ _) fun _ =>
      noExh_bind (noExh_scalarFieldAddress _ _ _ _ _) fun _ =>
        noExh_bind (noExh_liftMemory (noExh_writeUInt64 _ _ _)) fun _ => noExh_pure _
  · intro s' ok
    cases hR : readConstructorHeader s w with
    | error _ => simp [hR, bind, Except.bind] at ok
    | ok hdr =>
        simp only [hR, bind, Except.bind] at ok
        cases hA : scalarFieldAddress w hdr slot off 8 with
        | error _ => simp [hA, bind, Except.bind] at ok
        | ok addr =>
            simp only [hA, bind, Except.bind] at ok
            cases hW : liftMemory (s.memory.writeUInt64 addr v) with
            | error _ => simp [hW, bind, Except.bind] at ok
            | ok mem =>
                simp only [hW, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ok
                subst ok; rfl

private theorem trap_plain_of_noExh {α : Type} {x : Except ConcreteError α}
    {err : ConcreteError} (safe : NoExhErr x) (hErr : x = .error err)
    (store : Wasm.Store Host) {last : Wasm.Store Host} {msg : String}
    (hTrap : trap store (.runtime err.toTrap) = .Trap last msg) :
    ReadSafety.Plain last := by
  simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
  rw [← hTrap.1]
  intro fault eq
  cases fault with
  | allocation n =>
      have errEq : err = .target (.addressSpaceExhausted n) := by
        cases err <;> simp_all [ConcreteError.toTrap, CapacityFault.error]
      exact safe (.inl n) (by simp [hErr, errEq, capacityFaultOfIndex, CapacityFault.error])
  | external witness =>
      have errEq : err = .hostExhausted witness := by
        cases err <;> simp_all [ConcreteError.toTrap, CapacityFault.error]
      exact safe (.inr witness) (by simp [hErr, errEq, capacityFaultOfIndex, CapacityFault.error])

private theorem hostBudgetSafe_zero_of_read
    {hf : Wasm.HostFn Host} (plain : ReadSafety.PlainInvoke hf)
    (retLaw : ∀ store args res last, hf.invoke store args = .Return res last →
      last.host.failure? = none ∧ last.host.runtime.heap.heapCursor = store.host.runtime.heap.heapCursor) :
    HostBudgetSafe hf 0 := by
  intro store args
  have hP := plain store args
  cases hI : hf.invoke store args with
  | Return res last =>
      obtain ⟨hF, hC⟩ := retLaw store args res last hI
      exact ⟨hF, by omega⟩
  | Trap last msg =>
      rw [hI] at hP
      change ReadSafety.Plain last at hP
      intro fault hEq
      exact False.elim (hP fault hEq)
  | Throw _ _ _ => trivial

private theorem objectProjFn_budgetSafe (i : Nat) : HostBudgetSafe (objectProjFn i) 0 := by
  apply hostBudgetSafe_zero_of_read (ReadSafety.objectProj_safe i)
  intro store args res last hI
  change objectProjStep i store args = .Return res last at hI
  unfold objectProjStep at hI
  dsimp only at hI
  split at hI
  · split at hI
    · cases hI; exact ⟨rfl, rfl⟩
    · cases hI
  all_goals cases hI

private theorem usizeProjFn_budgetSafe (i : Nat) : HostBudgetSafe (usizeProjFn i) 0 := by
  apply hostBudgetSafe_zero_of_read (ReadSafety.usizeProj_safe i)
  intro store args res last hI
  change usizeProjStep i store args = .Return res last at hI
  unfold usizeProjStep at hI
  dsimp only at hI
  split at hI
  · split at hI
    · cases hI; exact ⟨rfl, rfl⟩
    · cases hI
  all_goals cases hI

private theorem isSharedFn_budgetSafe : HostBudgetSafe isSharedFn 0 := by
  apply hostBudgetSafe_zero_of_read ReadSafety.isShared_safe
  intro store args res last hI
  change isSharedStep store args = .Return res last at hI
  unfold isSharedStep at hI
  dsimp only at hI
  split at hI
  · split at hI
    · cases hI; exact ⟨rfl, rfl⟩
    · cases hI
  all_goals cases hI

private theorem unboxFn_budgetSafe (k : BoxedScalarKind) : HostBudgetSafe (unboxFn k) 0 := by
  apply hostBudgetSafe_zero_of_read (ReadSafety.unbox_safe k)
  intro store args res last hI
  change unboxStep k store args = .Return res last at hI
  unfold unboxStep at hI
  dsimp only at hI
  split at hI
  · split at hI
    · cases hI; exact ⟨rfl, rfl⟩
    · cases hI
  all_goals cases hI

private theorem scalarProjFn_budgetSafe (w off : Nat) (k : AbiKind) :
    HostBudgetSafe (scalarProjFn w off k) 0 := by
  apply hostBudgetSafe_zero_of_read (ReadSafety.scalarProj_safe w off k)
  intro store args res last hI
  change scalarProjStep w off k store args = .Return res last at hI
  unfold scalarProjStep at hI
  dsimp only at hI
  split at hI
  · split at hI <;> (try split at hI) <;> cases hI <;> exact ⟨rfl, rfl⟩
  all_goals cases hI

private theorem hostBudgetSafe_zero_of_step
    {hf : Wasm.HostFn Host}
    (h : ∀ store args,
      (∀ res last, hf.invoke store args = .Return res last →
        last.host.failure? = none ∧ last.host.runtime.heap.heapCursor = store.host.runtime.heap.heapCursor) ∧
      (∀ last msg, hf.invoke store args = .Trap last msg → ReadSafety.Plain last)) :
    HostBudgetSafe hf 0 := by
  intro store args
  have ⟨hRet, hTrap⟩ := h store args
  cases hI : hf.invoke store args with
  | Return res last =>
      obtain ⟨hF, hC⟩ := hRet res last hI
      exact ⟨hF, by omega⟩
  | Trap last msg =>
      intro fault hEq
      exact False.elim (hTrap last msg hI fault hEq)
  | Throw _ _ _ => trivial

private theorem hostBudgetSafe_zero_of_unary_mem
    (fn : Wasm.HostFn Host)
    (op : Wasm.Store Host → Word32 → Except ConcreteError MemoryState)
    (hDef : ∀ store args, fn.invoke store args =
      let store := clearFailure store
      match args with
      | [.i32 bits] =>
          match op store (Word32.ofUInt32 bits) with
          | .ok heap => .Return [] (replaceHeap store heap)
          | .error failure => trap store (.runtime failure.toTrap)
      | [_] => trap store (.laneMismatch 0 .i32)
      | args => trap store (.arityMismatch 1 args.length))
    (hOp : ∀ store w, NoExhErr (op (clearFailure store) w) ∧
      ∀ heap, op (clearFailure store) w = .ok heap →
        heap.heapCursor = store.host.runtime.heap.heapCursor) :
    HostBudgetSafe fn 0 := by
  apply hostBudgetSafe_zero_of_step
  intro store args
  have h := hDef store args
  cases args with
  | nil =>
      rw [h]; exact ⟨fun _ _ hI => by simp [trap] at hI,
        fun _ _ hI => by simp [trap] at hI; rw [← hI.1]; intro _ e; simp at e⟩
  | cons a rest =>
      cases rest with
      | cons _ _ =>
          rw [h]; exact ⟨fun _ _ hI => by simp [trap] at hI,
            fun _ _ hI => by simp [trap] at hI; rw [← hI.1]; intro _ e; simp at e⟩
      | nil =>
          cases a with
          | i32 bits =>
              rw [h]; dsimp only
              cases hR : op (clearFailure store) (Word32.ofUInt32 bits) with
              | ok heap =>
                  exact ⟨fun _ _ hI => by cases hI; exact ⟨rfl, (hOp store _).2 heap hR⟩,
                    fun _ _ hI => by cases hI⟩
              | error err =>
                  exact ⟨fun _ _ hI => by simp [trap] at hI,
                    fun _ _ hI => trap_plain_of_noExh (hOp store _).1 hR _ hI⟩
          | _ =>
              rw [h]; exact ⟨fun _ _ hI => by simp [trap] at hI,
                fun _ _ hI => by simp [trap] at hI; rw [← hI.1]; intro _ e; simp at e⟩

private theorem getTagFn_budgetSafe : HostBudgetSafe getTagFn 0 := by
  apply hostBudgetSafe_zero_of_step
  intro store args
  change (∀ res last, getTagStep store args = .Return res last → _) ∧
    (∀ last msg, getTagStep store args = .Trap last msg → _)
  unfold getTagStep; dsimp only
  cases args with
  | nil => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
  | cons a rest =>
      cases rest with
      | cons _ _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
      | nil =>
          cases a with
          | i32 bits =>
              cases hR : readTag (clearFailure store).host.runtime.heap (Word32.ofUInt32 bits) with
              | ok tag =>
                  exact ⟨fun _ _ h => by simp only [hR] at h; cases h; exact ⟨rfl, rfl⟩,
                    fun _ _ h => by simp only [hR] at h; cases h⟩
              | error err =>
                  exact ⟨fun _ _ h => by simp [hR, trap] at h,
                    fun _ _ h => by simp only [hR] at h; exact trap_plain_of_noExh (noExh_readTag _ _) hR _ h⟩
          | _ =>
              exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩

private theorem enumCtorFn_budgetSafe {info : LCNF.CtorInfo} (tag : info.isRef = false)
    (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload) (k : AbiKind) :
    HostBudgetSafe (allocCtorFn info #[] k) 0 := by
  apply hostBudgetSafe_zero_of_read (enum_safe tag bound k)
  intro store args res last hI
  change allocCtorStep info #[] k store args = .Return res last at hI
  unfold allocCtorStep at hI
  dsimp only at hI
  by_cases hLen : args.length = (#[] : Array AbiKind).size
  · simp only [hLen, ↓reduceIte] at hI
    cases hD : decodeConstructorWords 0 args with
    | error _ => simp [hD, trap] at hI
    | ok fs =>
        simp only [hD] at hI
        cases hA : allocateConstructor (clearFailure store).host.runtime.heap info fs.toArray with
        | error _ => simp [hA, trap] at hI
        | ok pair =>
            simp only [hA, Wasm.HostResult.Return.injEq] at hI
            rw [← hI.2]
            have ⟨hSz, hU, hS⟩ := no_fields tag
            unfold allocateConstructor at hA
            by_cases hEqSz : fs.toArray.size = info.size
            · simp only [hEqSz, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hA
              cases hTag : uint32Field "constructor tag" info.cidx with
              | error _ => simp [hTag] at hA
              | ok t32 =>
                  simp only [hTag, hSz, hU, hS] at hA
                  change (if (decide (0 = 0) && decide (0 = 0) && decide (0 = 0)) = true then _ else _) = _ at hA
                  simp only [decide_true, Bool.and_true, ↓reduceIte] at hA
                  by_cases hFits : Fir.LeanIR.Spec.layoutFits .bits32 .leanC info = true
                  · simp only [hFits, ↓reduceIte] at hA
                    unfold encodeTagged at hA
                    by_cases hImm : (UInt64.ofNat t32.toNat).toNat ≤ maxImmediatePayload
                    · simp only [hImm, ↓reduceDIte, Except.ok.injEq] at hA
                      subst hA; exact ⟨rfl, rfl⟩
                    · simp only [hImm, ↓reduceDIte] at hA; cases hA
                  · simp only [hFits, Bool.false_eq_true, ↓reduceIte] at hA; cases hA
            · have hNeLen : ¬ fs.length = info.size := by simpa using hEqSz
              simp [hNeLen, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hA
  · have hNeNil : args ≠ [] := fun h => hLen (by simp [h])
    simp [hNeNil, trap] at hI

private theorem incrementFn_budgetSafe (amt : Nat) (chk : Bool) :
    HostBudgetSafe (incrementFn amt chk) 0 :=
  hostBudgetSafe_zero_of_unary_mem (incrementFn amt chk)
    (fun s w => incrementReference s.host.runtime.heap w amt chk)
    (fun _ _ => rfl) (fun store w => incrementReference_safe store.host.runtime.heap w amt chk)

private theorem decrementFn_budgetSafe (amt : Nat) (chk : Bool) (known : Option Nat) :
    HostBudgetSafe (decrementFn amt chk known) 0 :=
  hostBudgetSafe_zero_of_unary_mem (decrementFn amt chk known)
    (fun s w => decrementReference s.host.runtime.heap w amt chk s.host.closureDescriptors)
    (fun _ _ => rfl) (fun store w => decrementReference_safe store.host.runtime.heap w amt chk store.host.closureDescriptors)

private theorem deleteFn_budgetSafe : HostBudgetSafe deleteFn 0 :=
  hostBudgetSafe_zero_of_unary_mem deleteFn
    (fun s w => deleteObject s.host.runtime.heap w)
    (fun _ _ => rfl) (fun store w => deleteObject_safe store.host.runtime.heap w)

private theorem setTagFn_budgetSafe (tag : Nat) : HostBudgetSafe (setTagFn tag) 0 :=
  hostBudgetSafe_zero_of_unary_mem (setTagFn tag)
    (fun s w => writeTag s.host.runtime.heap w tag)
    (fun _ _ => rfl) (fun store w => writeTag_safe store.host.runtime.heap w tag)

private theorem hostBudgetSafe_zero_of_binary_i32_mem
    (fn : Wasm.HostFn Host)
    (op : Wasm.Store Host → UInt32 → UInt32 → Except ConcreteError MemoryState)
    (hDef : ∀ store args, fn.invoke store args =
      let store := clearFailure store
      match args with
      | [.i32 a, .i32 b] =>
          match op store a b with
          | .ok heap => .Return [] (replaceHeap store heap)
          | .error failure => trap store (.runtime failure.toTrap)
      | [.i32 _, _] => trap store (.laneMismatch 1 .i32)
      | [_, _] => trap store (.laneMismatch 0 .i32)
      | args => trap store (.arityMismatch 2 args.length))
    (hOp : ∀ store a b, NoExhErr (op (clearFailure store) a b) ∧
      ∀ heap, op (clearFailure store) a b = .ok heap →
        heap.heapCursor = store.host.runtime.heap.heapCursor) :
    HostBudgetSafe fn 0 := by
  apply hostBudgetSafe_zero_of_step
  intro store args
  have h := hDef store args
  cases args with
  | nil => rw [h]; exact ⟨fun _ _ hI => by simp [trap] at hI, fun _ _ hI => by simp [trap] at hI; rw [← hI.1]; intro _ e; simp at e⟩
  | cons a rest1 =>
      cases rest1 with
      | nil => rw [h]; exact ⟨fun _ _ hI => by simp [trap] at hI, fun _ _ hI => by simp [trap] at hI; rw [← hI.1]; intro _ e; simp at e⟩
      | cons b rest2 =>
          cases rest2 with
          | cons _ _ => rw [h]; exact ⟨fun _ _ hI => by simp [trap] at hI, fun _ _ hI => by simp [trap] at hI; rw [← hI.1]; intro _ e; simp at e⟩
          | nil =>
              cases a with
              | i32 u1 =>
                  cases b with
                  | i32 u2 =>
                      rw [h]; dsimp only
                      cases hR : op (clearFailure store) u1 u2 with
                      | ok heap => exact ⟨fun _ _ hI => by cases hI; exact ⟨rfl, (hOp store u1 u2).2 heap hR⟩, fun _ _ hI => by cases hI⟩
                      | error err => exact ⟨fun _ _ hI => by simp [trap] at hI, fun _ _ hI => trap_plain_of_noExh (hOp store u1 u2).1 hR _ hI⟩
                  | _ => rw [h]; exact ⟨fun _ _ hI => by simp [trap] at hI, fun _ _ hI => by simp [trap] at hI; rw [← hI.1]; intro _ e; simp at e⟩
              | _ => rw [h]; exact ⟨fun _ _ hI => by simp [trap] at hI, fun _ _ hI => by simp [trap] at hI; rw [← hI.1]; intro _ e; simp at e⟩

private theorem objectSetFn_budgetSafe (i : Nat) (fk : AbiKind) :
    HostBudgetSafe (objectSetFn i fk) 0 :=
  hostBudgetSafe_zero_of_binary_i32_mem (objectSetFn i fk)
    (fun s a b => writeObjectField s.host.runtime.heap (Word32.ofUInt32 a) i (Word32.ofUInt32 b))
    (fun _ _ => rfl) (fun store a b => writeObjectField_safe store.host.runtime.heap _ i _)

private theorem usizeSetFn_budgetSafe (slot : Nat) : HostBudgetSafe (usizeSetFn slot) 0 :=
  hostBudgetSafe_zero_of_binary_i32_mem (usizeSetFn slot)
    (fun s a b => writeUSizeSlot s.host.runtime.heap (Word32.ofUInt32 a) slot b)
    (fun _ _ => rfl) (fun store a b => writeUSizeSlot_safe store.host.runtime.heap _ slot b)

private theorem scalarSetFn_budgetSafe (slot off : Nat) (k : AbiKind) :
    HostBudgetSafe (scalarSetFn slot off k) 0 := by
  apply hostBudgetSafe_zero_of_step
  intro store args
  change (∀ res last, scalarSetStep slot off k store args = .Return res last → _) ∧
    (∀ last msg, scalarSetStep slot off k store args = .Trap last msg → _)
  unfold scalarSetStep; dsimp only
  cases args with
  | nil => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
  | cons a rest1 =>
      cases rest1 with
      | nil => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
      | cons b rest2 =>
          cases rest2 with
          | cons _ _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
          | nil =>
              cases a with
              | i32 objBits =>
                  cases k with
                  | uint8 =>
                      cases b with
                      | i32 fb =>
                          cases hR : writeScalarUInt8Field (clearFailure store).host.runtime.heap (Word32.ofUInt32 objBits) slot off (UInt8.ofNat (Word32.ofUInt32 fb).value) with
                          | ok heap => exact ⟨fun _ _ h => by simp only [hR] at h; cases h; exact ⟨rfl, (writeScalar8_safe _ _ _ _ _).2 heap hR⟩, fun _ _ h => by simp only [hR] at h; cases h⟩
                          | error err => exact ⟨fun _ _ h => (by simp only [hR, trap] at h; cases h), fun _ _ h => by simp only [hR] at h; exact trap_plain_of_noExh (writeScalar8_safe _ _ _ _ _).1 hR _ h⟩
                      | _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
                  | uint16 =>
                      cases b with
                      | i32 fb =>
                          cases hR : writeScalarUInt16Field (clearFailure store).host.runtime.heap (Word32.ofUInt32 objBits) slot off (UInt16.ofNat (Word32.ofUInt32 fb).value) with
                          | ok heap => exact ⟨fun _ _ h => by simp only [hR] at h; cases h; exact ⟨rfl, (writeScalar16_safe _ _ _ _ _).2 heap hR⟩, fun _ _ h => by simp only [hR] at h; cases h⟩
                          | error err => exact ⟨fun _ _ h => (by simp only [hR, trap] at h; cases h), fun _ _ h => by simp only [hR] at h; exact trap_plain_of_noExh (writeScalar16_safe _ _ _ _ _).1 hR _ h⟩
                      | _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
                  | uint32 =>
                      cases b with
                      | i32 fb =>
                          cases hR : writeScalarUInt32Field (clearFailure store).host.runtime.heap (Word32.ofUInt32 objBits) slot off fb with
                          | ok heap => exact ⟨fun _ _ h => by simp only [Word32.ofUInt32_value, UInt32.ofNat_toNat, hR] at h; cases h; exact ⟨rfl, (writeScalar32_safe _ _ _ _ _).2 heap hR⟩, fun _ _ h => by simp only [Word32.ofUInt32_value, UInt32.ofNat_toNat, hR] at h; cases h⟩
                          | error err => exact ⟨fun _ _ h => by simp [Word32.ofUInt32_value, UInt32.ofNat_toNat, hR, trap] at h, fun _ _ h => by simp only [Word32.ofUInt32_value, UInt32.ofNat_toNat, hR] at h; exact trap_plain_of_noExh (writeScalar32_safe _ _ _ _ _).1 hR _ h⟩
                      | _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
                  | uint64 =>
                      cases b with
                      | i64 fb =>
                          cases hR : writeScalarUInt64Field (clearFailure store).host.runtime.heap (Word32.ofUInt32 objBits) slot off fb with
                          | ok heap => exact ⟨fun _ _ h => by simp only [hR] at h; cases h; exact ⟨rfl, (writeScalar64_safe _ _ _ _ _).2 heap hR⟩, fun _ _ h => by simp only [hR] at h; cases h⟩
                          | error err => exact ⟨fun _ _ h => by simp [hR, trap] at h, fun _ _ h => by simp only [hR] at h; exact trap_plain_of_noExh (writeScalar64_safe _ _ _ _ _).1 hR _ h⟩
                      | _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
                  | float32 =>
                      cases b with
                      | f32 fb =>
                          cases hR : writeScalarUInt32Field (clearFailure store).host.runtime.heap (Word32.ofUInt32 objBits) slot off fb with
                          | ok heap => exact ⟨fun _ _ h => by simp only [hR] at h; cases h; exact ⟨rfl, (writeScalar32_safe _ _ _ _ _).2 heap hR⟩, fun _ _ h => by simp only [hR] at h; cases h⟩
                          | error err => exact ⟨fun _ _ h => by simp [hR, trap] at h, fun _ _ h => by simp only [hR] at h; exact trap_plain_of_noExh (writeScalar32_safe _ _ _ _ _).1 hR _ h⟩
                      | _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
                  | float =>
                      cases b with
                      | f64 fb =>
                          cases hR : writeScalarUInt64Field (clearFailure store).host.runtime.heap (Word32.ofUInt32 objBits) slot off fb with
                          | ok heap => exact ⟨fun _ _ h => by simp only [hR] at h; cases h; exact ⟨rfl, (writeScalar64_safe _ _ _ _ _).2 heap hR⟩, fun _ _ h => by simp only [hR] at h; cases h⟩
                          | error err => exact ⟨fun _ _ h => by simp [hR, trap] at h, fun _ _ h => by simp only [hR] at h; exact trap_plain_of_noExh (writeScalar64_safe _ _ _ _ _).1 hR _ h⟩
                      | _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
                  | _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩
              | _ => exact ⟨fun _ _ h => by simp [trap] at h, fun _ _ h => by simp [trap] at h; rw [← h.1]; intro _ e; simp at e⟩

private theorem refCtor_allocationBytes_align (info : LCNF.CtorInfo) :
    headerBytes ≤ (ConstructorLayout.ofInfo info).allocationBytes ∧
    align8 (headerBytes + ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes)) =
      (ConstructorLayout.ofInfo info).allocationBytes := by
  have h1 : headerBytes ≤ (ConstructorLayout.ofInfo info).allocationBytes := by
    dsimp only [ConstructorLayout.ofInfo, align8, headerBytes]; omega
  have h2 : align8 (headerBytes + ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes)) =
      (ConstructorLayout.ofInfo info).allocationBytes := by
    dsimp only [ConstructorLayout.ofInfo, align8, headerBytes]; omega
  exact ⟨h1, h2⟩

private theorem allocateConstructor_budget_ref {info : LCNF.CtorInfo} (ref : info.isRef = true)
    (state : MemoryState) (fields : Array Word32) :
    (∀ state' w, allocateConstructor state info fields = .ok (state', w) →
      state'.heapCursor ≤ state.heapCursor + ((ConstructorLayout.ofInfo info).allocationBytes + 8)) ∧
    (∀ n, allocateConstructor state info fields = .error (.target (.addressSpaceExhausted n)) →
      wordModulus < state.heapCursor + ((ConstructorLayout.ofInfo info).allocationBytes + 8)) := by
  have hNotEmpty : (info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0) → False := by
    intro ⟨h1, h2, h3⟩; simp [LCNF.CtorInfo.isRef, h1, h2, h3] at ref
  have hCondBool : (decide (info.size = 0) && decide (info.usize = 0) && decide (info.ssize = 0)) = false := by
    cases h1 : decide (info.size = 0) <;> cases h2 : decide (info.usize = 0) <;> cases h3 : decide (info.ssize = 0)
    all_goals first | rfl | (exfalso; exact hNotEmpty ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩)
  have ⟨hHdrLe, hAlignEq⟩ := refCtor_allocationBytes_align info
  have hAlBytes : align8 (ConstructorLayout.ofInfo info).allocationBytes =
      (ConstructorLayout.ofInfo info).allocationBytes := by
    dsimp only [ConstructorLayout.ofInfo, align8]; omega
  have hAlCur : align8 state.heapCursor ≤ state.heapCursor + 7 := by
    unfold align8; omega
  constructor
  · intro state' w hA
    unfold allocateConstructor at hA
    by_cases hEqSz : fields.size = info.size
    · simp only [hEqSz, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hA
      cases hT : uint32Field "constructor tag" info.cidx with
      | error _ => simp [hT] at hA
      | ok tag32 =>
          simp only [hT] at hA
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
          have hNE : ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0) :=
            fun ⟨⟨h1, h2⟩, h3⟩ => hNotEmpty ⟨h1, h2, h3⟩
          simp only [hNE, ↓reduceIte] at hA
          cases hO : uint32Field "object-field count" info.size with
          | error _ => simp [hO] at hA
          | ok o32 =>
              simp only [hO] at hA
              cases hU : uint32Field "usize-field count" info.usize with
              | error _ => simp [hU] at hA
              | ok u32 =>
                  simp only [hU] at hA
                  cases hS : uint32Field "scalar byte count" info.ssize with
                  | error _ => simp [hS] at hA
                  | ok s32 =>
                      simp only [hS] at hA
                      cases hRaw : state.allocateObject .constructor
                          ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes)
                          false tag32 o32 u32 s32 with
                      | error _ => simp [hRaw, liftMemory] at hA
                      | ok rawPair =>
                          simp only [hRaw, liftMemory] at hA
                          cases hWF : writeObjectFields rawPair.1.memory rawPair.2.value 0 fields.toList with
                          | error _ => simp [hWF] at hA
                          | ok finalMem =>
                              simp only [hWF, Except.ok.injEq, Prod.mk.injEq] at hA
                              rw [← hA.1]
                              unfold MemoryState.allocateObject at hRaw
                              rw [hAlignEq] at hRaw
                              cases hSt : state.allocate (ConstructorLayout.ofInfo info).allocationBytes with
                              | error _ => simp [hSt, bind, Except.bind] at hRaw
                              | ok stPair =>
                                  simp only [hSt, bind, Except.bind] at hRaw
                                  cases hHW : (Header.forAllocation .constructor
                                      (ConstructorLayout.ofInfo info).allocationBytes false tag32 o32 u32 s32).write
                                      stPair.1.memory stPair.2 with
                                  | error _ => simp [hHW] at hRaw
                                  | ok _ =>
                                      simp only [hHW, pure, Except.pure, Except.ok.injEq] at hRaw
                                      rw [← hRaw]
                                      unfold MemoryState.allocate at hSt
                                      have hNotLt : ¬ (ConstructorLayout.ofInfo info).allocationBytes < headerBytes :=
                                        Nat.not_lt.mpr hHdrLe
                                      simp only [hNotLt, ↓reduceIte] at hSt
                                      by_cases hGt : wordModulus < align8 state.heapCursor +
                                          align8 (ConstructorLayout.ofInfo info).allocationBytes
                                      · simp [hGt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hSt
                                      · simp only [hGt, ↓reduceIte] at hSt
                                        cases hOf : Word32.ofNat? (align8 state.heapCursor) with
                                        | none => simp [hOf, throw, throwThe, MonadExceptOf.throw] at hSt
                                        | some addr =>
                                            simp only [hOf] at hSt
                                            by_cases hCl : addr.classify = .heap
                                            · simp only [hCl, ↓reduceIte, pure, Except.pure,
                                                Except.ok.injEq] at hSt
                                              rw [← hSt]
                                              dsimp only; omega
                                            · simp [hCl, throw, throwThe, MonadExceptOf.throw] at hSt
    · simp [hEqSz, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hA
  · intro n hA
    unfold allocateConstructor at hA
    by_cases hEqSz : fields.size = info.size
    · simp only [hEqSz, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hA
      cases hT : uint32Field "constructor tag" info.cidx with
      | error e =>
          simp only [hT, Except.error.injEq] at hA
          subst hA
          exact False.elim (noExh_uint32Field _ _ (.inl n) hT)
      | ok tag32 =>
          simp only [hT] at hA
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
          have hNE : ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0) :=
            fun ⟨⟨h1, h2⟩, h3⟩ => hNotEmpty ⟨h1, h2, h3⟩
          simp only [hNE, ↓reduceIte] at hA
          cases hO : uint32Field "object-field count" info.size with
          | error e =>
              simp only [hO, Except.error.injEq] at hA
              subst hA
              exact False.elim (noExh_uint32Field _ _ (.inl n) hO)
          | ok o32 =>
              simp only [hO] at hA
              cases hU : uint32Field "usize-field count" info.usize with
              | error e =>
                  simp only [hU, Except.error.injEq] at hA
                  subst hA
                  exact False.elim (noExh_uint32Field _ _ (.inl n) hU)
              | ok u32 =>
                  simp only [hU] at hA
                  cases hS : uint32Field "scalar byte count" info.ssize with
                  | error e =>
                      simp only [hS, Except.error.injEq] at hA
                      subst hA
                      exact False.elim (noExh_uint32Field _ _ (.inl n) hS)
                  | ok s32 =>
                      simp only [hS] at hA
                      cases hRaw : state.allocateObject .constructor
                          ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes)
                          false tag32 o32 u32 s32 with
                      | ok rawPair =>
                          simp only [hRaw, liftMemory] at hA
                          cases hWF : writeObjectFields rawPair.1.memory rawPair.2.value 0 fields.toList with
                          | ok _ => simp [hWF] at hA
                          | error e =>
                              simp only [hWF, Except.error.injEq] at hA
                              exact False.elim (noExh_liftMemory (noExh_writeObjectFields _ _ _ _) (.inl n)
                                (by rw [hWF, liftMemory]; exact congrArg Except.error hA))
                      | error memErr =>
                          simp only [hRaw, liftMemory] at hA
                          have hExhMem : memErr = .addressSpaceExhausted n := by
                            cases memErr <;> simp [ConcreteError.ofMemory] at hA
                            subst hA; rfl
                          subst hExhMem
                          unfold MemoryState.allocateObject at hRaw
                          rw [hAlignEq] at hRaw
                          cases hSt : state.allocate (ConstructorLayout.ofInfo info).allocationBytes with
                          | ok stPair =>
                              simp only [hSt, bind, Except.bind] at hRaw
                              cases hHW : (Header.forAllocation .constructor
                                  (ConstructorLayout.ofInfo info).allocationBytes false tag32 o32 u32 s32).write
                                  stPair.1.memory stPair.2 with
                              | ok _ => simp [hHW, pure, Except.pure] at hRaw
                              | error e =>
                                  simp only [hHW, Except.error.injEq] at hRaw
                                  subst hRaw
                                  exact False.elim (noExh_writeHeader _ _ _ n hHW)
                          | error stErr =>
                              simp only [hSt, bind, Except.bind, Except.error.injEq] at hRaw
                              subst hRaw
                              unfold MemoryState.allocate at hSt
                              have hNotLt : ¬ (ConstructorLayout.ofInfo info).allocationBytes < headerBytes :=
                                Nat.not_lt.mpr hHdrLe
                              simp only [hNotLt, ↓reduceIte] at hSt
                              by_cases hGt : wordModulus < align8 state.heapCursor +
                                  align8 (ConstructorLayout.ofInfo info).allocationBytes
                              · omega
                              · simp only [hGt, ↓reduceIte] at hSt
                                cases hOf : Word32.ofNat? (align8 state.heapCursor) with
                                | none =>
                                    unfold Word32.ofNat? at hOf
                                    split at hOf
                                    · cases hOf
                                    · rename_i hGe
                                      have hPos : 0 < (ConstructorLayout.ofInfo info).allocationBytes := by
                                        unfold headerBytes at hHdrLe; omega
                                      omega
                                | some addr =>
                                    simp only [hOf] at hSt
                                    by_cases hCl : addr.classify = .heap
                                    · simp [hCl, pure, Except.pure] at hSt
                                    · simp [hCl, throw, throwThe, MonadExceptOf.throw] at hSt
    · simp [hEqSz, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hA

private theorem decodeConstructorWords_noRuntime (idx : Nat) (args : List Wasm.Value)
    (t : ConcreteTrap) :
    decodeConstructorWords idx args ≠ .error (.runtime t) := by
  induction args generalizing idx with
  | nil => simp [decodeConstructorWords]
  | cons a rest ih =>
      unfold decodeConstructorWords
      cases a with
      | i32 _ =>
          cases hR : decodeConstructorWords (idx + 1) rest with
          | ok _ => simp [hR, bind, Except.bind, pure, Except.pure]
          | error err =>
              intro hEq
              simp only [hR, bind, Except.bind, Except.error.injEq] at hEq
              subst hEq
              exact ih (idx + 1) hR
      | _ => simp

private theorem refCtorFn_budgetSafe {info : LCNF.CtorInfo} (ref : info.isRef = true)
    (fieldKinds : Array AbiKind) (resultKind : AbiKind) :
    HostBudgetSafe (allocCtorFn info fieldKinds resultKind)
      ((ConstructorLayout.ofInfo info).allocationBytes + 8) := by
  intro store args
  have hB := allocateConstructor_budget_ref ref store.host.runtime.heap
  cases hI : (allocCtorFn info fieldKinds resultKind).invoke store args with
  | Throw _ _ _ => trivial
  | Return res last =>
      change allocCtorStep info fieldKinds resultKind store args = .Return res last at hI
      unfold allocCtorStep at hI; dsimp only at hI
      by_cases hLen : args.length = fieldKinds.size
      · simp only [hLen, ↓reduceIte] at hI
        cases hD : decodeConstructorWords 0 args with
        | error _ => simp [hD, trap] at hI
        | ok fs =>
            simp only [hD] at hI
            cases hA : allocateConstructor (clearFailure store).host.runtime.heap info fs.toArray with
            | error _ => simp [hA, trap] at hI
            | ok pair =>
                simp only [hA, Wasm.HostResult.Return.injEq] at hI
                rw [← hI.2]
                exact ⟨rfl, (hB fs.toArray).1 pair.1 pair.2 hA⟩
      · simp [hLen, trap] at hI
  | Trap last msg =>
      intro n hEq
      change allocCtorStep info fieldKinds resultKind store args = .Trap last msg at hI
      unfold allocCtorStep at hI; dsimp only at hI
      by_cases hLen : args.length = fieldKinds.size
      · simp only [hLen, ↓reduceIte] at hI
        cases hD : decodeConstructorWords 0 args with
        | error _ =>
            simp only [hD, trap, Wasm.HostResult.Trap.injEq] at hI
            rw [← hI.1] at hEq
            simp only [Option.some.injEq] at hEq
            subst hEq
            exact False.elim (decodeConstructorWords_noRuntime 0 args _ hD)
        | ok fs =>
            simp only [hD] at hI
            cases hA : allocateConstructor (clearFailure store).host.runtime.heap info fs.toArray with
            | ok _ => simp [hA] at hI
            | error err =>
                simp only [hA, trap, Wasm.HostResult.Trap.injEq] at hI
                rw [← hI.1] at hEq
                cases n with
                | allocation requestedEnd =>
                    cases err with
                    | target failure =>
                        cases failure with
                        | addressSpaceExhausted actualEnd =>
                            have sameEnd : actualEnd = requestedEnd := by
                              simpa [ConcreteError.toTrap, CapacityFault.error] using hEq
                            subst actualEnd
                            exact (hB fs.toArray).2 requestedEnd hA
                        | _ => simp [ConcreteError.toTrap, CapacityFault.error] at hEq
                    | _ => simp [ConcreteError.toTrap, CapacityFault.error] at hEq
                | external witness =>
                    have errEq : err = .hostExhausted witness := by
                      cases err <;> simp_all [ConcreteError.toTrap, CapacityFault.error]
                    have noExternal := noExternalExh_allocateConstructor
                      (clearFailure store).host.runtime.heap info fs.toArray witness
                    exact False.elim (noExternal (by rw [hA, errEq]))
      · simp only [hLen, ↓reduceIte, trap, Wasm.HostResult.Trap.injEq] at hI; rw [← hI.1] at hEq; simp at hEq

/-! ## Section 2: Target-only termination, `ValidCut`, and static budget bound -/

/-- Outcome of target-only execution of a `ResetReuseBody` from arbitrary
physical locals and a failure-free store: either terminates without exhaustion,
or reaches a genuine `ValidCut` that witnesses `heapCursor + budget > wordModulus`. -/
def EndsOrCut (cache : CacheProjection)
    (fallback : Nat → Wasm.Store Host → HostedOutcome)
    (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts)
    (initial : StructuredWasmState Host) (store : Wasm.Store Host) (budget : Nat) : Prop :=
  ∃ t out,
    atTime (returnMachine cache fallback target.wasmModule hosts.env) initial t = .inl out ∧
    ((∀ tr w ev, out ≠ .exhausted tr w ev) ∨
     (∃ failAt raw w ev,
        ∃ cut : ValidCut (classifyHeapTrap (viewEvents id) fallback)
          target.wasmModule hosts.env initial failAt,
        ev.stepIndex = failAt ∧
        out = .exhausted raw w ev ∧
        classifyHeapTrap (viewEvents id) fallback failAt cut.trapStore = .exhausted raw w ev ∧
        (∃ st, atTime (returnMachine cache fallback target.wasmModule hosts.env)
          initial failAt = .inr st) ∧
        wordModulus < store.host.runtime.heap.heapCursor + budget))

private theorem EndsOrCut.mono_budget {cache fallback target hosts initial store b₁ b₂}
    (le : b₁ ≤ b₂) (h : EndsOrCut cache fallback target hosts initial store b₁) :
    EndsOrCut cache fallback target hosts initial store b₂ := by
  rcases h with ⟨t, out, hAt, hNo | ⟨fAt, raw, w, ev, cut, hIdx, hEq, hCl, hLive, hGt⟩⟩
  · exact ⟨t, out, hAt, .inl hNo⟩
  · exact ⟨t, out, hAt, .inr ⟨fAt, raw, w, ev, cut, hIdx, hEq, hCl, hLive, by omega⟩⟩

private theorem EndsOrCut.of_cursor_step {cache fallback target hosts initial store store' delta bRest}
    (hCur : store'.host.runtime.heap.heapCursor ≤ store.host.runtime.heap.heapCursor + delta)
    (h : EndsOrCut cache fallback target hosts initial store' bRest) :
    EndsOrCut cache fallback target hosts initial store (delta + bRest) := by
  rcases h with ⟨t, out, hAt, hNo | ⟨fAt, raw, w, ev, cut, hIdx, hEq, hCl, hLive, hGt⟩⟩
  · exact ⟨t, out, hAt, .inl hNo⟩
  · exact ⟨t, out, hAt, .inr ⟨fAt, raw, w, ev, cut, hIdx, hEq, hCl, hLive, by omega⟩⟩

private theorem endsOrCut_goesWrong {cache fallback target hosts initial store budget t tr}
    (hAt : atTime (returnMachine cache fallback target.wasmModule hosts.env) initial t =
      .inl (.goesWrong tr)) :
    EndsOrCut cache fallback target hosts initial store budget :=
  ⟨t, .goesWrong tr, hAt, .inl (fun _ _ _ h => by cases h)⟩

/-- Execute a single `.localGet`, `.localSet`, `.const`, or `.constI64`
instruction from arbitrary physical locals, either going wrong or advancing
one step with unchanged `store` and `frames`. -/
private theorem step_atomic_simple {cache fallback target hosts initial store ls rest frames time budget}
    {inst : Wasm.Instruction}
    (hSimple : (∃ i, inst = .localGet i) ∨ (∃ i, inst = .localSet i) ∨
      (∃ v, inst = .const v) ∨ (∃ v, inst = .constI64 v))
    (targetAt : atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (inst :: rest), frames⟩)
    (cont : ∀ ls', atTime (returnMachine cache fallback target.wasmModule hosts.env) initial (time + 1) =
      .inr ⟨store, .running ls' rest, frames⟩ →
      EndsOrCut cache fallback target hosts initial store budget) :
    EndsOrCut cache fallback target hosts initial store budget := by
  rcases hSimple with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases hG : ls.get i with
    | none =>
        apply endsOrCut_goesWrong (t := time + 1) (tr := store.host.runtime.trace)
        rw [atTime_succ, targetAt]
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
          Wasm.execOne.eq_def, hG]
    | some val =>
        apply cont { ls with values := val :: ls.values }
        rw [atTime_succ, targetAt]
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
          Wasm.execOne.eq_def, hG]
  · cases hV : ls.values with
    | nil =>
        apply endsOrCut_goesWrong (t := time + 1) (tr := store.host.runtime.trace)
        rw [atTime_succ, targetAt]
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
          Wasm.execOne.eq_def, hV]
    | cons v vs =>
        cases hS : ls.set? i v with
        | none =>
            apply endsOrCut_goesWrong (t := time + 1) (tr := store.host.runtime.trace)
            rw [atTime_succ, targetAt]
            simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
              Wasm.execOne.eq_def, hV, hS]
        | some ls' =>
            apply cont { ls' with values := vs }
            rw [atTime_succ, targetAt]
            simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
              Wasm.execOne.eq_def, hV, hS]
  · apply cont { ls with values := .i32 v :: ls.values }
    rw [atTime_succ, targetAt]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
      Wasm.execOne.eq_def]
  · apply cont { ls with values := .i64 v :: ls.values }
    rw [atTime_succ, targetAt]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
      Wasm.execOne.eq_def]

/-- Execute any sequence of simple atomic instructions (`.localGet`, `.localSet`,
`.const`, `.constI64`), either terminating in `.goesWrong` or continuing from
the post-sequence state with unchanged `store` and `frames`. -/
private theorem step_atomic_list {cache fallback target hosts initial store ls prog rest frames time budget}
    (hAll : ∀ inst ∈ prog, (∃ i, inst = .localGet i) ∨ (∃ i, inst = .localSet i) ∨
      (∃ v, inst = .const v) ∨ (∃ v, inst = .constI64 v))
    (targetAt : atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (prog ++ rest), frames⟩)
    (cont : ∀ time' ls', atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time' =
      .inr ⟨store, .running ls' rest, frames⟩ →
      EndsOrCut cache fallback target hosts initial store budget) :
    EndsOrCut cache fallback target hosts initial store budget := by
  induction prog generalizing time ls with
  | nil => exact cont time ls targetAt
  | cons inst ps ih =>
      simp only [List.cons_append] at targetAt
      exact step_atomic_simple (hAll inst (by simp)) targetAt fun ls' hNext =>
        ih (fun x hx => hAll x (by simp [hx])) hNext

/-- Execute an emitted symbolic instruction list where every instruction is a
simple local/constant operation (`.localGet`, `.localGetObject`, `.i32Const`,
`.localSet`). -/
private theorem emitted_simple_all_atomic {src fn labels code prog}
    (hAll : ∀ i ∈ code, (∃ x, i = .localGet x) ∨ (∃ x, i = .localGetObject x) ∨
      (∃ k v, i = .i32Const k v) ∨ (∃ x, i = .localSet x))
    (emitted : instructions src fn labels code = .ok prog) :
    ∀ inst ∈ prog, (∃ i, inst = .localGet i) ∨ (∃ i, inst = .localSet i) ∨
      (∃ v, inst = .const v) ∨ (∃ v, inst = .constI64 v) := by
  induction code generalizing prog with
  | nil =>
      simp only [instructions, pure, Except.pure, Except.ok.injEq] at emitted
      subst prog; intro _ h; cases h
  | cons i rest ih =>
      simp only [instructions, bind, Except.bind] at emitted
      cases hI : instruction src fn labels i with
      | error _ => simp [hI] at emitted
      | ok p1 =>
          simp only [hI] at emitted
          cases hR : instructions src fn labels rest with
          | error _ => simp [hR] at emitted
          | ok ps =>
              simp only [hR, pure, Except.pure, Except.ok.injEq] at emitted
              subst prog
              intro inst hMem
              rcases List.mem_cons.mp hMem with rfl | hInPs
              · rcases hAll i (by simp) with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨k, v, rfl⟩ | ⟨x, rfl⟩
                · simp only [instruction] at hI
                  cases hF : findFVar? (fn.params.toList ++ fn.locals.toList) x with
                  | none => simp [hF, throw] at hI
                  | some idx => simp only [hF, pure, Except.pure, Except.ok.injEq] at hI; subst hI; exact .inl ⟨idx, rfl⟩
                · simp only [instruction] at hI
                  cases hF : findFVar? (fn.params.toList ++ fn.locals.toList) x with
                  | none => simp [hF, throw] at hI
                  | some idx => simp only [hF, pure, Except.pure, Except.ok.injEq] at hI; subst hI; exact .inl ⟨idx, rfl⟩
                · simp only [instruction, pure, Except.pure, Except.ok.injEq] at hI
                  subst hI; exact .inr (.inr (.inl ⟨v, rfl⟩))
                · simp only [instruction] at hI
                  cases hF : findFVar? (fn.params.toList ++ fn.locals.toList) x with
                  | none => simp [hF, throw] at hI
                  | some idx => simp only [hF, pure, Except.pure, Except.ok.injEq] at hI; subst hI; exact .inr (.inl ⟨idx, rfl⟩)
              · exact ih (fun x hx => hAll x (by simp [hx])) hR inst hInPs

private theorem compileArg_simple {ctx : Fir.Wasm.Context} {arg : Spec.Arg}
    {code : List Fir.Wasm.Instruction} {k : AbiKind}
    (hComp : compileArg ctx arg = .ok (code, k)) :
    ∀ i ∈ code, (∃ x, i = .localGet x) ∨ (∃ x, i = .localGetObject x) ∨
      (∃ k v, i = .i32Const k v) ∨ (∃ x, i = .localSet x) := by
  cases arg with
  | erased =>
      simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hComp
      rw [← hComp.1]; intro i hi; simp at hi; subst hi; exact .inr (.inr (.inl ⟨.erased, 0, rfl⟩))
  | fvar x =>
      unfold compileArg at hComp
      cases hF : findLocalKind? ctx.localKinds x with
      | none => simp [hF] at hComp
      | some kind =>
          simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hComp
          rw [← hComp.1]; intro i hi; simp at hi; subst hi; exact .inl ⟨x, rfl⟩
  | type _ h => nomatch h

/-- Execute one imported host call with `HostBudgetSafe hf delta`. Either
exhausts with a genuine `ValidCut` witnessing `heapCursor + delta > wordModulus`,
stops without exhaustion, or advances one step with `last.host.failure? = none`
and `last.heapCursor ≤ store.heapCursor + delta`. -/
private theorem step_host_call_budget
    {spell : Name → String} {src : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {cache : CacheProjection}
    {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {ls : Wasm.Locals} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    {time callId delta bRest : Nat} {op : RuntimeOp} {hf : Wasm.HostFn Host}
    (ordinary : OrdinaryTraps fallback)
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts)
    (called : callIndex? src (.runtime op) = some callId)
    (picked : FirTalos.Concrete.hostFn? op = some hf)
    (safe : HostBudgetSafe hf delta)
    (targetAt : atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (.call callId :: rest), frames⟩)
    (cont : ∀ last ls',
      last.host.failure? = none →
      last.host.runtime.heap.heapCursor ≤ store.host.runtime.heap.heapCursor + delta →
      atTime (returnMachine cache fallback target.wasmModule hosts.env) initial (time + 1) =
        .inr ⟨last, .running ls' rest, frames⟩ →
      EndsOrCut cache fallback target hosts initial last bRest) :
    EndsOrCut cache fallback target hosts initial store (delta + bRest) := by
  obtain ⟨imp, imported, chosen, _, _⟩ := resolved_call adapted resolved called picked
  have hSafe := safe store (ls.values.take imp.params.length).reverse
  cases hInv : hf.invoke store (ls.values.take imp.params.length).reverse with
  | Return results last =>
      rw [hInv] at hSafe
      have hNext : atTime (returnMachine cache fallback target.wasmModule hosts.env)
          initial (time + 1) =
          .inr ⟨last, .running { ls with
            values := results.take imp.results.length ++ ls.values.drop imp.params.length }
            rest, frames⟩ := by
        rw [atTime_succ, targetAt]
        simp only [returnMachine, targetStepWithTerminal, imported, Wasm.execOne.eq_def,
          Wasm.run.eq_def, chosen, hInv]
      exact EndsOrCut.of_cursor_step hSafe.2 (cont last _ hSafe.1 hSafe.2 hNext)
  | Trap last msg =>
      rw [hInv] at hSafe
      have hStop : atTime (returnMachine cache fallback target.wasmModule hosts.env)
          initial (time + 1) = .inl (classifyHeapTrap (viewEvents id) fallback time last) := by
        rw [atTime_succ, targetAt]
        simp only [returnMachine, targetStepWithTerminal, imported, Wasm.execOne.eq_def,
          Wasm.run.eq_def, chosen, hInv]
      cases hFail : last.host.failure? with
      | none =>
          refine ⟨time + 1, classifyHeapTrap (viewEvents id) fallback time last, hStop, .inl ?_⟩
          intro tr w ev
          simp only [classifyHeapTrap, hFail]
          exact ordinary time last tr w ev
      | some f =>
          cases f with
          | runtime ct =>
              cases ct with
              | target tf =>
                  cases tf with
                  | memory me =>
                      cases me with
                      | addressSpaceExhausted reqEnd =>
                          have hGt : wordModulus < store.host.runtime.heap.heapCursor + delta :=
                            hSafe (.allocation reqEnd)
                              (by simpa [CapacityFault.error, ConcreteError.toTrap] using hFail)
                          by_cases hShort : wordModulus - last.host.runtime.heap.heapCursor <
                              reqEnd - last.host.runtime.heap.heapCursor
                          · have hCl : classifyHeapTrap (viewEvents id) fallback time last =
                                .exhausted (viewEvents id last.host.runtime) last.host.runtime.world
                                  ⟨.heapMemory, "allocateObject", time,
                                    reqEnd - last.host.runtime.heap.heapCursor,
                                    wordModulus - last.host.runtime.heap.heapCursor, hShort⟩ := by
                              simp only [classifyHeapTrap, hFail, hShort, ↓reduceDIte]
                            have hExec : Wasm.execOne 1 target.wasmModule store ls (.call callId) hosts.env =
                                .Trap last msg := by
                              simp only [Wasm.execOne.eq_def, imported, Wasm.run.eq_def, chosen, hInv]
                            let cut : ValidCut (classifyHeapTrap (viewEvents id) fallback)
                                target.wasmModule hosts.env initial time := {
                              state := ⟨store, .running ls (.call callId :: rest), frames⟩
                              locals := ls
                              rest := rest
                              id := callId
                              imp := imp
                              trapStore := last
                              message := msg
                              path := finitePath_of_atTime_returnMachine targetAt
                              control := rfl
                              imported := imported
                              failed := hExec
                            }
                            refine ⟨time + 1, _, hStop, .inr ⟨time, viewEvents id last.host.runtime,
                              last.host.runtime.world, _, cut, rfl, hCl, hCl, ⟨_, targetAt⟩, by omega⟩⟩
                          · refine ⟨time + 1, classifyHeapTrap (viewEvents id) fallback time last, hStop, .inl ?_⟩
                            intro tr w ev
                            simp only [classifyHeapTrap, hFail, hShort, ↓reduceDIte]
                            exact ordinary time last tr w ev
                      | _ =>
                          refine ⟨time + 1, classifyHeapTrap (viewEvents id) fallback time last, hStop, .inl ?_⟩
                          intro tr w ev; simp only [classifyHeapTrap, hFail]; exact ordinary time last tr w ev
                  | hostExhausted witness =>
                      have impossible : False := hSafe (.external witness)
                        (by simpa [CapacityFault.error, ConcreteError.toTrap] using hFail)
                      exact False.elim impossible
                  | _ =>
                      refine ⟨time + 1, classifyHeapTrap (viewEvents id) fallback time last, hStop, .inl ?_⟩
                      intro tr w ev; simp only [classifyHeapTrap, hFail]; exact ordinary time last tr w ev
              | _ =>
                  refine ⟨time + 1, classifyHeapTrap (viewEvents id) fallback time last, hStop, .inl ?_⟩
                  intro tr w ev; simp only [classifyHeapTrap, hFail]; exact ordinary time last tr w ev
          | _ =>
              refine ⟨time + 1, classifyHeapTrap (viewEvents id) fallback time last, hStop, .inl ?_⟩
              intro tr w ev; simp only [classifyHeapTrap, hFail]; exact ordinary time last tr w ev
  | Throw _ _ _ =>
      apply endsOrCut_goesWrong (t := time + 1) (tr := store.host.runtime.trace)
      rw [atTime_succ, targetAt]
      simp only [returnMachine, targetStepWithTerminal, imported, Wasm.execOne.eq_def,
        Wasm.run.eq_def, chosen, hInv]

/-- Target-only continuation frame stack tracking join-point allocation budgets.
Defined by structural recursion on `frames` to avoid non-positivity. -/
private def BudgetFrameStack
    (cache : CacheProjection) (fallback : Nat → Wasm.Store Host → HostedOutcome)
    (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts)
    (initial : StructuredWasmState Host) :
    LabelContext → List StructuredWasmFrame → Nat → Prop
  | [], [], _ => True
  | none :: labels, .label 0 _ _ :: frames, bOuter =>
      BudgetFrameStack cache fallback target hosts initial labels frames bOuter
  | some _ :: labels, .label 0 _ rest :: frames, bOuter =>
      ∃ bBody bTail,
        bBody + bTail ≤ bOuter ∧
        BudgetFrameStack cache fallback target hosts initial labels frames bTail ∧
        (∀ time' store' ls',
          store'.host.failure? = none →
          atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time' =
            .inr ⟨store', .running ls' rest, frames⟩ →
          EndsOrCut cache fallback target hosts initial store' (bBody + bTail))
  | _, _, _ => False

private def AnyLabelFrames (frames : List StructuredWasmFrame) : Prop :=
  ∀ f ∈ frames, ∃ below rest, f = .label 0 below rest

private theorem exec_return_anyLabels {cache fallback wm env initial store vs frames time}
    (hLbl : AnyLabelFrames frames)
    (hAt : atTime (returnMachine cache fallback wm env) initial time =
      .inr ⟨store, .returning vs, frames⟩) :
    atTime (returnMachine cache fallback wm env) initial (time + frames.length) =
      .inr ⟨store, .returning vs, []⟩ := by
  induction frames generalizing time with
  | nil => simpa using hAt
  | cons f fs ih =>
      obtain ⟨b, r, rfl⟩ := hLbl f (by simp)
      have hStep : atTime (returnMachine cache fallback wm env) initial (time + 1) =
          .inr ⟨store, .returning vs, fs⟩ := by
        rw [atTime_succ, hAt]; rfl
      have hRes := ih (fun g hg => hLbl g (by simp [hg])) hStep
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes

private theorem exec_br_anyLabels {cache fallback wm env initial store ls frames level below rest frames' outer time}
    (hLbl : AnyLabelFrames frames)
    (hDrop : frames.drop level = .label 0 below rest :: frames')
    (hAt : atTime (returnMachine cache fallback wm env) initial time =
      .inr ⟨store, .running ls (.br level :: outer), frames⟩) :
    atTime (returnMachine cache fallback wm env) initial (time + level + 2) =
      .inr ⟨store, .running { ls with values := below } rest, frames'⟩ := by
  have hBr0 : atTime (returnMachine cache fallback wm env) initial (time + 1) =
      .inr ⟨store, .breaking level ls, frames⟩ := by
    rw [atTime_succ, hAt]; rfl
  have hPop : ∀ (lvl : Nat) (fs : List StructuredWasmFrame) (t : Nat),
      AnyLabelFrames fs →
      fs.drop lvl = .label 0 below rest :: frames' →
      atTime (returnMachine cache fallback wm env) initial t =
        .inr ⟨store, .breaking lvl ls, fs⟩ →
      atTime (returnMachine cache fallback wm env) initial (t + lvl + 1) =
        .inr ⟨store, .running { ls with values := below } rest, frames'⟩ := by
    intro lvl
    induction lvl with
    | zero =>
        intro fs t _ hD hT
        simp only [List.drop_zero] at hD; subst hD
        rw [Nat.add_zero, atTime_succ, hT]
        simp only [returnMachine, targetStepWithTerminal, List.take_zero, List.nil_append]
    | succ k ih =>
        intro fs t hL hD hT
        cases fs with
        | nil => simp at hD
        | cons f restFs =>
            obtain ⟨b0, r0, rfl⟩ := hL f (by simp)
            simp only [List.drop_succ_cons] at hD
            have hStep : atTime (returnMachine cache fallback wm env) initial (t + 1) =
                .inr ⟨store, .breaking k ls, restFs⟩ := by
              rw [atTime_succ, hT]; rfl
            have hRes := ih restFs (t + 1) (fun g hg => hL g (by simp [hg])) hD hStep
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes
  rw [show time + level + 2 = time + 1 + level + 1 by omega]
  exact hPop level frames (time + 1) hLbl hDrop hBr0

private theorem BudgetFrameStack.anyLabelFrames {cache fallback target hosts initial labels frames bOuter}
    (fs : BudgetFrameStack cache fallback target hosts initial labels frames bOuter) :
    AnyLabelFrames frames := by
  induction frames generalizing labels bOuter with
  | nil => intro _ h; cases h
  | cons f rest ih =>
      cases labels with
      | nil => cases fs
      | cons l ls =>
          cases l with
          | none =>
              cases f with
              | label ar below r =>
                  cases ar with
                  | zero =>
                      intro g hg
                      rcases List.mem_cons.mp hg with rfl | hIn
                      · exact ⟨below, r, rfl⟩
                      · exact ih fs g hIn
                  | succ _ => cases fs
              | loop _ _ _ _ _ | call _ _ _ _ => cases fs
          | some _ =>
              cases f with
              | label ar below r =>
                  cases ar with
                  | zero =>
                      rcases fs with ⟨_, _, _, fs', _⟩
                      intro g hg
                      rcases List.mem_cons.mp hg with rfl | hIn
                      · exact ⟨below, r, rfl⟩
                      · exact ih fs' g hIn
                  | succ _ => cases fs
              | loop _ _ _ _ _ | call _ _ _ _ => cases fs

private theorem BudgetFrameStack.lookup {cache fallback target hosts initial labels frames bOuter j level}
    (fs : BudgetFrameStack cache fallback target hosts initial labels frames bOuter)
    (hDepth : FirTalos.findLabel? labels j = some level) :
    ∃ below rest frames' bJump,
      frames.drop level = .label 0 below rest :: frames' ∧
      bJump ≤ bOuter ∧
      (∀ time' store' ls',
        store'.host.failure? = none →
        atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time' =
          .inr ⟨store', .running ls' rest, frames'⟩ →
        EndsOrCut cache fallback target hosts initial store' bJump) := by
  induction frames generalizing labels bOuter level with
  | nil =>
      cases labels with
      | nil => simp [FirTalos.findLabel?] at hDepth
      | cons _ _ => simp [BudgetFrameStack] at fs
  | cons f restF ih =>
      cases labels with
      | nil => cases fs
      | cons l ls =>
          cases l with
          | none =>
              cases f with
              | label ar below rest =>
                  cases ar with
                  | zero =>
                      simp only [FirTalos.findLabel?] at hDepth
                      cases hSub : FirTalos.findLabel? ls j with
                      | none => simp [hSub] at hDepth
                      | some level' =>
                          simp only [hSub, Option.map_some, Option.some.injEq] at hDepth
                          subst hDepth
                          obtain ⟨b2, r2, fs2, bJ, hDrop, hLe, hCont⟩ := ih fs hSub
                          exact ⟨b2, r2, fs2, bJ, hDrop, hLe, hCont⟩
                  | succ _ => cases fs
              | loop _ _ _ _ _ | call _ _ _ _ => cases fs
          | some j' =>
              cases f with
              | label ar below rest =>
                  cases ar with
                  | zero =>
                      rcases fs with ⟨bBody, bTail, hLe, fs', hCont⟩
                      simp only [FirTalos.findLabel?] at hDepth
                      cases hEq : (j'.name == j.name) with
                      | true =>
                          simp only [hEq, ↓reduceIte, Option.some.injEq] at hDepth
                          subst hDepth
                          exact ⟨below, rest, restF, bBody + bTail, rfl, hLe, hCont⟩
                      | false =>
                          simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hDepth
                          cases hSub : FirTalos.findLabel? ls j with
                          | none => simp [hSub] at hDepth
                          | some level' =>
                              simp only [hSub, Option.map_some, Option.some.injEq] at hDepth
                              subst hDepth
                              obtain ⟨b2, r2, fs2, bJ, hDrop, hLe2, hCont2⟩ := ih fs' hSub
                              exact ⟨b2, r2, fs2, bJ, hDrop, by omega, hCont2⟩
                  | succ _ => cases fs
              | loop _ _ _ _ _ | call _ _ _ _ => cases fs

private abbrev IsSimpleJumpInstr (i : Fir.Wasm.Instruction) : Prop :=
  (∃ x, i = .localGet x) ∨ (∃ x, i = .localGetObject x) ∨
    (∃ k v, i = .i32Const k v) ∨ (∃ x, i = .localSet x)

private theorem foldlM_preserves_simple {α : Type}
    (step : List Fir.Wasm.Instruction → α → Except CompileError (List Fir.Wasm.Instruction))
    (hStep : ∀ acc a out, step acc a = .ok out →
      (∀ i ∈ acc, IsSimpleJumpInstr i) → ∀ i ∈ out, IsSimpleJumpInstr i)
    (xs : List α) (acc out : List Fir.Wasm.Instruction)
    (hF : xs.foldlM step acc = .ok out)
    (hAcc : ∀ i ∈ acc, IsSimpleJumpInstr i) :
    ∀ i ∈ out, IsSimpleJumpInstr i := by
  induction xs generalizing acc with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
      rw [← hF]; exact hAcc
  | cons a rest ih =>
      simp only [List.foldlM_cons, bind, Except.bind] at hF
      cases h1 : step acc a with
      | error _ => simp [h1] at hF
      | ok acc' =>
          simp only [h1] at hF
          exact ih acc' hF (hStep acc a acc' h1 hAcc)

private theorem compileJump_prefix_atomic
    {ctx : Fir.Wasm.Context} {j : FVarId} {args : Array Spec.Arg}
    {code : List Fir.Wasm.Instruction}
    (ok : compileJump ctx j args = .ok code) :
    ∃ pre, code = pre ++ [.br j] ∧ ∀ i ∈ pre, IsSimpleJumpInstr i := by
  unfold compileJump at ok
  cases hJ : findJoinPoint? ctx.joins j with
  | none => simp [hJ, throw, throwThe, MonadExceptOf.throw] at ok
  | some jd =>
      simp only [hJ] at ok
      by_cases hArity : (args.size != jd.params.size) = true
      · simp [hArity, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
      · simp only [hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at ok
        split at ok
        · cases ok
        · rename_i argCode hArgs
          simp only [pure, Except.pure, Except.ok.injEq] at ok
          rw [← Array.foldlM_toList] at hArgs
          have hArgAll : ∀ i ∈ argCode, IsSimpleJumpInstr i := by
            refine foldlM_preserves_simple _ (fun acc pair out hS hAcc => ?_) _ [] argCode hArgs
              (fun _ h => False.elim (List.not_mem_nil h))
            cases hE : checkedJoinParamKind jd pair.1 with
            | error _ => simp [hE] at hS
            | ok expected =>
                simp only [hE] at hS
                have hCompat : ∀ (aCode : List Fir.Wasm.Instruction) (actual : AbiKind),
                    (∀ i ∈ aCode, IsSimpleJumpInstr i) →
                    (if actual.leanCompatible expected = true then pure (acc ++ aCode)
                      else match (throw (CompileError.malformed
                        "jump argument is not Lean-compatible with its join parameter ABI") :
                          Except CompileError Unit) with
                        | Except.error err => Except.error err
                        | Except.ok _ => pure (acc ++ aCode)) = Except.ok out →
                    ∀ i ∈ out, IsSimpleJumpInstr i := by
                  intro aCode actual hA hC
                  by_cases hL : actual.leanCompatible expected = true
                  · simp only [hL, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hC
                    rw [← hC]; intro i hi
                    rcases List.mem_append.mp hi with h1 | h2
                    · exact hAcc i h1
                    · exact hA i h2
                  · simp [hL, throw, throwThe, MonadExceptOf.throw] at hC
                cases hP : pair.2 with
                | erased =>
                    cases expected with
                    | object =>
                        simp only [hP, pure, Except.pure] at hS
                        exact hCompat _ _ (fun i hi => by simp at hi; subst hi; exact .inr (.inr (.inl ⟨_, _, rfl⟩))) hS
                    | _ =>
                        simp only [hP] at hS
                        cases hC : compileArg ctx .erased with
                        | error _ => simp [hC] at hS
                        | ok res =>
                            simp only [hC] at hS
                            exact hCompat res.1 res.2 (compileArg_simple hC) hS
                | fvar fv =>
                    cases expected with
                    | object =>
                        simp only [hP] at hS
                        cases hC : compileArg ctx (.fvar fv) with
                        | error _ => simp [hC] at hS
                        | ok res =>
                            simp only [hC] at hS
                            split at hS
                            · simp only [pure, Except.pure] at hS
                              exact hCompat _ _ (fun i hi => by simp at hi; subst hi; exact .inr (.inl ⟨_, rfl⟩)) hS
                            · simp only [pure, Except.pure] at hS
                              exact hCompat res.1 res.2 (compileArg_simple hC) hS
                    | _ =>
                        simp only [hP] at hS
                        cases hC : compileArg ctx (.fvar fv) with
                        | error _ => simp [hC] at hS
                        | ok res =>
                            simp only [hC] at hS
                            exact hCompat res.1 res.2 (compileArg_simple hC) hS
                | type _ hImp => nomatch hImp
          refine ⟨argCode ++ jd.params.toList.reverse.map (fun p => .localSet p.fvarId), ok.symm, ?_⟩
          intro i hi
          rcases List.mem_append.mp hi with h1 | h2
          · exact hArgAll i h1
          · rcases List.mem_map.mp h2 with ⟨p, _, rfl⟩
            exact .inr (.inr (.inr ⟨p.fvarId, rfl⟩))

private theorem resetReuseAlts_default_mem {alts : List (LCNF.Alt .impure)} {b : Nat} {fbBody : Spec.Code}
    (hAlts : ResetReuseAlts alts b) (hMem : LCNF.Alt.default fbBody ∈ alts) :
    ∃ bFb, ResetReuseBody fbBody bFb ∧ bFb ≤ b ∧ sizeOf fbBody < sizeOf alts := by
  induction alts generalizing b with
  | nil => cases hMem
  | cons a rest ih =>
      cases hAlts with
      | @ctor info arm _ bArm bRest _ _ _ more =>
          rcases List.mem_cons.mp hMem with hEq | hIn
          · cases hEq
          · obtain ⟨bFb, hRR, hLe, hSz⟩ := ih more hIn
            exact ⟨bFb, hRR, Nat.le_trans hLe (Nat.le_max_right _ _), by simp_wf; omega⟩
      | @default arm _ bArm bRest armRR more =>
          rcases List.mem_cons.mp hMem with hEq | hIn
          · cases hEq
            exact ⟨bArm, armRR, Nat.le_max_left _ _, by simp_wf; omega⟩
          · obtain ⟨bFb, hRR, hLe, hSz⟩ := ih more hIn
            exact ⟨bFb, hRR, Nat.le_trans hLe (Nat.le_max_right _ _), by simp_wf; omega⟩

private theorem ResetReuseBody.ends_or_validCut_aux
    {spell : Name → String} {src : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {initial : StructuredWasmState Host}
    (ordinary : OrdinaryTraps fallback)
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts) :
    ∀ (sz : Nat) {body : Spec.Code} {b bOuter time : Nat}
      {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
      {labels : LabelContext} {program outer : Wasm.Program}
      {frames : List StructuredWasmFrame} {store : Wasm.Store Host} {ls : Wasm.Locals},
      ResetReuseBody body b → sizeOf body ≤ sz →
      compileCode ctx body = .ok code →
      instructions src fn labels code = .ok program →
      store.host.failure? = none →
      BudgetFrameStack cache fallback target hosts initial labels frames bOuter →
      atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time =
        .inr ⟨store, .running ls (program ++ outer), frames⟩ →
      EndsOrCut cache fallback target hosts initial store (b + bOuter) := by
  intro sz
  induction sz with
  | zero =>
      intro body _ _ _ _ _ _ _ _ _ _ _ hBody hSz
      cases hBody with
      | persistent skip _ => cases skip <;> simp_all
      | _ => simp_all
  | succ sz ih =>
      intro body b bOuter time ctx code labels program outer frames store ls
        hBody hSz compiled emitted noFail fstack targetAt
      cases hBody with
      | done x =>
          rw [return_compiled compiled] at emitted
          simp only [instructions, instruction, bind, Except.bind, pure, Except.pure] at emitted
          cases hF : findFVar? (fn.params.toList ++ fn.locals.toList) x with
          | none => simp [hF, throw] at emitted
          | some idx =>
              simp only [hF, Except.ok.injEq] at emitted
              subst program
              simp only [List.cons_append, List.nil_append] at targetAt
              refine step_atomic_simple (.inl ⟨idx, rfl⟩) targetAt fun ls' hAt1 => ?_
              have hRet : atTime (returnMachine cache fallback target.wasmModule hosts.env)
                  initial (time + 1 + 1) = .inr ⟨store, .returning ls'.values, frames⟩ := by
                rw [atTime_succ, hAt1]
                simp only [returnMachine, targetStepWithTerminal]
              have hPop := exec_return_anyLabels fstack.anyLabelFrames hRet
              refine ⟨time + 1 + 1 + frames.length + 2, readReturn cache store ls'.values, ?_, .inl ?_⟩
              · rw [atTime_succ, atTime_succ, hPop]; rfl
              · unfold readReturn
                split
                · split <;> intro _ _ _ h <;> cases h
                · intro _ _ _ h; cases h
      | @literal d lit tail b' rhs scalar rest =>
          obtain ⟨vCode, rCode, hVal, hRest, rfl⟩ := compileCode_let_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          obtain ⟨k, _, _, rfl⟩ := literal_compiled rhs hVal
          have inline : ∃ v, Spec.literal (#[] : Spec.Heap .bits32) lit = .ok (#[], v) := by
            cases lit with
            | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
            | str s => exact False.elim (scalar ⟨_, .str s⟩)
            | _ => exact ⟨_, rfl⟩
          obtain ⟨_, val⟩ := inline
          obtain ⟨i, inst, c, _, _, _, rfl, push⟩ := scalar_shape (fun _ => none) scalar val hEmit1
          rw [List.append_assoc] at targetAt
          generalize physicalOfLane c.toLaneValue = lane at push
          cases push with
          | i32 =>
              simp only [List.cons_append, List.nil_append] at targetAt
              exact step_atomic_simple (.inr (.inr (.inl ⟨_, rfl⟩))) targetAt fun ls1 hAt1 =>
                step_atomic_simple (.inr (.inl ⟨i, rfl⟩)) hAt1 fun ls2 hAt2 =>
                  ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                    hRest hEmit2 noFail fstack hAt2
          | i64 =>
              simp only [List.cons_append, List.nil_append] at targetAt
              exact step_atomic_simple (.inr (.inr (.inr ⟨_, rfl⟩))) targetAt fun ls1 hAt1 =>
                step_atomic_simple (.inr (.inl ⟨i, rfl⟩)) hAt1 fun ls2 hAt2 =>
                  ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                    hRest hEmit2 noFail fstack hAt2
      | @enumCtor d info tail _ rhs tag bound _ rest =>
          obtain ⟨vCode, rCode, hVal, hRest, rfl⟩ := compileCode_let_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          obtain ⟨k, rfl⟩ := enum_compiled rhs hVal
          obtain ⟨id, dest, called, _, rfl⟩ := adapted_call_set hEmit1
          rw [List.append_assoc] at targetAt
          simp only [List.cons_append, List.nil_append] at targetAt
          have hRes := step_host_call_budget (delta := 0) (bRest := b + bOuter)
            ordinary adapted resolved called rfl (enumCtorFn_budgetSafe tag bound k) targetAt
            (fun last ls1 hNF _ hAt1 =>
              step_atomic_simple (.inr (.inl ⟨dest, rfl⟩)) hAt1 fun ls2 hAt2 =>
                ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                  hRest hEmit2 hNF fstack hAt2)
          exact EndsOrCut.mono_budget (by omega) hRes
      | @refCtor d info raw tail b' rhs ref rest =>
          obtain ⟨vCode, rCode, hVal, hRest, rfl⟩ := compileCode_let_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          obtain ⟨fieldKinds, resultKind, hVC, _⟩ := compiled_constructor rhs hVal
          rw [hVC, List.append_assoc] at hEmit1
          obtain ⟨argProg, callSetProg, hEmitArgs, hEmitCS, rfl⟩ := split_program hEmit1
          obtain ⟨id, dest, called, _, rfl⟩ := adapted_call_set hEmitCS
          have hArgsAll : ∀ i ∈ (raw.map operand).toList, IsSimpleJumpInstr i := by
            intro i hi
            rw [Array.toList_map] at hi
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
            cases a with
            | erased => exact .inr (.inr (.inl ⟨_, _, rfl⟩))
            | fvar _ => exact .inl ⟨_, rfl⟩
            | type _ hImp => nomatch hImp
          have hArgAtom := emitted_simple_all_atomic hArgsAll hEmitArgs
          rw [List.append_assoc, List.append_assoc] at targetAt
          refine step_atomic_list hArgAtom targetAt fun time1 ls1 hAt1 => ?_
          simp only [List.cons_append, List.nil_append] at hAt1
          have hRes := step_host_call_budget
            (delta := (ConstructorLayout.ofInfo info).allocationBytes + 8)
            (bRest := b' + bOuter)
            ordinary adapted resolved called rfl (refCtorFn_budgetSafe ref fieldKinds resultKind) hAt1
            (fun last ls2 hNF _ hAt2 =>
              step_atomic_simple (.inr (.inl ⟨dest, rfl⟩)) hAt2 fun ls3 hAt3 =>
                ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                  hRest hEmit2 hNF fstack hAt3)
          exact EndsOrCut.mono_budget (by omega) hRes
      | @read d tail _ kind rest =>
          obtain ⟨vCode, rCode, hVal, hRest, rfl⟩ := compileCode_let_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          obtain ⟨x, op, hRead, rfl⟩ := kind.lower hVal
          obtain ⟨ld, cs, hLd, hCS, rfl⟩ := split_read hEmit1
          obtain ⟨id, dest, called, _, rfl⟩ := adapted_call_set hCS
          obtain ⟨si, foundImp, keyImp⟩ := runtimeImport_at_of_callIndex called
          obtain ⟨host, _, picked, _⟩ := resolveHosts_runtime_at resolved foundImp keyImp
          have hSafe : HostBudgetSafe host.function 0 := by
            cases hRead with
            | object => simp [FirTalos.Concrete.hostFn?] at picked; rw [← picked]; exact objectProjFn_budgetSafe _
            | usize => simp [FirTalos.Concrete.hostFn?] at picked; rw [← picked]; exact usizeProjFn_budgetSafe _
            | shared => simp [FirTalos.Concrete.hostFn?] at picked; rw [← picked]; exact isSharedFn_budgetSafe
            | scalar =>
                simp only [FirTalos.Concrete.hostFn?] at picked
                split at picked
                · simp only [Option.some.injEq] at picked; rw [← picked]; exact scalarProjFn_budgetSafe _ _ _
                · cases picked
            | unbox k =>
                simp only [FirTalos.Concrete.hostFn?, Option.map_eq_some_iff] at picked
                obtain ⟨_, _, hEqH⟩ := picked
                rw [← hEqH]; exact unboxFn_budgetSafe _
          simp only [instructions, instruction, bind, Except.bind, pure, Except.pure] at hLd
          cases hIdx : findFVar? (fn.params.toList ++ fn.locals.toList) x with
          | none => simp [hIdx, throw, throwThe, MonadExceptOf.throw] at hLd
          | some idx =>
              simp only [hIdx, Except.ok.injEq] at hLd
              subst ld
              rw [List.append_assoc] at targetAt
              simp only [List.cons_append, List.nil_append] at targetAt
              refine step_atomic_simple (.inl ⟨idx, rfl⟩) targetAt fun ls1 hAt1 => ?_
              have hRes := step_host_call_budget (delta := 0) (bRest := b + bOuter)
                ordinary adapted resolved called picked hSafe hAt1
                (fun last ls2 hNF _ hAt2 =>
                  step_atomic_simple (.inr (.inl ⟨dest, rfl⟩)) hAt2 fun ls3 hAt3 =>
                    ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                      hRest hEmit2 hNF fstack hAt3)
              exact EndsOrCut.mono_budget (by omega) hRes
      | @inc x amount check tail _ rest =>
          obtain ⟨rCode, hRest, rfl⟩ := compileCode_inc_nonPersistent_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          have hF1 : ∃ idx callId, first = [.localGet idx, .call callId] ∧
              callIndex? src (.runtime (.inc amount check)) = some callId := by
            simp only [instructions, instruction, bind, Except.bind] at hEmit1
            cases hX : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => simp [hX, throw, throwThe, MonadExceptOf.throw] at hEmit1
            | some idx =>
                simp only [hX, pure, Except.pure] at hEmit1
                cases hC : callIndex? src (.runtime (.inc amount check)) with
                | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hEmit1
                | some cid =>
                    simp only [hC, pure, Except.pure, Except.ok.injEq] at hEmit1
                    exact ⟨idx, cid, hEmit1.symm, rfl⟩
          obtain ⟨idx, cid, rfl, called⟩ := hF1
          rw [List.append_assoc] at targetAt
          simp only [List.cons_append, List.nil_append] at targetAt
          refine step_atomic_simple (.inl ⟨idx, rfl⟩) targetAt fun ls1 hAt1 => ?_
          have hRes := step_host_call_budget (delta := 0) (bRest := b + bOuter)
            ordinary adapted resolved called rfl (incrementFn_budgetSafe amount check) hAt1
            (fun last ls2 hNF _ hAt2 =>
              ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                hRest hEmit2 hNF fstack hAt2)
          exact EndsOrCut.mono_budget (by omega) hRes
      | @dec x amount check known tail _ rest =>
          obtain ⟨rCode, hRest, rfl⟩ := compileCode_dec_nonPersistent_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          have hF1 : ∃ idx callId, first = [.localGet idx, .call callId] ∧
              callIndex? src (.runtime (.dec amount check known)) = some callId := by
            simp only [instructions, instruction, bind, Except.bind] at hEmit1
            cases hX : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => simp [hX, throw, throwThe, MonadExceptOf.throw] at hEmit1
            | some idx =>
                simp only [hX, pure, Except.pure] at hEmit1
                cases hC : callIndex? src (.runtime (.dec amount check known)) with
                | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hEmit1
                | some cid =>
                    simp only [hC, pure, Except.pure, Except.ok.injEq] at hEmit1
                    exact ⟨idx, cid, hEmit1.symm, rfl⟩
          obtain ⟨idx, cid, rfl, called⟩ := hF1
          rw [List.append_assoc] at targetAt
          simp only [List.cons_append, List.nil_append] at targetAt
          refine step_atomic_simple (.inl ⟨idx, rfl⟩) targetAt fun ls1 hAt1 => ?_
          have hRes := step_host_call_budget (delta := 0) (bRest := b + bOuter)
            ordinary adapted resolved called rfl (decrementFn_budgetSafe amount check known) hAt1
            (fun last ls2 hNF _ hAt2 =>
              ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                hRest hEmit2 hNF fstack hAt2)
          exact EndsOrCut.mono_budget (by omega) hRes
      | @persistent _ tail _ skip rest =>
          rw [Elided.lower skip] at compiled
          have hLt : sizeOf tail < sizeOf body := by
            cases skip <;> simp_wf
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hSz))
            compiled emitted noFail fstack targetAt
      | @oset x i arg tail _ rest =>
          obtain ⟨argCode, fk, rCode, hArg, hRest, rfl⟩ := compileCode_oset_inv compiled
          obtain ⟨p1, pRest, hE1, hER, rfl⟩ := split_program emitted
          obtain ⟨pPre, pCall, hEPre, hECall, rfl⟩ := split_program hE1
          have hPreSimple : ∀ inst ∈ (.localGet x :: argCode),
              (∃ y, inst = .localGet y) ∨ (∃ y, inst = .localGetObject y) ∨
              (∃ k v, inst = .i32Const k v) ∨ (∃ y, inst = .localSet y) := by
            intro inst hi
            rcases List.mem_cons.mp hi with rfl | hIn
            · exact .inl ⟨x, rfl⟩
            · exact compileArg_simple hArg inst hIn
          have hPreAtom := emitted_simple_all_atomic hPreSimple hEPre
          have hCallForm : ∃ cid, pCall = [.call cid] ∧
              callIndex? src (.runtime (.objectSet i fk)) = some cid := by
            simp only [instructions, instruction, bind, Except.bind] at hECall
            cases hC : callIndex? src (.runtime (.objectSet i fk)) with
            | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hECall
            | some cid =>
                simp only [hC, pure, Except.pure, Except.ok.injEq] at hECall
                exact ⟨cid, hECall.symm, rfl⟩
          obtain ⟨cid, rfl, called⟩ := hCallForm
          obtain ⟨si, foundImp, keyImp⟩ := runtimeImport_at_of_callIndex called
          obtain ⟨host, _, picked, _⟩ := resolveHosts_runtime_at resolved foundImp keyImp
          have hSafe : HostBudgetSafe host.function 0 := by
            cases fk <;> simp [FirTalos.Concrete.hostFn?] at picked
            all_goals (rw [← picked]; exact objectSetFn_budgetSafe i _)
          rw [List.append_assoc, List.append_assoc] at targetAt
          refine step_atomic_list hPreAtom targetAt fun time1 ls1 hAt1 => ?_
          simp only [List.cons_append, List.nil_append] at hAt1
          have hRes := step_host_call_budget (delta := 0) (bRest := b + bOuter)
            ordinary adapted resolved called picked hSafe hAt1
            (fun last ls2 hNF _ hAt2 =>
              ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                hRest hER hNF fstack hAt2)
          exact EndsOrCut.mono_budget (by omega) hRes
      | @uset x i y tail _ rest =>
          obtain ⟨rCode, hRest, rfl⟩ := compileCode_uset_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          have hF1 : ∃ i1 i2 cid, first = [.localGet i1, .localGet i2, .call cid] ∧
              callIndex? src (.runtime (.usizeSet i)) = some cid := by
            simp only [instructions, instruction, bind, Except.bind] at hEmit1
            cases h1 : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => simp [h1, throw, throwThe, MonadExceptOf.throw] at hEmit1
            | some i1 =>
                simp only [h1, pure, Except.pure] at hEmit1
                cases h2 : findFVar? (fn.params.toList ++ fn.locals.toList) y with
                | none => simp [h2, throw, throwThe, MonadExceptOf.throw] at hEmit1
                | some i2 =>
                    simp only [h2, pure, Except.pure] at hEmit1
                    cases hC : callIndex? src (.runtime (.usizeSet i)) with
                    | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hEmit1
                    | some cid =>
                        simp only [hC, pure, Except.pure, Except.ok.injEq] at hEmit1
                        exact ⟨i1, i2, cid, hEmit1.symm, rfl⟩
          obtain ⟨i1, i2, cid, rfl, called⟩ := hF1
          rw [List.append_assoc] at targetAt
          simp only [List.cons_append, List.nil_append] at targetAt
          refine step_atomic_simple (.inl ⟨i1, rfl⟩) targetAt fun ls1 hAt1 =>
            step_atomic_simple (.inl ⟨i2, rfl⟩) hAt1 fun ls2 hAt2 => ?_
          have hRes := step_host_call_budget (delta := 0) (bRest := b + bOuter)
            ordinary adapted resolved called rfl (usizeSetFn_budgetSafe i) hAt2
            (fun last ls3 hNF _ hAt3 =>
              ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                hRest hEmit2 hNF fstack hAt3)
          exact EndsOrCut.mono_budget (by omega) hRes
      | @sset x width offset y ty tail _ rest =>
          obtain ⟨fk, rCode, _, hRest, rfl⟩ := compileCode_sset_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          have hF1 : ∃ i1 i2 cid, first = [.localGet i1, .localGet i2, .call cid] ∧
              callIndex? src (.runtime (.scalarSet width offset fk)) = some cid := by
            simp only [instructions, instruction, bind, Except.bind] at hEmit1
            cases h1 : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => simp [h1, throw, throwThe, MonadExceptOf.throw] at hEmit1
            | some i1 =>
                simp only [h1, pure, Except.pure] at hEmit1
                cases h2 : findFVar? (fn.params.toList ++ fn.locals.toList) y with
                | none => simp [h2, throw, throwThe, MonadExceptOf.throw] at hEmit1
                | some i2 =>
                    simp only [h2, pure, Except.pure] at hEmit1
                    cases hC : callIndex? src (.runtime (.scalarSet width offset fk)) with
                    | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hEmit1
                    | some cid =>
                        simp only [hC, pure, Except.pure, Except.ok.injEq] at hEmit1
                        exact ⟨i1, i2, cid, hEmit1.symm, rfl⟩
          obtain ⟨i1, i2, cid, rfl, called⟩ := hF1
          obtain ⟨si, foundImp, keyImp⟩ := runtimeImport_at_of_callIndex called
          obtain ⟨host, _, picked, _⟩ := resolveHosts_runtime_at resolved foundImp keyImp
          have hSafe : HostBudgetSafe host.function 0 := by
            simp only [FirTalos.Concrete.hostFn?] at picked
            split at picked
            · simp only [Option.some.injEq] at picked; rw [← picked]; exact scalarSetFn_budgetSafe width offset _
            · cases picked
          rw [List.append_assoc] at targetAt
          simp only [List.cons_append, List.nil_append] at targetAt
          refine step_atomic_simple (.inl ⟨i1, rfl⟩) targetAt fun ls1 hAt1 =>
            step_atomic_simple (.inl ⟨i2, rfl⟩) hAt1 fun ls2 hAt2 => ?_
          have hRes := step_host_call_budget (delta := 0) (bRest := b + bOuter)
            ordinary adapted resolved called picked hSafe hAt2
            (fun last ls3 hNF _ hAt3 =>
              ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                hRest hEmit2 hNF fstack hAt3)
          exact EndsOrCut.mono_budget (by omega) hRes
      | @setTag x tag tail _ rest =>
          obtain ⟨rCode, hRest, rfl⟩ := compileCode_setTag_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          have hF1 : ∃ idx cid, first = [.localGet idx, .call cid] ∧
              callIndex? src (.runtime (.setTag tag)) = some cid := by
            simp only [instructions, instruction, bind, Except.bind] at hEmit1
            cases h1 : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => simp [h1, throw, throwThe, MonadExceptOf.throw] at hEmit1
            | some idx =>
                simp only [h1, pure, Except.pure] at hEmit1
                cases hC : callIndex? src (.runtime (.setTag tag)) with
                | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hEmit1
                | some cid =>
                    simp only [hC, pure, Except.pure, Except.ok.injEq] at hEmit1
                    exact ⟨idx, cid, hEmit1.symm, rfl⟩
          obtain ⟨idx, cid, rfl, called⟩ := hF1
          rw [List.append_assoc] at targetAt
          simp only [List.cons_append, List.nil_append] at targetAt
          refine step_atomic_simple (.inl ⟨idx, rfl⟩) targetAt fun ls1 hAt1 => ?_
          have hRes := step_host_call_budget (delta := 0) (bRest := b + bOuter)
            ordinary adapted resolved called rfl (setTagFn_budgetSafe tag) hAt1
            (fun last ls2 hNF _ hAt2 =>
              ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                hRest hEmit2 hNF fstack hAt2)
          exact EndsOrCut.mono_budget (by omega) hRes
      | @del x tail _ rest =>
          obtain ⟨rCode, hRest, rfl⟩ := compileCode_del_inv compiled
          obtain ⟨first, last, hEmit1, hEmit2, rfl⟩ := split_program emitted
          have hF1 : ∃ idx cid, first = [.localGet idx, .call cid] ∧
              callIndex? src (.runtime .delete) = some cid := by
            simp only [instructions, instruction, bind, Except.bind] at hEmit1
            cases h1 : findFVar? (fn.params.toList ++ fn.locals.toList) x with
            | none => simp [h1, throw, throwThe, MonadExceptOf.throw] at hEmit1
            | some idx =>
                simp only [h1, pure, Except.pure] at hEmit1
                cases hC : callIndex? src (.runtime .delete) with
                | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hEmit1
                | some cid =>
                    simp only [hC, pure, Except.pure, Except.ok.injEq] at hEmit1
                    exact ⟨idx, cid, hEmit1.symm, rfl⟩
          obtain ⟨idx, cid, rfl, called⟩ := hF1
          rw [List.append_assoc] at targetAt
          simp only [List.cons_append, List.nil_append] at targetAt
          refine step_atomic_simple (.inl ⟨idx, rfl⟩) targetAt fun ls1 hAt1 => ?_
          have hRes := step_host_call_budget (delta := 0) (bRest := b + bOuter)
            ordinary adapted resolved called rfl deleteFn_budgetSafe hAt1
            (fun last ls2 hNF _ hAt2 =>
              ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
                hRest hEmit2 hNF fstack hAt2)
          exact EndsOrCut.mono_budget (by omega) hRes
      | @casesUInt8 cs _ altsOk =>
          have hAdapted : CodeAdapted ctx src fn labels (.cases cs) program :=
            ⟨code, compiled, emitted⟩
          obtain ⟨fb, hFbComp, hChain⟩ := CodeAdapted.cases_eq hAdapted
          obtain ⟨fb', hFbComp', hChainComp⟩ := compileCode_cases_inv compiled
          have hFbEq : fb' = fb := Except.ok.inj (hFbComp'.symm.trans hFbComp)
          subst hFbEq
          have hAltsLt : sizeOf cs.alts.toList < sizeOf (LCNF.Code.cases cs) := by
            cases cs with
            | mk _ _ _ altsArr =>
                cases altsArr with
                | mk l => change sizeOf l < _; simp_wf; omega
          have hAltsSz : sizeOf cs.alts.toList ≤ sz :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hAltsLt hSz)
          have hAltsWalk : ∀ {alts : List (LCNF.Alt .impure)} {bA bFb : Nat}
              (hA : ResetReuseAlts alts bA),
              sizeOf alts ≤ sz →
              ((fb' = [.unreachable] ∧ bFb = 0) ∨
                ∃ fbBody, ResetReuseBody fbBody bFb ∧ sizeOf fbBody ≤ sz ∧ compileCode ctx fbBody = .ok fb') →
              ∀ {timeA : Nat} {codeA : List Fir.Wasm.Instruction}
                {labelsA : LabelContext} {programA outerA : Wasm.Program}
                {framesA : List StructuredWasmFrame} {storeA : Wasm.Store Host} {lsA : Wasm.Locals},
                compileCaseChain ctx cs.discr alts fb' = .ok codeA →
                CaseChainAdapted ctx src fn labelsA cs.discr alts fb' programA →
                storeA.host.failure? = none →
                BudgetFrameStack cache fallback target hosts initial labelsA framesA bOuter →
                atTime (returnMachine cache fallback target.wasmModule hosts.env) initial timeA =
                  .inr ⟨storeA, .running lsA (programA ++ outerA), framesA⟩ →
                EndsOrCut cache fallback target hosts initial storeA (max bA bFb + bOuter) := by
            intro alts
            induction alts with
            | nil =>
                intro bA bFb hA _ hFb timeA _ labelsA programA outerA framesA storeA lsA
                  _ hChainA noFailA fstackA targetAtA
                cases hA
                have hEmitA := CaseChainAdapted.nil_eq hChainA
                rcases hFb with ⟨rfl, rfl⟩ | ⟨fbBody, hFbRR, hFbSz, hFbC⟩
                · simp only [instructions, instruction, bind, Except.bind, pure, Except.pure,
                    Except.ok.injEq] at hEmitA
                  subst hEmitA
                  simp only [List.cons_append, List.nil_append] at targetAtA
                  refine ⟨timeA + 1, classifyHeapTrap (viewEvents id) fallback timeA storeA, ?_, .inl ?_⟩
                  · rw [atTime_succ, targetAtA]
                    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                      Wasm.execOne.eq_def]
                  · intro tr w ev
                    simp only [classifyHeapTrap, noFailA]
                    exact ordinary timeA storeA tr w ev
                · have hRes := ih hFbRR hFbSz hFbC hEmitA noFailA fstackA targetAtA
                  exact EndsOrCut.mono_budget (by omega) hRes
            | cons alt rest ihMore =>
                intro bA bFb hA hASz hFb timeA codeA labelsA programA outerA framesA storeA lsA
                  hChainCompA hChainA noFailA fstackA targetAtA
                cases hA with
                | @default armCode _ bArm bRest armRR moreRR =>
                    have hRestChain := CaseChainAdapted.default_eq hChainA
                    have hRestComp : compileCaseChain ctx cs.discr rest fb' = .ok codeA := by
                      change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx cs.discr)
                        cs.discr (.default armCode :: rest) fb' = .ok codeA at hChainCompA
                      rw [compileCaseChainWithM.eq_def] at hChainCompA
                      exact hChainCompA
                    have hRes := ihMore moreRR (Nat.le_trans (by simp_wf) hASz) hFb hRestComp hRestChain
                      noFailA fstackA targetAtA
                    exact EndsOrCut.mono_budget (by omega) hRes
                | @ctor info armCode _ bArm bRest fit tag armRR moreRR =>
                    have hArmSz : sizeOf armCode ≤ sz := Nat.le_trans (by simp_wf; omega) hASz
                    have hRestSz : sizeOf rest ≤ sz := Nat.le_trans (by simp_wf) hASz
                    cases hMode : caseDiscriminatorMode ctx cs.discr with
                    | scalarUInt8 =>
                        obtain ⟨thenProg, elseProg, discrIdx, ⟨thenCode, hThenComp, hThenEmit⟩,
                          hElseChain, hDiscrIdx, rfl⟩ :=
                          CaseChainAdapted.scalarUInt8Constructor_eq hMode fit hChainA
                        have hElseComp : ∃ elseCode, compileCaseChain ctx cs.discr rest fb' = .ok elseCode := by
                          change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx cs.discr)
                            cs.discr (.ctorAlt info armCode :: rest) fb' = .ok codeA at hChainCompA
                          rw [compileCaseChainWithM.eq_def] at hChainCompA
                          simp only [caseConstructorTagFits, hMode, fit, ↓reduceIte, hThenComp,
                            bind, Except.bind] at hChainCompA
                          cases hEC : compileCaseChainWithM (compileCode ctx) .scalarUInt8 cs.discr rest fb' with
                          | error _ => simp [hEC] at hChainCompA
                          | ok ec =>
                              refine ⟨ec, ?_⟩
                              change compileCaseChainWithM (compileCode ctx)
                                (caseDiscriminatorMode ctx cs.discr) cs.discr rest fb' = .ok ec
                              simpa [hMode] using hEC
                        obtain ⟨elseCode, hElseComp⟩ := hElseComp
                        simp only [List.cons_append, List.nil_append] at targetAtA
                        refine step_atomic_simple (.inl ⟨discrIdx, rfl⟩) targetAtA fun ls1 hAt1 =>
                          step_atomic_simple (.inr (.inr (.inl ⟨UInt32.ofNat info.cidx, rfl⟩))) hAt1 fun ls2 hAt2 => ?_
                        cases hVals : ls2.values with
                        | nil =>
                            apply endsOrCut_goesWrong (t := timeA + 1 + 1 + 1) (tr := storeA.host.runtime.trace)
                            rw [atTime_succ, hAt2]
                            simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                              Wasm.execOne.eq_def, hVals]
                        | cons v1 vs1 =>
                            cases v1 with
                            | i32 w1 =>
                                cases vs1 with
                                | nil =>
                                    apply endsOrCut_goesWrong (t := timeA + 1 + 1 + 1) (tr := storeA.host.runtime.trace)
                                    rw [atTime_succ, hAt2]
                                    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
                                      Wasm.execOne.eq_def, hVals]
                                | cons v2 vs2 =>
                                    cases v2 with
                                    | i32 w2 =>
                                        have hAt3 : atTime (returnMachine cache fallback target.wasmModule hosts.env)
                                            initial (timeA + 1 + 1 + 1) =
                                            .inr ⟨storeA, .running { ls2 with
                                              values := .i32 (if w2 = w1 then 1 else 0) :: vs2 }
                                              (.iff 0 0 thenProg elseProg [] [] :: outerA), framesA⟩ := by
                                          rw [atTime_succ, hAt2]
                                          simp only [returnMachine, targetStepWithTerminal, hostedAtomic,
                                            ↓reduceIte, Wasm.execOne.eq_def, hVals]
                                        by_cases hEq : w2 = w1
                                        · have hAt4 : atTime (returnMachine cache fallback target.wasmModule hosts.env)
                                              initial (timeA + 1 + 1 + 1 + 1) =
                                              .inr ⟨storeA, .running { ls2 with values := vs2 } (thenProg ++ []),
                                                .label 0 vs2 outerA :: framesA⟩ := by
                                            rw [atTime_succ, hAt3]
                                            have hOneNe : (1 : UInt32) ≠ 0 := by decide
                                            simp only [returnMachine, targetStepWithTerminal, hEq, ↓reduceIte,
                                              hOneNe, List.drop_zero, List.append_nil]
                                          have hFS' : BudgetFrameStack cache fallback target hosts initial
                                              (none :: labelsA) (.label 0 vs2 outerA :: framesA) bOuter := fstackA
                                          have hRes := ih (outer := []) armRR hArmSz
                                            hThenComp hThenEmit noFailA hFS' hAt4
                                          exact EndsOrCut.mono_budget (by omega) hRes
                                        · have hAt4 : atTime (returnMachine cache fallback target.wasmModule hosts.env)
                                              initial (timeA + 1 + 1 + 1 + 1) =
                                              .inr ⟨storeA, .running { ls2 with values := vs2 } (elseProg ++ []),
                                                .label 0 vs2 outerA :: framesA⟩ := by
                                            rw [atTime_succ, hAt3]
                                            simp only [returnMachine, targetStepWithTerminal, hEq,
                                              ↓reduceIte, List.drop_zero, List.append_nil]
                                          have hFS' : BudgetFrameStack cache fallback target hosts initial
                                              (none :: labelsA) (.label 0 vs2 outerA :: framesA) bOuter := fstackA
                                          have hRes := ihMore moreRR hRestSz hFb (outerA := [])
                                            hElseComp hElseChain noFailA hFS' hAt4
                                          exact EndsOrCut.mono_budget (by omega) hRes
                                    | _ =>
                                        apply endsOrCut_goesWrong (t := timeA + 1 + 1 + 1) (tr := storeA.host.runtime.trace)
                                        rw [atTime_succ, hAt2]
                                        simp only [returnMachine, targetStepWithTerminal, hostedAtomic,
                                          ↓reduceIte, Wasm.execOne.eq_def, hVals]
                            | _ =>
                                apply endsOrCut_goesWrong (t := timeA + 1 + 1 + 1) (tr := storeA.host.runtime.trace)
                                rw [atTime_succ, hAt2]
                                simp only [returnMachine, targetStepWithTerminal, hostedAtomic,
                                  ↓reduceIte, Wasm.execOne.eq_def, hVals]
                    | objectTag =>
                        have hFits64 : constructorTagFitsUInt64 info = true := by
                          unfold constructorTagFitsUInt8 at fit; unfold constructorTagFitsUInt64
                          have : UInt8.size = 256 := rfl
                          have : UInt64.size = 18446744073709551616 := rfl
                          simp only [decide_eq_true_eq] at fit ⊢; omega
                        obtain ⟨thenProg, elseProg, discrIdx, getTagIdx, ⟨thenCode, hThenComp, hThenEmit⟩,
                          hElseChain, hDiscrIdx, hGetTagIdx, rfl⟩ :=
                          CaseChainAdapted.objectConstructor_eq hMode hFits64 hChainA
                        have hElseComp : ∃ elseCode, compileCaseChain ctx cs.discr rest fb' = .ok elseCode := by
                          change compileCaseChainWithM (compileCode ctx) (caseDiscriminatorMode ctx cs.discr)
                            cs.discr (.ctorAlt info armCode :: rest) fb' = .ok codeA at hChainCompA
                          rw [compileCaseChainWithM.eq_def] at hChainCompA
                          simp only [caseConstructorTagFits, hMode, hFits64, ↓reduceIte, hThenComp,
                            bind, Except.bind] at hChainCompA
                          cases hEC : compileCaseChainWithM (compileCode ctx) .objectTag cs.discr rest fb' with
                          | error _ => simp [hEC] at hChainCompA
                          | ok ec =>
                              refine ⟨ec, ?_⟩
                              change compileCaseChainWithM (compileCode ctx)
                                (caseDiscriminatorMode ctx cs.discr) cs.discr rest fb' = .ok ec
                              simpa [hMode] using hEC
                        obtain ⟨elseCode, hElseComp⟩ := hElseComp
                        simp only [List.cons_append, List.nil_append] at targetAtA
                        refine step_atomic_simple (.inl ⟨discrIdx, rfl⟩) targetAtA fun ls1 hAt1 => ?_
                        have hRes := step_host_call_budget (delta := 0) (bRest := max (max bArm bRest) bFb + bOuter)
                          ordinary adapted resolved hGetTagIdx rfl getTagFn_budgetSafe hAt1
                          (fun last ls2 hNF _ hAt2 =>
                            step_atomic_simple (.inr (.inr (.inr ⟨UInt64.ofNat info.cidx, rfl⟩))) hAt2 fun ls3 hAt3 => by
                              cases hVals : ls3.values with
                              | nil =>
                                  apply endsOrCut_goesWrong (t := timeA + 1 + 1 + 1 + 1) (tr := last.host.runtime.trace)
                                  rw [atTime_succ, hAt3]
                                  simp only [returnMachine, targetStepWithTerminal, hostedAtomic,
                                    ↓reduceIte, Wasm.execOne.eq_def, hVals]
                              | cons v1 vs1 =>
                                  cases v1 with
                                  | i64 w1 =>
                                      cases vs1 with
                                      | nil =>
                                          apply endsOrCut_goesWrong (t := timeA + 1 + 1 + 1 + 1) (tr := last.host.runtime.trace)
                                          rw [atTime_succ, hAt3]
                                          simp only [returnMachine, targetStepWithTerminal, hostedAtomic,
                                            ↓reduceIte, Wasm.execOne.eq_def, hVals]
                                      | cons v2 vs2 =>
                                          cases v2 with
                                          | i64 w2 =>
                                              have hAt4 : atTime (returnMachine cache fallback target.wasmModule hosts.env)
                                                  initial (timeA + 1 + 1 + 1 + 1) =
                                                  .inr ⟨last, .running { ls3 with
                                                    values := .i32 (if w2 = w1 then 1 else 0) :: vs2 }
                                                    (.iff 0 0 thenProg elseProg [] [] :: outerA), framesA⟩ := by
                                                rw [atTime_succ, hAt3]
                                                simp only [returnMachine, targetStepWithTerminal, hostedAtomic,
                                                  ↓reduceIte, Wasm.execOne.eq_def, hVals]
                                              by_cases hEq : w2 = w1
                                              · have hAt5 : atTime (returnMachine cache fallback target.wasmModule hosts.env)
                                                    initial (timeA + 1 + 1 + 1 + 1 + 1) =
                                                    .inr ⟨last, .running { ls3 with values := vs2 } (thenProg ++ []),
                                                      .label 0 vs2 outerA :: framesA⟩ := by
                                                  rw [atTime_succ, hAt4]
                                                  have hOneNe : (1 : UInt32) ≠ 0 := by decide
                                                  simp only [returnMachine, targetStepWithTerminal, hEq, ↓reduceIte,
                                                    hOneNe, List.drop_zero, List.append_nil]
                                                have hFS' : BudgetFrameStack cache fallback target hosts initial
                                                    (none :: labelsA) (.label 0 vs2 outerA :: framesA) bOuter := fstackA
                                                have hA' := ih (outer := []) armRR hArmSz
                                                  hThenComp hThenEmit hNF hFS' hAt5
                                                exact EndsOrCut.mono_budget (by omega) hA'
                                              · have hAt5 : atTime (returnMachine cache fallback target.wasmModule hosts.env)
                                                    initial (timeA + 1 + 1 + 1 + 1 + 1) =
                                                    .inr ⟨last, .running { ls3 with values := vs2 } (elseProg ++ []),
                                                      .label 0 vs2 outerA :: framesA⟩ := by
                                                  rw [atTime_succ, hAt4]
                                                  simp only [returnMachine, targetStepWithTerminal, hEq,
                                                    ↓reduceIte, List.drop_zero, List.append_nil]
                                                have hFS' : BudgetFrameStack cache fallback target hosts initial
                                                    (none :: labelsA) (.label 0 vs2 outerA :: framesA) bOuter := fstackA
                                                have hE' := ihMore moreRR hRestSz hFb (outerA := [])
                                                  hElseComp hElseChain hNF hFS' hAt5
                                                exact EndsOrCut.mono_budget (by omega) hE'
                                          | _ =>
                                              apply endsOrCut_goesWrong (t := timeA + 1 + 1 + 1 + 1) (tr := last.host.runtime.trace)
                                              rw [atTime_succ, hAt3]
                                              simp only [returnMachine, targetStepWithTerminal, hostedAtomic,
                                                ↓reduceIte, Wasm.execOne.eq_def, hVals]
                                  | _ =>
                                      apply endsOrCut_goesWrong (t := timeA + 1 + 1 + 1 + 1) (tr := last.host.runtime.trace)
                                      rw [atTime_succ, hAt3]
                                      simp only [returnMachine, targetStepWithTerminal, hostedAtomic,
                                        ↓reduceIte, Wasm.execOne.eq_def, hVals])
                        exact EndsOrCut.mono_budget (by omega) hRes
          unfold compileCaseFallback compileCaseFallbackWithM at hFbComp'
          cases hFind : cs.alts.toList.find? isDefaultAlt with
          | none =>
              simp only [hFind, pure, Except.pure, Except.ok.injEq] at hFbComp'
              have hRes := hAltsWalk (bFb := 0) altsOk hAltsSz (.inl ⟨hFbComp'.symm, rfl⟩)
                hChainComp hChain noFail fstack targetAt
              exact EndsOrCut.mono_budget (by omega) hRes
          | some foundAlt =>
              cases foundAlt with
              | alt _ _ _ hImp => nomatch hImp
              | ctorAlt _ _ =>
                  simp only [hFind, pure, Except.pure, Except.ok.injEq] at hFbComp'
                  have hRes := hAltsWalk (bFb := 0) altsOk hAltsSz (.inl ⟨hFbComp'.symm, rfl⟩)
                    hChainComp hChain noFail fstack targetAt
                  exact EndsOrCut.mono_budget (by omega) hRes
              | default fbBody =>
                  simp only [hFind] at hFbComp'
                  have hMem : LCNF.Alt.default fbBody ∈ cs.alts.toList := List.mem_of_find?_eq_some hFind
                  obtain ⟨bFb, hFbRR, hFbLe, hFbLt⟩ := resetReuseAlts_default_mem altsOk hMem
                  have hRes := hAltsWalk (bFb := bFb) altsOk hAltsSz
                    (.inr ⟨fbBody, hFbRR, Nat.le_trans (Nat.le_of_lt hFbLt) hAltsSz, hFbComp'⟩)
                    hChainComp hChain noFail fstack targetAt
                  exact EndsOrCut.mono_budget (by omega) hRes
      | @jp jd k bBody bCont _ bodyRR contRR =>
          obtain ⟨blockCode, bodyCode, hEntryComp, hBodyComp, rfl⟩ := compileCode_jp_inv compiled
          change instructions src fn labels ([.block jd.fvarId blockCode] ++ bodyCode) = .ok program at emitted
          obtain ⟨blockWrap, bodyProg, hWrapEmit, hBodyEmit, rfl⟩ := split_program emitted
          have hBlockForm : ∃ blockProg,
              instructions src fn (some jd.fvarId :: labels) blockCode = .ok blockProg ∧
              blockWrap = [.block 0 0 blockProg [] []] := by
            simp only [instructions, instruction, bind, Except.bind] at hWrapEmit
            cases hB : instructions src fn (some jd.fvarId :: labels) blockCode with
            | error _ => simp [hB] at hWrapEmit
            | ok bp =>
                simp only [hB, pure, Except.pure, Except.ok.injEq] at hWrapEmit
                exact ⟨bp, rfl, hWrapEmit.symm⟩
          obtain ⟨blockProg, hBlockEmit, rfl⟩ := hBlockForm
          rw [List.append_assoc] at targetAt
          simp only [List.cons_append, List.nil_append] at targetAt
          have hEnter : atTime (returnMachine cache fallback target.wasmModule hosts.env)
              initial (time + 1) =
              .inr ⟨store, .running ls (blockProg ++ []),
                .label 0 ls.values (bodyProg ++ outer) :: frames⟩ := by
            rw [atTime_succ, targetAt]
            simp only [returnMachine, targetStepWithTerminal, List.drop_zero, List.append_nil]
          let joinCtx : Fir.Wasm.Context := { ctx with joins := (jd.fvarId, jd) :: ctx.joins }
          have hFS' : BudgetFrameStack cache fallback target hosts initial
              (some jd.fvarId :: labels)
              (.label 0 ls.values (bodyProg ++ outer) :: frames) (bBody + bOuter) :=
            ⟨bBody, bOuter, Nat.le_refl _, fstack,
              fun time' store' ls' hNF' hAt' =>
                ih (ctx := joinCtx) bodyRR
                  (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
                    (by cases jd with | mk _ _ _ _ v => change sizeOf v < _; simp_wf; omega) hSz))
                  hBodyComp hBodyEmit hNF' fstack hAt'⟩
          have hRes := ih (ctx := joinCtx) (outer := []) contRR
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hEntryComp hBlockEmit noFail hFS' hEnter
          exact EndsOrCut.mono_budget (by omega) hRes
      | @jmp j args =>
          have hJump := compileCode_jmp_inv compiled
          obtain ⟨pre, rfl, hPreSimple⟩ := compileJump_prefix_atomic hJump
          obtain ⟨preProg, brProg, hPreEmit, hBrEmit, rfl⟩ := split_program emitted
          have hPreAtom := emitted_simple_all_atomic hPreSimple hPreEmit
          have hBrForm : ∃ level, FirTalos.findLabel? labels j = some level ∧ brProg = [.br level] := by
            simp only [instructions, instruction, bind, Except.bind] at hBrEmit
            cases hD : FirTalos.findLabel? labels j with
            | none => simp [hD, throw] at hBrEmit
            | some level =>
                simp only [hD, pure, Except.pure, Except.ok.injEq] at hBrEmit
                exact ⟨level, rfl, hBrEmit.symm⟩
          obtain ⟨level, hDepth, rfl⟩ := hBrForm
          rw [List.append_assoc] at targetAt
          refine step_atomic_list hPreAtom targetAt fun time1 ls1 hAt1 => ?_
          simp only [List.cons_append, List.nil_append] at hAt1
          obtain ⟨below, restF, frames', bJump, hDrop, hLe, hCont⟩ := fstack.lookup hDepth
          have hBrStep := exec_br_anyLabels fstack.anyLabelFrames hDrop hAt1
          exact EndsOrCut.mono_budget (by omega) (hCont _ _ _ noFail hBrStep)

/-- Every `ResetReuseBody` at a regular entry either terminates without
exhaustion or reaches a genuine `ValidCut` whose heap cursor violates the static
allocation budget `b`. Holds even when the source faults on malformed input. -/
theorem ResetReuseBody.ends_or_validCut
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {decl : Spec.Decl} {body : Spec.Code} {b : Nat}
    {hosts : FirTalos.Concrete.ResolvedHosts} {init : TargetInit}
    (chain : ResetReuseBody body b)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt)) :
    ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out →
      (∀ tr w ev, out ≠ .exhausted tr w ev) ∨
      (∃ tr w ev, out = .exhausted tr w ev ∧
        (hostedModel services).ValidCut tgt art.artifact art.exportSymbol init tr w ev ∧
        wordModulus < init.state.mem.heapCursor + b) := by
  obtain ⟨_, _, f, selected, translated⟩ := compiled_function art
  have lower := chain.lowered art accepted found regular isCode
  have unique := checkedModule_declarationParams_nodup (accepted_start accepted).1 found
  obtain ⟨_, compiled⟩ := regular_lower unique isCode lower
  unfold FirTalos.function at translated
  cases prog : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
      art.exportSymbol.symbolicFunction.body with
  | error => simp [prog, bind, Except.bind] at translated
  | ok code =>
      simp [prog, bind, Except.bind, pure, Except.pure] at translated
      let store0 := entryStore art.artifact init (services.externals tgt)
      have hAt0 : atTime (returnMachine (fun _ => init.state.caches) (services.trap tgt)
          art.artifact.adapted.wasmModule hosts.env) (entryFrame store0 f init) 0 =
          .inr ⟨store0, .running (entryLocals f init)
            (code ++ functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction), []⟩ := by
        simp [atTime, entryFrame, ← translated]
      have hRes := ResetReuseBody.ends_or_validCut_aux
        (cache := fun _ => init.state.caches) (fallback := services.trap tgt)
        (initial := entryFrame store0 f init) ordinary art.artifact.adaptedFromSource resolved
        (sizeOf body) (bOuter := 0) (time := 0)
        (outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction)
        (frames := []) chain (Nat.le_refl _) compiled prog rfl trivial hAt0
      intro out run
      rcases hRes with ⟨t, rawOut, hTerm, hNo | ⟨fAt, rawTr, w, ev, cut, hIdx, hEq, hCl, hLive, hGt⟩⟩
      · rw [hostedModel.behaves_empty services tgt art resolved empty,
          localBehaves_iff_terminal resolved selected hTerm] at run
        subst run
        left
        intro tr w ev hExh
        cases rawOut with
        | exhausted t z e => exact hNo t z e rfl
        | reacts events =>
          simp only [filterMapEvents] at hExh
          split at hExh <;> contradiction
        | _ => cases hExh
      · rw [hostedModel.behaves_empty services tgt art resolved empty,
          localBehaves_iff_terminal resolved selected hTerm] at run
        subst run
        rw [hEq]
        right
        refine ⟨rawTr.filterMap (services.observe tgt), w, ev, by simp [filterMapEvents, keepHost], ?_, ?_⟩
        · refine ⟨by simp [initializeInstance_empty empty, entryStore, initialStore, initialHost], ?_, ?_⟩
          · intro hosts' f' hRes' hSel'
            cases resolved.symm.trans hRes'
            rw [selected] at hSel'; cases hSel'
            rw [initializeInstance_empty empty, readInstance_empty empty, hIdx]
            exact hLive
          · have hCutEq : initializeInstance art.artifact init (services.externals tgt) = store0 :=
              initializeInstance_empty empty
            subst fAt
            refine ⟨hosts, _, rawTr, resolved, selected, ?_, ?_, rfl⟩
            · exact hCutEq ▸ cut
            · generalize hInitStore : initializeInstance art.artifact init (services.externals tgt) =
                stInit at hCutEq ⊢
              cases hCutEq
              exact hCl
        · simpa [store0, entryStore] using hGt

/-! ## Section 3: Source termination under `NoLocalFault` and `ClosedReturn` -/

private def SourceTerminates (mod : Spec.Module) (entry : Name)
    (oracle : Spec.ExternalOracle .bits32) (input : SourceInput) (ty : ImpureType) : Prop :=
  ∃ n v rt,
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v, [], rt⟩ ∧
    rt.trace = input.rt.trace ∧ rt.world = input.rt.world ∧
    Spec.checkedValue v ty = .ok v

private theorem checkedValue_idempotent {v0 v : Spec.Value .bits32} {ty : ImpureType}
    (h : Spec.checkedValue v0 ty = .ok v) : Spec.checkedValue v ty = .ok v := by
  unfold Spec.checkedValue at h ⊢
  by_cases hEV : (ty == .erased || ty == .void) = true
  · simp only [hEV, ↓reduceIte, bind, Except.bind, Spec.ensure] at h ⊢
    by_cases h1 : (v0.loc?.isNone && v0.matchesType .tobject) = true
    · simp only [h1, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rfl
    · simp [h1] at h
  · simp only [hEV, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, Spec.ensure] at h ⊢
    by_cases h2 : v0.matchesType ty = true
    · simp only [h2, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp [h2, pure, Except.pure]
    · simp [h2] at h

private def JoinTermStack (mod : Spec.Module) (entry : Name)
    (oracle : Spec.ExternalOracle .bits32) (input : SourceInput) (ty : ImpureType) :
    List (FVarId × Spec.Join .bits32) → Prop
  | [] => True
  | (_, jc) :: rest =>
      JoinTermStack mod entry oracle input ty rest ∧
      (∀ n sc rt,
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc jc.decl.value, [], rt⟩ →
        rt.trace = input.rt.trace → rt.world = input.rt.world →
        sc.result = some ty → sc.joins = jc.joins →
        SourceTerminates mod entry oracle input ty)

private theorem JoinTermStack.lookup {mod entry oracle input ty joins j jc}
    (hs : JoinTermStack mod entry oracle input ty joins)
    (hLk : joins.lookup j = some jc) :
    ∀ n sc rt,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc jc.decl.value, [], rt⟩ →
      rt.trace = input.rt.trace → rt.world = input.rt.world →
      sc.result = some ty → sc.joins = jc.joins →
      SourceTerminates mod entry oracle input ty := by
  induction joins with
  | nil => simp at hLk
  | cons hd tl ih =>
      rcases hd with ⟨j', jc'⟩
      rcases hs with ⟨hsTl, hHere⟩
      simp only [List.lookup] at hLk
      cases hEq : (j == j') with
      | true => rw [hEq] at hLk; cases hLk; exact hHere
      | false => rw [hEq] at hLk; exact ih hsTl hLk

private theorem resetReuse_source_terminates_aux
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {ty : ImpureType}
    (safe : NoLocalFault mod entry oracle input) :
    ∀ (sz : Nat) {body : Spec.Code} {b n : Nat}
      {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32},
      ResetReuseBody body b → sizeOf body ≤ sz →
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body, [], rt⟩ →
      rt.trace = input.rt.trace → rt.world = input.rt.world →
      sc.result = some ty →
      JoinTermStack mod entry oracle input ty sc.joins →
      SourceTerminates mod entry oracle input ty := by
  intro sz
  induction sz with
  | zero =>
      intro _ _ _ _ _ hc hSz
      cases hc with
      | persistent skip _ => cases skip <;> simp_all
      | _ => simp_all
  | succ sz ih =>
      intro body b n sc rt hc hSz hAt hTr hW hResTy hJTS
      have hStepOf : ∀ (hStep : ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code sc body, [], rt⟩ = .inr next),
          ∃ next, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (n + 1) = .inr next ∧
            Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc body, [], rt⟩ = .inr next := by
        rintro ⟨next, hS⟩
        exact ⟨next, by rw [Spec.atTime, hAt]; exact hS, hS⟩
      cases hc with
      | done x =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (return_progress safe hTr hAt)
          have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code sc (.return x), [], rt⟩ = .ok (.inr next) := by
            unfold Spec.step at hS; split at hS <;> cases hS; assumption
          simp only [Spec.advance, Spec.runCode] at hRun
          obtain ⟨_, hRun, done⟩ := Spec.bind_ok hRun; cases done
          obtain ⟨v0, _, hRun⟩ := Spec.bind_ok hRun
          rw [hResTy] at hRun
          obtain ⟨v, hChk, hRun⟩ := Spec.bind_ok hRun
          cases hRun
          exact ⟨n + 1, v, rt, hAt1, hTr, hW, checkedValue_idempotent hChk⟩
      | @literal d lit tail _ rhs scalar rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (literal_progress_rt safe hTr hAt rhs scalar)
          have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code sc (.let d tail), [], rt⟩ = .ok (.inr next) := by
            unfold Spec.step at hS; split at hS <;> cases hS; assumption
          simp only [Spec.advance, Spec.runCode] at hRun
          obtain ⟨_, hRun, done⟩ := Spec.bind_ok hRun; cases done
          unfold Spec.evalLet at hRun
          obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun; rw [rhs] at hRun
          obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
          unfold Spec.continueLet at hRun; obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
          cases hRun
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS
      | enumCtor rhs tag bound kept rest =>
          have hAt1 := enum_source_rt rhs tag bound kept safe hTr hAt
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS
      | @refCtor d info raw tail _ rhs _ rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (refCtor_progress safe hTr hAt rhs)
          have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code sc (.let d tail), [], rt⟩ = .ok (.inr next) := by
            unfold Spec.step at hS; split at hS <;> cases hS; assumption
          simp only [Spec.advance, Spec.runCode] at hRun
          obtain ⟨_, hRun, done⟩ := Spec.bind_ok hRun; cases done
          unfold Spec.evalLet at hRun
          obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun; rw [rhs] at hRun
          obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
          split at hRun
          · obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
            obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
            unfold Spec.continueLet at hRun; obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
            cases hRun
            exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
              hAt1 hTr hW hResTy hJTS
          · obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
            obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
            unfold Spec.continueLet at hRun; obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
            cases hRun
            exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
              hAt1 hTr hW hResTy hJTS
      | @read d tail _ kind rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (read_progress_rt safe hTr hAt kind)
          have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code sc (.let d tail), [], rt⟩ = .ok (.inr next) := by
            unfold Spec.step at hS; split at hS <;> cases hS; assumption
          simp only [Spec.advance, Spec.runCode] at hRun
          obtain ⟨_, hRun, done⟩ := Spec.bind_ok hRun; cases done
          unfold Spec.evalLet at hRun
          obtain ⟨tD, _, hRun⟩ := Spec.bind_ok hRun
          have hFinish : ∀ v, Spec.continueLet ⟨.code sc (.let d tail), [], rt⟩ sc d.fvarId tD tail v = .ok next →
              SourceTerminates mod entry oracle input ty := by
            intro v hc'; unfold Spec.continueLet at hc'
            obtain ⟨_, _, hc'⟩ := Spec.bind_ok hc'; cases hc'
            exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
              hAt1 hTr hW hResTy hJTS
          cases kind with
          | object _ _ rhs _ | shared _ rhs =>
              rw [rhs] at hRun
              obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
              exact hFinish _ hRun
          | usize _ _ rhs =>
              rw [rhs] at hRun
              obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
              exact hFinish _ hRun
          | scalar _ _ _ rhs _ =>
              rw [rhs] at hRun
              cases tD with
              | scalar _ =>
                  obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
                  exact hFinish _ hRun
              | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | unbox _ rhs _ =>
              rw [rhs] at hRun
              cases tD with
              | scalar _ =>
                  obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
                  exact hFinish _ hRun
              | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
      | inc rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (inc_progress safe hTr hAt)
          obtain ⟨_, _, _, hEq⟩ := source_inc_step' rfl hS
          rw [hEq] at hAt1
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS
      | dec rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (dec_progress safe hTr hAt)
          obtain ⟨_, _, _, _, hEq⟩ := source_dec_step rfl hS
          rw [hEq] at hAt1
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS
      | @persistent _ tail _ skip rest =>
          have hAt1 := skip_progress_rt skip safe hTr hAt
          have hLt : sizeOf tail < sizeOf body := by cases skip <;> simp_wf
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hSz))
            hAt1 hTr hW hResTy hJTS
      | oset rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (oset_progress safe hTr hAt)
          obtain ⟨_, _, _, _, _, _, hEq⟩ := source_oset_step rfl hS
          rw [hEq] at hAt1
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS
      | uset rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (uset_progress safe hTr hAt)
          obtain ⟨_, _, _, _, _, hEq⟩ := source_uset_step rfl hS
          rw [hEq] at hAt1
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS
      | sset rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (sset_progress safe hTr hAt)
          obtain ⟨_, _, _, _, _, _, hEq⟩ := source_sset_step rfl hS
          rw [hEq] at hAt1
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS
      | setTag rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (setTag_progress safe hTr hAt)
          obtain ⟨_, _, _, _, hEq⟩ := source_setTag_step rfl hS
          rw [hEq] at hAt1
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS
      | del rest =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (del_progress safe hTr hAt)
          obtain ⟨_, _, _, _, hEq⟩ := source_del_step rfl hS
          rw [hEq] at hAt1
          exact ih rest (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS
      | @casesUInt8 cs _ altsOk =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (cases_progress safe hTr hAt)
          have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code sc (.cases cs), [], rt⟩ = .ok (.inr next) := by
            unfold Spec.step at hS; split at hS <;> cases hS; assumption
          simp only [Spec.advance, Spec.runCode] at hRun
          obtain ⟨_, hRun, done⟩ := Spec.bind_ok hRun; cases done
          obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨alt, hFind, hRun⟩ := Spec.bind_ok hRun
          have hMem : alt ∈ cs.alts.toList := by
            unfold Spec.need at hFind
            split at hFind
            · rename_i hF; cases hFind
              exact Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hF)
            · cases hFind
          obtain ⟨b', hArm⟩ := resetReuseAlts_mem altsOk hMem
          have hNextEq : next = ⟨.code sc alt.getCode, [], rt⟩ := by
            cases alt with
            | default _ => cases hRun; rfl
            | alt _ _ _ h => nomatch h
            | ctorAlt _ _ =>
                dsimp only at hRun; split at hRun
                · obtain ⟨_, _, hR⟩ := Spec.bind_ok hRun; cases hR; rfl
                · cases hRun; rfl
          rw [hNextEq] at hAt1
          have hSizeLt : sizeOf alt.getCode < sizeOf (LCNF.Code.cases cs) := by
            have hMemSize : sizeOf alt < sizeOf cs.alts.toList := List.sizeOf_lt_of_mem hMem
            have hAltCode : sizeOf alt.getCode < sizeOf alt := by
              cases alt with
              | default _ => simp only [LCNF.Alt.getCode]; simp_wf
              | ctorAlt _ _ => simp only [LCNF.Alt.getCode]; simp_wf
              | alt _ _ _ h => nomatch h
            cases cs with
            | mk tn rt0 d0 arr =>
                cases arr with
                | mk l =>
                    change sizeOf alt < sizeOf l at hMemSize
                    have hCsLt : sizeOf l < sizeOf (LCNF.Code.cases (LCNF.Cases.mk tn rt0 d0 ⟨l⟩)) := by
                      simp_wf; omega
                    omega
          exact ih hArm (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hSizeLt hSz))
            hAt1 hTr hW hResTy hJTS
      | @jp jd k bBody bCont _ bodyRR contRR =>
          have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (n + 1) =
              .inr ⟨.code { sc with joins := (jd.fvarId, ⟨jd, sc.env, sc.joins⟩) :: sc.joins } k,
                [], rt⟩ := by
            rw [Spec.atTime, hAt]
            simp only [Spec.step, Spec.advance, Spec.runCode, bind, Except.bind, pure, Except.pure]
          have hJTS' : JoinTermStack mod entry oracle input ty
              ((jd.fvarId, ⟨jd, sc.env, sc.joins⟩) :: sc.joins) :=
            ⟨hJTS, fun n' sc' rt' hAt' hTr' hW' hRT' hJs =>
              ih bodyRR (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
                (by cases jd with | mk _ _ _ _ v => change sizeOf v < _; simp_wf; omega) hSz))
                hAt' hTr' hW' hRT' (hJs ▸ hJTS)⟩
          exact ih contRR (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simp_wf) hSz))
            hAt1 hTr hW hResTy hJTS'
      | jmp j args =>
          obtain ⟨next, hAt1, hS⟩ := hStepOf (jmp_progress safe hTr hAt)
          have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.code sc (.jmp j args), [], rt⟩ = .ok (.inr next) := by
            unfold Spec.step at hS; split at hS <;> cases hS; assumption
          simp only [Spec.advance, Spec.runCode] at hRun
          obtain ⟨_, hRun, done⟩ := Spec.bind_ok hRun; cases done
          obtain ⟨jc, hNeed, hRun⟩ := Spec.bind_ok hRun
          have hLk : sc.joins.lookup j = some jc := by
            unfold Spec.need at hNeed; split at hNeed <;> cases hNeed; assumption
          obtain ⟨_, _, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨env', _, hRun⟩ := Spec.bind_ok hRun
          cases hRun
          exact hJTS.lookup hLk (n + 1) _ rt hAt1 hTr hW hResTy rfl

private theorem atTime_ret_unique {mod : Spec.Module} {p : Spec.ExclusivityPolicy .bits32}
    {o : Spec.ExternalOracle .bits32} {s0 : Spec.State .bits32}
    {n1 n2 : Nat} {v1 v2 : Spec.Value .bits32} {rt1 rt2 : Spec.Runtime .bits32}
    (h1 : Spec.atTime mod p o s0 n1 = .inr ⟨.ret v1, [], rt1⟩)
    (h2 : Spec.atTime mod p o s0 n2 = .inr ⟨.ret v2, [], rt2⟩) :
    n1 = n2 ∧ v1 = v2 ∧ rt1 = rt2 := by
  have hStop : ∀ {n v rt} (hAt : Spec.atTime mod p o s0 n = .inr ⟨.ret v, [], rt⟩) (d : Nat),
      ∃ out, Spec.atTime mod p o s0 (n + d + 1) = .inl out := by
    intro n v rt hAt d
    induction d with
    | zero =>
        rw [Nat.add_zero, Spec.atTime, hAt]
        unfold Spec.step Spec.advance
        cases hObs : Spec.observe rt.heap v with
        | ok ov => exact ⟨.terminates rt.trace rt.world ov, by simp [hObs, bind, Except.bind, pure, Except.pure]⟩
        | error err =>
            cases err with
            | invalid => exact ⟨.goesWrong rt.trace, by simp [hObs, bind, Except.bind]⟩
            | failure why => exact ⟨.definedFail rt.trace rt.world why, by simp [hObs, bind, Except.bind]⟩
    | succ d ih =>
        obtain ⟨out, hOut⟩ := ih
        exact ⟨out, by rw [show n + (d + 1) + 1 = (n + d + 1) + 1 by omega, Spec.atTime, hOut]⟩
  rcases Nat.lt_trichotomy n1 n2 with hLt | rfl | hGt
  · obtain ⟨d, rfl⟩ : ∃ d, n2 = n1 + d + 1 := ⟨n2 - n1 - 1, by omega⟩
    obtain ⟨out, hOut⟩ := hStop h1 d
    rw [hOut] at h2; cases h2
  · rw [h1] at h2; cases h2; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨d, rfl⟩ : ∃ d, n1 = n2 + d + 1 := ⟨n1 - n2 - 1, by omega⟩
    obtain ⟨out, hOut⟩ := hStop h2 d
    rw [hOut] at h1; cases h1

/-- Pending recursive calls augmented with a stopping boundary `R0`. -/
private def PendingPlus (P : Name → Spec.Decl → ImpureType → Prop) (m : Spec.Module)
    (R0 : Spec.RC.Assumptions .bits32 true) : Spec.RC.Assumptions .bits32 true :=
  ⟨fun base s c =>
    ∃ Y : Spec.RC.Assumptions .bits32 true,
      (∀ b s c, Y b s c → R0 b s c ∨ Spec.RC.Calls P m Y b s c) ∧ Y base s c⟩

private theorem PendingPlus.open {P : Name → Spec.Decl → ImpureType → Prop}
    {m : Spec.Module} {R0 : Spec.RC.Assumptions .bits32 true}
    {base : List Spec.Location} {s : Spec.State .bits32} {c : Spec.Cut .bits32}
    (h : PendingPlus P m R0 base s c) :
    R0 base s c ∨ Spec.RC.Calls P m (PendingPlus P m R0) base s c := by
  obtain ⟨Y, closed, here⟩ := h
  exact (closed _ _ _ here).imp id fun call => call.mono fun _ _ _ y => ⟨Y, closed, y⟩

private theorem PendingPlus.close {P : Name → Spec.Decl → ImpureType → Prop}
    {m : Spec.Module} {R0 : Spec.RC.Assumptions .bits32 true}
    {base : List Spec.Location} {s : Spec.State .bits32} {c : Spec.Cut .bits32}
    (h : R0 base s c ∨ Spec.RC.Calls P m (PendingPlus P m R0) base s c) :
    PendingPlus P m R0 base s c :=
  ⟨⟨fun b s c => R0 b s c ∨ Spec.RC.Calls P m (PendingPlus P m R0) b s c⟩,
    fun _ _ _ h' => h'.imp id fun call => call.mono fun _ _ _ => PendingPlus.open, h⟩

private theorem PendingPlus.assumed {P : Name → Spec.Decl → ImpureType → Prop}
    {m : Spec.Module} {R0 : Spec.RC.Assumptions .bits32 true} {f d t} (p : P f d t) :
    Spec.RC.Callable (a := .bits32) (PendingPlus P m R0) m f d.params t := by
  intro base fr σ hold stack cont xs rt inputs back
  exact .inr (PendingPlus.close (.inr ⟨f, d, t, xs, fr, rt, σ, hold, p, rfl, rfl, stack, cont, inputs, back⟩))

private theorem PendingPlus.step_closed {P : Name → Spec.Decl → ImpureType → Prop}
    {m : Spec.Module} {R0 : Spec.RC.Assumptions .bits32 true} {base : List Spec.Location}
    (bodies : ∀ f d t, P f d t → Spec.RC.Enters (a := .bits32) (PendingPlus P m R0) m f d.params t)
    {s : Spec.State .bits32} {c : Spec.Cut .bits32}
    (h : Spec.RC.Ready (PendingPlus P m R0) m base s c) :
    Spec.RC.Steps true m base
      (fun t d => Spec.RC.Ready (PendingPlus P m R0) m base t d ∨ R0 base t d) s c := by
  intro pre p
  obtain ⟨dst, rule, next⟩ := Spec.RC.ready_step h pre p
  refine ⟨dst, rule, fun o adm t e => ?_⟩
  rcases next o adm t e with r | pend
  · exact .inl r
  · rcases PendingPlus.open pend with r0 | call
    · exact .inr r0
    · obtain ⟨f, d, ty, xs, fr, rt, σ, hold, pf, rfl, rfl, stack, cont, inputs, back⟩ := call
      exact .inl (bodies f d ty pf stack cont xs rt inputs back)

private theorem load_append_eq {mod : Spec.Module} {f : Name}
    {fr extra : List (Spec.Frame .bits32)}
    (hExtra : match extra with | .init .. :: _ => False | _ => True) :
    (match fr ++ extra with
      | Spec.Frame.init n kind _ _ _ :: _ =>
        if kind == DeclInitClass.ioInit then (mod.metaOf n).initializer? == some f else n == f
      | _ => false) =
    (match fr with
      | Spec.Frame.init n kind _ _ _ :: _ =>
        if kind == DeclInitClass.ioInit then (mod.metaOf n).initializer? == some f else n == f
      | _ => false) := by
  cases fr with
  | nil =>
      cases extra with
      | nil => rfl
      | cons e _ => cases e with
          | init _ _ _ _ _ => exact False.elim hExtra
          | _ => rfl
  | cons hd _ => cases hd <;> rfl

/-- Appending extra non-`.init` caller frames below the active call stack
commutes with every nonterminal `Spec.step`. -/
private theorem step_append_frames {mod : Spec.Module} {p : Spec.ExclusivityPolicy .bits32}
    {o : Spec.ExternalOracle .bits32} {ctrl ctrl' : Spec.Control .bits32}
    {fr fr' extra : List (Spec.Frame .bits32)} {rt rt' : Spec.Runtime .bits32}
    (hExtra : match extra with | .init .. :: _ => False | _ => True)
    (h : Spec.step mod p o ⟨ctrl, fr, rt⟩ = .inr ⟨ctrl', fr', rt'⟩) :
    Spec.step mod p o ⟨ctrl, fr ++ extra, rt⟩ = .inr ⟨ctrl', fr' ++ extra, rt'⟩ := by
  have hAdv : Spec.advance mod p o ⟨ctrl, fr, rt⟩ = .ok (.inr ⟨ctrl', fr', rt'⟩) := by
    unfold Spec.step at h; split at h <;> cases h; assumption
  have hAdv' : Spec.advance mod p o ⟨ctrl, fr ++ extra, rt⟩ = .ok (.inr ⟨ctrl', fr' ++ extra, rt'⟩) := by
    cases ctrl with
    | code sc body =>
        simp only [Spec.advance] at hAdv ⊢
        obtain ⟨next, hRun, hDone⟩ := Spec.bind_ok hAdv; cases hDone
        have hRun' : Spec.runCode mod p ⟨.code sc body, fr ++ extra, rt⟩ sc body =
            .ok ⟨ctrl', fr' ++ extra, rt'⟩ := by
          cases body with
          | «fun» _ _ hImp => nomatch hImp
          | «let» d k =>
              unfold Spec.runCode Spec.evalLet at hRun ⊢
              obtain ⟨t, hT, hRun⟩ := Spec.bind_ok hRun
              simp only [hT] at hRun ⊢
              have hCont : ∀ h0 v0,
                  Spec.continueLet { control := .code sc (.let d k), frames := fr, rt := { rt with heap := h0 } }
                    sc d.fvarId t k v0 = .ok ⟨ctrl', fr', rt'⟩ →
                  Spec.continueLet { control := .code sc (.let d k), frames := fr ++ extra, rt := { rt with heap := h0 } }
                    sc d.fvarId t k v0 = .ok ⟨ctrl', fr' ++ extra, rt'⟩ := by
                intro h0 v0 hc
                unfold Spec.continueLet at hc ⊢
                obtain ⟨v', hChk, hc⟩ := Spec.bind_ok hc
                simp only [hChk, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hc ⊢
                cases hc; rfl
              cases hDv : d.value with
              | proj _ _ _ hImp | const _ _ _ hImp => nomatch hImp
              | fap f xs =>
                  simp only [hDv] at hRun ⊢
                  obtain ⟨vs, hVs, hRun⟩ := Spec.bind_ok hRun
                  simp only [hVs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; rfl
              | fvar x xs =>
                  simp only [hDv] at hRun ⊢
                  obtain ⟨fv, hFv, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨vs, hVs, hRun⟩ := Spec.bind_ok hRun
                  simp only [hFv, hVs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; rfl
              | erased =>
                  simp only [hDv, bind, Except.bind, pure, Except.pure] at hRun ⊢
                  exact hCont _ _ hRun
              | reset _ _ | reuse _ _ _ _ =>
                  simp [hDv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
              | lit l =>
                  simp only [hDv] at hRun ⊢
                  obtain ⟨pair, h1, hRun⟩ := Spec.bind_ok hRun
                  simp only [h1, bind, Except.bind]
                  exact hCont pair.1 pair.2 hRun
              | pap f xs =>
                  simp only [hDv] at hRun ⊢
                  obtain ⟨decl, h1, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨_, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨vs, h3, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨_, h4, hRun⟩ := Spec.bind_ok hRun
                  simp only [h1, h2, h3, h4, bind, Except.bind, pure, Except.pure] at hRun ⊢
                  exact hCont _ _ hRun
              | ctor info xs =>
                  simp only [hDv] at hRun ⊢
                  obtain ⟨_, h1, hRun⟩ := Spec.bind_ok hRun
                  simp only [h1, bind, Except.bind]
                  by_cases hRef : info.isRef = true
                  · simp only [hRef, ↓reduceIte] at hRun ⊢
                    obtain ⟨vs, h2, hRun⟩ := Spec.bind_ok hRun
                    simp only [h2, bind, Except.bind, pure, Except.pure] at hRun ⊢
                    exact hCont _ _ hRun
                  · simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
                    obtain ⟨w, h2, hRun⟩ := Spec.bind_ok hRun
                    simp only [h2, bind, Except.bind, pure, Except.pure] at hRun ⊢
                    exact hCont _ _ hRun
              | oproj i x =>
                  simp only [hDv] at hRun ⊢
                  obtain ⟨vx, h1, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨c, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨vf, h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                  exact hCont _ _ hRun
              | uproj i x =>
                  simp only [hDv] at hRun ⊢
                  obtain ⟨vx, h1, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨c, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨idx, h3, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨opt, h4, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨u, h5, hRun⟩ := Spec.bind_ok hRun
                  simp only [h1, h2, h3, h4, h5, bind, Except.bind, pure, Except.pure] at hRun ⊢
                  exact hCont _ _ hRun
              | sproj i off x =>
                  simp only [hDv] at hRun ⊢
                  cases t with
                  | scalar st =>
                      obtain ⟨vx, h1, hRun⟩ := Spec.bind_ok hRun
                      obtain ⟨c, h2, hRun⟩ := Spec.bind_ok hRun
                      obtain ⟨sv, h3, hRun⟩ := Spec.bind_ok hRun
                      simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                      exact hCont _ _ hRun
                  | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
              | box e x =>
                  simp only [hDv] at hRun ⊢
                  obtain ⟨vx, h1, hRun⟩ := Spec.bind_ok hRun
                  simp only [h1, bind, Except.bind]
                  cases vx with
                  | scalar sv =>
                      obtain ⟨_, h2, hRun⟩ := Spec.bind_ok hRun
                      simp only [h2, bind, Except.bind]
                      by_cases hTag : sv.type.boxIsTagged .bits32 = true
                      · simp only [hTag, ↓reduceIte] at hRun ⊢
                        obtain ⟨w, h3, hRun⟩ := Spec.bind_ok hRun
                        simp only [h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                        exact hCont _ _ hRun
                      · simp only [hTag, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
                          bind, Except.bind] at hRun ⊢
                        exact hCont _ _ hRun
                  | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
              | unbox x =>
                  simp only [hDv] at hRun ⊢
                  cases t with
                  | scalar st =>
                      obtain ⟨vx, h1, hRun⟩ := Spec.bind_ok hRun
                      obtain ⟨sv, h2, hRun⟩ := Spec.bind_ok hRun
                      simp only [h1, h2, bind, Except.bind, pure, Except.pure] at hRun ⊢
                      exact hCont _ _ hRun
                  | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
              | isShared x =>
                  simp only [hDv] at hRun ⊢
                  obtain ⟨vx, h1, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨loc, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨c, h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                  exact hCont _ _ hRun
          | jp d k =>
              simp only [Spec.runCode, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; rfl
          | jmp j args =>
              unfold Spec.runCode at hRun ⊢
              obtain ⟨jc, h1, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨vs, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨env', h3, hRun⟩ := Spec.bind_ok hRun
              simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; rfl
          | «return» x =>
              unfold Spec.runCode at hRun ⊢
              obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
              cases hRes : sc.result with
              | none =>
                  simp only [hRes, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  simp only [h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
                  cases hRun; rfl
              | some t =>
                  simp only [hRes] at hRun ⊢
                  obtain ⟨v', h2, hRun⟩ := Spec.bind_ok hRun
                  simp only [h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; rfl
          | unreach _ =>
              simp [Spec.runCode, throw, throwThe, MonadExceptOf.throw] at hRun
          | cases cs =>
              unfold Spec.runCode at hRun ⊢
              dsimp only at hRun ⊢
              obtain ⟨v, h1, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨tag, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨alt, h3, hRun⟩ := Spec.bind_ok hRun
              simp only [h1, h2, h3, bind, Except.bind]
              cases alt with
              | default _ =>
                  simp only [pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; rfl
              | alt _ _ _ hImp => nomatch hImp
              | ctorAlt info arm =>
                  dsimp only at hRun ⊢
                  by_cases hRef : info.isRef = true
                  · simp only [hRef, ↓reduceIte] at hRun ⊢
                    obtain ⟨_, h4, hRun⟩ := Spec.bind_ok hRun
                    simp only [h4, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                    cases hRun; rfl
                  · simp only [hRef, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                    cases hRun; rfl
          | inc x n chk pers k =>
              unfold Spec.runCode at hRun ⊢
              dsimp only at hRun ⊢
              by_cases hP : pers = true
              · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                cases hRun; rfl
              · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
                obtain ⟨v, h1, hRun⟩ := Spec.bind_ok hRun
                obtain ⟨h', h2, hRun⟩ := Spec.bind_ok hRun
                simp only [h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                cases hRun; rfl
          | dec x n chk pers known k =>
              unfold Spec.runCode at hRun ⊢
              dsimp only at hRun ⊢
              obtain ⟨_, h0, hRun⟩ := Spec.bind_ok hRun
              simp only [h0, bind, Except.bind]
              by_cases hP : pers = true
              · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                cases hRun; rfl
              · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
                obtain ⟨v, h1, hRun⟩ := Spec.bind_ok hRun
                obtain ⟨h', h2, hRun⟩ := Spec.bind_ok hRun
                simp only [h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                cases hRun; rfl
          | del x k =>
              unfold Spec.runCode at hRun ⊢
              dsimp only at hRun ⊢
              obtain ⟨v, h1, hRun⟩ := Spec.bind_ok hRun
              simp only [h1, bind, Except.bind]
              cases v with
              | erased =>
                  simp only [pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; rfl
              | _ =>
                  dsimp only at hRun ⊢
                  obtain ⟨l, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨c, h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [h2, h3, bind, Except.bind]
                  cases hObj : c.object with
                  | ctor obj =>
                      simp only [hObj] at hRun ⊢
                      obtain ⟨_, h4, hRun⟩ := Spec.bind_ok hRun
                      simp only [h4, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                      cases hRun; rfl
                  | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hRun
          | oset x i arg k =>
              unfold Spec.runCode at hRun ⊢
              dsimp only at hRun ⊢
              obtain ⟨v, h1, hRun⟩ := Spec.bind_ok hRun
              simp only [h1, bind, Except.bind]
              cases v with
              | scalar _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
              | _ =>
                  dsimp only at hRun ⊢
                  obtain ⟨a, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨h', h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [bind, Except.bind, pure, Except.pure] at h3
                  simp only [h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; rfl
          | uset x i y k =>
              unfold Spec.runCode at hRun ⊢
              dsimp only at hRun ⊢
              obtain ⟨v, h1, hRun⟩ := Spec.bind_ok hRun
              simp only [h1, bind, Except.bind]
              cases v with
              | scalar sv =>
                  cases sv with
                  | usize u =>
                      dsimp only at hRun ⊢
                      obtain ⟨a, h2, hRun⟩ := Spec.bind_ok hRun
                      obtain ⟨h', h3, hRun⟩ := Spec.bind_ok hRun
                      simp only [bind, Except.bind, pure, Except.pure] at h3
                      simp only [h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                      cases hRun; rfl
                  | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
              | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | sset x i off y ty k =>
              unfold Spec.runCode at hRun ⊢
              dsimp only at hRun ⊢
              obtain ⟨v, h1, hRun⟩ := Spec.bind_ok hRun
              simp only [h1, bind, Except.bind]
              cases v with
              | scalar sv =>
                  dsimp only at hRun ⊢
                  obtain ⟨_, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨a, h3, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨h', h4, hRun⟩ := Spec.bind_ok hRun
                  simp only [h2, h3, h4, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; rfl
              | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
          | setTag x tag k =>
              unfold Spec.runCode at hRun ⊢
              dsimp only at hRun ⊢
              obtain ⟨_, h0, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨v, h1, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨h', h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h0, h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; rfl
        simp [hRun', bind, Except.bind, pure, Except.pure]
    | «initialize» rest f xs =>
        simp only [Spec.advance] at hAdv ⊢
        obtain ⟨next, hInit, hDone⟩ := Spec.bind_ok hAdv; cases hDone
        unfold Spec.initNext at hInit ⊢
        cases rest with
        | nil =>
            simp only [pure, Except.pure, Except.ok.injEq] at hInit ⊢
            cases hInit; rfl
        | cons hd tl =>
            dsimp only at hInit ⊢
            cases hIC : (mod.metaOf hd).initClass with
            | regular => simp [hIC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInit
            | ioInit =>
                simp only [hIC] at hInit ⊢
                obtain ⟨fn, h1, hInit⟩ := Spec.bind_ok hInit
                obtain ⟨d, h2, hInit⟩ := Spec.bind_ok hInit
                obtain ⟨_, h3, hInit⟩ := Spec.bind_ok hInit
                simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hInit ⊢
                cases hInit; rfl
            | initEffect | moduleInit | simpleGround | closedLazy =>
                simp only [hIC, pure, Except.pure, bind, Except.bind] at hInit ⊢
                cases h2 : Spec.need (Program.findDecl? mod.program hd) with
                | error _ => simp [h2] at hInit
                | ok d =>
                    simp only [h2] at hInit ⊢
                    cases h3 : Spec.ensure Spec.Guard.fir (Spec.initSignature d) with
                    | error _ => simp [h3] at hInit
                    | ok _ =>
                        simp only [h3, Except.ok.injEq] at hInit ⊢
                        cases hInit; rfl
    | call f xs =>
        simp only [Spec.advance] at hAdv ⊢
        obtain ⟨next, hInv, hDone⟩ := Spec.bind_ok hAdv; cases hDone
        suffices hInv' : Spec.invoke mod o ⟨.call f xs, fr ++ extra, rt⟩ f xs =
            .ok ⟨ctrl', fr' ++ extra, rt'⟩ by
          simp [hInv', bind, Except.bind, pure, Except.pure]
        unfold Spec.invoke at hInv ⊢
        dsimp only at hInv ⊢
        obtain ⟨d, h1, hInv⟩ := Spec.bind_ok hInv
        obtain ⟨env, h2, hInv⟩ := Spec.bind_ok hInv
        obtain ⟨res, h3, hInv⟩ := Spec.bind_ok hInv
        simp only [h1, h2, h3, bind, Except.bind]
        have hFinish : ∀ (frMid : List (Spec.Frame .bits32)),
            (match d.value with
              | .code body =>
                  (pure ({ control := .code { env, result := some res } body, frames := frMid, rt } : Spec.State .bits32) :
                    Spec.Exec (Spec.State .bits32))
              | .extern attr => do
                let args ← d.params.mapM fun p => Spec.need (env.lookup p.fvarId)
                let req := Spec.Request.mk f d.params res args (mod.metaOf f).publicIO attr (mod.metaOf f).resultMode
                let (rt'', v) ← Spec.external o req rt
                pure ⟨.ret v (mod.metaOf f).resultMode, frMid, rt''⟩) = Except.ok ⟨ctrl', fr', rt'⟩ →
            (match d.value with
              | .code body =>
                  (pure ({ control := .code { env, result := some res } body, frames := frMid ++ extra, rt } : Spec.State .bits32) :
                    Spec.Exec (Spec.State .bits32))
              | .extern attr => do
                let args ← d.params.mapM fun p => Spec.need (env.lookup p.fvarId)
                let req := Spec.Request.mk f d.params res args (mod.metaOf f).publicIO attr (mod.metaOf f).resultMode
                let (rt'', v) ← Spec.external o req rt
                pure ⟨.ret v (mod.metaOf f).resultMode, frMid ++ extra, rt''⟩) = Except.ok ⟨ctrl', fr' ++ extra, rt'⟩ := by
          intro frMid hM
          cases hDv : d.value with
          | code body =>
              simp only [hDv, pure, Except.pure, Except.ok.injEq] at hM ⊢
              cases hM; rfl
          | extern attr =>
              simp only [hDv] at hM ⊢
              obtain ⟨args', hA, hM⟩ := Spec.bind_ok hM
              obtain ⟨pair, hE, hM⟩ := Spec.bind_ok hM
              simp only [hA, hE, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hM ⊢
              cases hM; rfl
        cases hIC : (mod.metaOf f).initClass with
        | simpleGround =>
            simp only [hIC] at hInv ⊢
            obtain ⟨_, hE, hInv⟩ := Spec.bind_ok hInv
            simp only [hE, bind, Except.bind]
            exact hFinish (.ground :: fr) hInv
        | closedLazy =>
            simp only [hIC] at hInv ⊢
            obtain ⟨_, hE, hInv⟩ := Spec.bind_ok hInv
            simp only [hE, bind, Except.bind]
            cases hG : rt.globals.lookup f with
            | some v =>
                simp only [hG, pure, Except.pure, Except.ok.injEq] at hInv ⊢
                cases hInv; rfl
            | none =>
                simp only [hG, show (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte] at hInv ⊢
                cases fr with
                | nil =>
                    cases extra with
                    | nil =>
                        obtain ⟨_, hE2, hInv⟩ := Spec.bind_ok hInv
                        simp only [List.nil_append, hE2, bind, Except.bind]
                        exact hFinish (.cache f :: []) hInv
                    | cons e _ =>
                        cases e with
                        | init _ _ _ _ _ => exact False.elim hExtra
                        | _ =>
                            obtain ⟨_, hE2, hInv⟩ := Spec.bind_ok hInv
                            simp only [List.nil_append, hE2, bind, Except.bind]
                            exact hFinish (.cache f :: []) hInv
                | cons hd tl =>
                    cases hd <;> (
                      obtain ⟨_, hE2, hInv⟩ := Spec.bind_ok hInv
                      simp only [List.cons_append, hE2, bind, Except.bind]
                      exact hFinish (.cache f :: _ :: tl) hInv)
        | ioInit =>
            simp only [hIC] at hInv ⊢
            obtain ⟨_, hE, hInv⟩ := Spec.bind_ok hInv
            simp only [hE, bind, Except.bind]
            cases hG : rt.globals.lookup f with
            | some v =>
                simp only [hG, pure, Except.pure, Except.ok.injEq] at hInv ⊢
                cases hInv; rfl
            | none =>
                simp [hG, show (DeclInitClass.ioInit == DeclInitClass.ioInit) = true from rfl,
                  throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInv
        | regular =>
            simp only [hIC] at hInv ⊢
            obtain ⟨_, hE, hInv⟩ := Spec.bind_ok hInv
            simp only [hE, bind, Except.bind]
            exact hFinish fr hInv
        | initEffect | moduleInit =>
            simp only [hIC] at hInv ⊢
            cases fr with
            | nil =>
                cases extra with
                | nil =>
                    obtain ⟨_, hE, hInv⟩ := Spec.bind_ok hInv
                    simp only [List.nil_append, hE, bind, Except.bind]
                    exact hFinish [] hInv
                | cons e _ =>
                    cases e with
                    | init _ _ _ _ _ => exact False.elim hExtra
                    | _ =>
                        obtain ⟨_, hE, hInv⟩ := Spec.bind_ok hInv
                        simp only [List.nil_append, hE, bind, Except.bind]
                        exact hFinish [] hInv
            | cons hd tl =>
                cases hd <;> (
                  obtain ⟨_, hE, hInv⟩ := Spec.bind_ok hInv
                  simp only [List.cons_append, hE, bind, Except.bind]
                  exact hFinish (_ :: tl) hInv)
    | apply fn xs =>
        simp only [Spec.advance] at hAdv ⊢
        obtain ⟨next, hApp, hDone⟩ := Spec.bind_ok hAdv; cases hDone
        suffices hApp' : Spec.applyClosure mod ⟨.apply fn xs, fr ++ extra, rt⟩ fn xs =
            .ok ⟨ctrl', fr' ++ extra, rt'⟩ by
          simp [hApp', bind, Except.bind, pure, Except.pure]
        unfold Spec.applyClosure at hApp ⊢
        dsimp only at hApp ⊢
        obtain ⟨loc, h1, hApp⟩ := Spec.bind_ok hApp
        obtain ⟨c, h2, hApp⟩ := Spec.bind_ok hApp
        simp only [h1, h2, bind, Except.bind]
        cases hObj : c.object with
        | closure f arity fixed =>
            simp only [hObj] at hApp ⊢
            obtain ⟨d, h3, hApp⟩ := Spec.bind_ok hApp
            obtain ⟨_, h4, hApp⟩ := Spec.bind_ok hApp
            obtain ⟨_, h5, hApp⟩ := Spec.bind_ok hApp
            simp only [h3, h4, h5, bind, Except.bind]
            have hPost : ∀ (h' : Spec.Heap .bits32),
                (if (fixed ++ xs).size < arity then
                    let pair := Spec.alloc h' (.closure f arity (fixed ++ xs))
                    (pure ({ control := .ret pair.2, frames := fr, rt := { rt with heap := pair.1 } } : Spec.State .bits32) :
                      Spec.Exec (Spec.State .bits32))
                  else
                    let frames := if arity < (fixed ++ xs).size then .apply ((fixed ++ xs).extract arity) :: fr else fr
                    pure { control := .call f ((fixed ++ xs).extract 0 arity), frames, rt := { rt with heap := h' } }) =
                  Except.ok ⟨ctrl', fr', rt'⟩ →
                (if (fixed ++ xs).size < arity then
                    let pair := Spec.alloc h' (.closure f arity (fixed ++ xs))
                    (pure ({ control := .ret pair.2, frames := fr ++ extra, rt := { rt with heap := pair.1 } } : Spec.State .bits32) :
                      Spec.Exec (Spec.State .bits32))
                  else
                    let frames := if arity < (fixed ++ xs).size then .apply ((fixed ++ xs).extract arity) :: (fr ++ extra) else fr ++ extra
                    pure { control := .call f ((fixed ++ xs).extract 0 arity), frames, rt := { rt with heap := h' } }) =
                  Except.ok ⟨ctrl', fr' ++ extra, rt'⟩ := by
              intro h' hM
              by_cases hLt : (fixed ++ xs).size < arity
              · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hM ⊢
                cases hM; rfl
              · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hM ⊢
                by_cases hGt : arity < (fixed ++ xs).size
                · simp only [hGt, ↓reduceIte] at hM ⊢; cases hM; rfl
                · simp only [hGt, ↓reduceIte] at hM ⊢; cases hM; rfl
            by_cases hExcl : c.exclusive = true
            · simp only [hExcl, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hApp ⊢
              exact hPost _ hApp
            · simp only [hExcl, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
              obtain ⟨h6, hFold, hApp⟩ := Spec.bind_ok hApp
              obtain ⟨h7, hRel, hApp⟩ := Spec.bind_ok hApp
              simp only [hFold, hRel, bind, Except.bind]
              exact hPost h7 hApp
        | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hApp
    | ret v mode =>
        cases fr with
        | nil =>
            simp only [Spec.advance] at hAdv
            obtain ⟨_, _, hDone⟩ := Spec.bind_ok hAdv; cases hDone
        | cons top rest =>
            simp only [List.cons_append, Spec.advance] at hAdv ⊢
            cases top with
            | bind s x t k =>
                obtain ⟨next, hCont, hDone⟩ := Spec.bind_ok hAdv; cases hDone
                unfold Spec.continueLet at hCont ⊢
                obtain ⟨v', h1, hCont⟩ := Spec.bind_ok hCont
                simp only [h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hCont ⊢
                cases hCont; rfl
            | apply xs =>
                simp only [pure, Except.pure, Except.ok.injEq] at hAdv ⊢
                cases hAdv; rfl
            | ground =>
                obtain ⟨h', h1, hDone⟩ := Spec.bind_ok hAdv; cases hDone
                simp only [h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
            | cache f =>
                obtain ⟨rt'', h1, hDone⟩ := Spec.bind_ok hAdv; cases hDone
                simp only [h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
            | init n kind ns e xs =>
                obtain ⟨rt'', h1, hDone⟩ := Spec.bind_ok hAdv; cases hDone
                simp only [h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  simp [Spec.step, hAdv']

private theorem atTime_append_frames {mod : Spec.Module} {p : Spec.ExclusivityPolicy .bits32}
    {o : Spec.ExternalOracle .bits32} {ctrl0 : Spec.Control .bits32}
    {fr0 extra : List (Spec.Frame .bits32)} {rt0 : Spec.Runtime .bits32}
    (hExtra : match extra with | .init .. :: _ => False | _ => True) :
    ∀ k {ctrl fr rt},
      Spec.atTime mod p o ⟨ctrl0, fr0, rt0⟩ k = .inr ⟨ctrl, fr, rt⟩ →
      Spec.atTime mod p o ⟨ctrl0, fr0 ++ extra, rt0⟩ k = .inr ⟨ctrl, fr ++ extra, rt⟩ := by
  intro k
  induction k with
  | zero =>
      intro ctrl fr rt h; cases h; rfl
  | succ k ih =>
      intro ctrl fr rt h
      rw [Spec.atTime] at h ⊢
      cases hPrev : Spec.atTime mod p o ⟨ctrl0, fr0, rt0⟩ k with
      | inl _ => rw [hPrev] at h; cases h
      | inr st =>
          rw [hPrev] at h
          rcases st with ⟨c1, f1, r1⟩
          rw [ih hPrev]
          exact step_append_frames hExtra h

/-- Every regular Tier 1 `Accepted` entry has closed `Spec.noSlots` ownership at
every reached top-level return (for BOTH scalar/tagged AND heap-object returns).

Proved unconditionally from `Spec.RC.certify` via the sentinel-frame argument:
executing `entry` under a single caller frame `frSentinel` whose continuation
jumps to an unbound join point forces the `Ready` invariant to exit through the
stopping boundary `R0`, which pins `slots = Spec.noSlots` and yields exact
`Spec.Owned mod ⟨.ret v, [], rt⟩ [] Spec.noSlots input.base`. -/
theorem owned_return_of_accepted
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {decl : Spec.Decl} {ty : ImpureType}
    {input : SourceInput} {n : Nat} {v : Spec.Value .bits32}
    {rt : Spec.Runtime .bits32}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v, [], rt⟩)
    (hasTy : Spec.checkedValue v ty = .ok v) :
    Spec.Owned mod ⟨.ret v, [], rt⟩ [] Spec.noSlots input.base := by
  -- Step 1: Unpack `checkWith true` and `RC.certify true` to obtain universal `Good`.
  have hMod : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  have wf : mod.WF .bits32 := Spec.checkModule_sound hMod
  have hCert : ∃ p, Spec.RC.certify true .bits32 mod entry = .ok p := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith at accepted
    simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
    cases hC : Spec.RC.certify true .bits32 mod entry with
    | error _ => simp [hC] at accepted
    | ok p => exact ⟨p, rfl⟩
  obtain ⟨_, hCert⟩ := hCert
  unfold Spec.RC.certify at hCert
  cases hInit : Spec.RC.require (mod.initOrder = []) "initialization" with
  | error _ => simp [hInit, bind, Except.bind] at hCert
  | ok pInit =>
      simp only [hInit, bind, Except.bind] at hCert
      have hInitOrd : mod.initOrder = [] := pInit.down
      have hRCGet : ∀ {α : Type} {o : Option α} {x : α} (h : o = some x) (msg : String),
          Spec.RC.get o msg = .ok ⟨x, h⟩ := by
        intro α o x h msg; subst h; rfl
      have hGetD : Spec.RC.get (mod.program.findDecl? entry) "unknown entry" = .ok ⟨decl, found⟩ :=
        hRCGet found "unknown entry"
      have hGetT : Spec.RC.get (ImpureType.ofExpr? decl.type) "entry type" = .ok ⟨ty, repr⟩ :=
        hRCGet repr "entry type"
      simp only [hGetD, hGetT] at hCert
      have hNotEmpty : decl.params.isEmpty = false := by
        cases hE : decl.params.isEmpty with
        | false => rfl
        | true =>
            simp only [hE, ↓reduceDIte] at hCert
            have hFail : Spec.RC.require ((mod.metaOf entry).initClass = .simpleGround ∨
                (mod.metaOf entry).initClass = .closedLazy ∧ (mod.metaOf entry).eager = false)
                "initializer" = .error "initializer" := by
              unfold Spec.RC.require
              simp [regular]
            simp [hFail] at hCert
      simp only [hNotEmpty, Bool.false_eq_true, ↓reduceDIte] at hCert
      let names := Spec.RC.reach mod (mod.program.decls.size + 1) [entry] [entry]
      cases hAll : Spec.RC.checkAll true .bits32 mod names names with
      | error _ => simp [names, hAll] at hCert
      | ok pGood =>
          simp only [names, hAll] at hCert
          cases hIn : Spec.RC.require (entry ∈ names) "entry" with
          | error _ => simp [names, hIn] at hCert
          | ok pIn =>
              have hGood : ∀ f ∈ names, Spec.RC.Good true .bits32 mod names f := pGood.down
              have hEntryIn : entry ∈ names := pIn.down
              -- Step 2: Construct the sentinel frame and stopping boundary `R0`.
              let kSent : Spec.Code := .jmp ⟨`_fir_closed_return_sentinel⟩ #[]
              let xSent : FVarId := ⟨`_fir_ret_var⟩
              let frSent : Spec.Frame .bits32 :=
                .bind { env := [], joins := [], result := none } xSent ty kSent
              let R0 : Spec.RC.Assumptions .bits32 true := ⟨fun _ s c =>
                ∃ v' rt',
                  s = ⟨.code { env := [(xSent, v')], joins := [], result := none } kSent, [], rt'⟩ ∧
                  c = ⟨[⟨xSent, v', .own 0⟩], Spec.noSlots⟩⟩
              let Rcomb := PendingPlus (Spec.RC.Listed mod names) mod R0
              -- Step 3: Prove `Receives Rcomb` on `[frSent]`.
              have hRec : Spec.RC.Receives Rcomb mod input.base [frSent] [] decl.params ty := by
                intro v' rt' hV
                simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte] at hV
                change Spec.checkedValue v' ty = .ok v' at hV
                refine ⟨fun s c => s = ⟨.ret v', [frSent], rt'⟩ ∧ c = Spec.RC.cut [], ?_, ⟨rfl, rfl⟩⟩
                intro s c hSC
                rcases hSC with ⟨rfl, rfl⟩
                intro own p
                let sc' : Spec.Scope .bits32 := { env := [(xSent, v')], joins := [], result := none }
                let dst : Spec.Cut .bits32 := ⟨[⟨xSent, v', .own 0⟩], Spec.noSlots⟩
                have hStepEq : ∀ o, Spec.step mod p o ⟨.ret v', [frSent], rt'⟩ =
                    .inr ⟨.code sc' kSent, [], rt'⟩ := by
                  intro o
                  simp [Spec.step, Spec.advance, frSent, Spec.continueLet, hV, sc',
                    bind, Except.bind, pure, Except.pure]
                refine ⟨dst, .inr ⟨rfl, .of_code nofun, fun o _ _ => ⟨?_, ?_⟩⟩, ?_⟩
                · intro next hStep
                  rw [hStepEq o] at hStep; cases hStep
                  have hRootsEq :
                      (⟨.code sc' kSent, [], rt'⟩ : Spec.State .bits32).roots mod (Spec.locals dst.vars input.base) =
                      (⟨.ret v', [frSent], rt'⟩ : Spec.State .bits32).roots mod (Spec.locals (a := .bits32) [] input.base) := by
                    simp only [Spec.State.roots, Spec.savedRoots, Spec.locals, dst, frSent, Spec.Roots.add]
                    cases hLoc : v'.loc?
                    · rfl
                    · have hMode : (Spec.ResultMode.owned == Spec.ResultMode.borrowed) = false := rfl
                      simp [hMode]
                  refine ⟨rfl, ?_⟩
                  refine ⟨⟨Spec.noSlots, Spec.noSlots, _, _, .refl, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
                  · rw [hRootsEq]; exact .refl
                  · rw [hRootsEq]
                    exact ⟨fun i hi => by
                        obtain ⟨c, hC, hDisj⟩ := own.heap.loans i hi
                        rcases hDisj with hOwn | hSlot | hPers | hFroz
                        · exact .inl hOwn
                        · exact .inr (.inl (by
                            -- `slotCount > 0` yields a live closed field pointing to `i`
                            have hPos : 0 < Spec.slotCount rt'.heap Spec.noSlots i := hSlot
                            unfold Spec.slotCount at hPos
                            obtain ⟨j, hj, hOutPos⟩ : ∃ j ∈ List.range rt'.heap.size,
                                0 < Spec.outgoing Spec.noSlots j i rt'.heap[j]? := by
                              by_contra hAll
                              have hZero : ((List.range rt'.heap.size).map fun j =>
                                  Spec.outgoing Spec.noSlots j i rt'.heap[j]?).sum = 0 :=
                                List.sum_eq_zero (fun _ hm => by
                                  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
                                  exact Nat.eq_zero_of_not_pos (fun hPosJ => hAll ⟨j, hj, hPosJ⟩))
                              omega
                            cases hCell : rt'.heap[j]? with
                            | none => simp [Spec.outgoing, hCell] at hOutPos
                            | some cj =>
                                simp only [Spec.outgoing, hCell] at hOutPos
                                split at hOutPos
                                · rename_i hLive
                                  obtain ⟨b, hb, hPred⟩ := List.countP_pos_iff.mp hOutPos
                                  simp only [Spec.noSlots, Bool.not_false, Bool.true_and, beq_iff_eq] at hPred
                                  cases hFld : cj.object.fields[b]? with
                                  | none => simp [hFld] at hPred
                                  | some fld =>
                                      simp only [hFld, Option.bind_some] at hPred
                                      exact ⟨j, cj, b, fld, hCell, hLive, hFld, rfl, hPred⟩
                                · omega))
                        · exact .inr (.inr ⟨c, hC,
                            (by obtain ⟨c', hc', hl'⟩ := own.heap.rootsLive i (List.mem_append_right _ hi); rw [hC] at hc'; cases hc'; exact hl'),
                            .inl hPers⟩)
                        · exact .inr (.inr ⟨c, hC,
                            (by obtain ⟨c', hc', hl'⟩ := own.heap.rootsLive i (List.mem_append_right _ hi); rw [hC] at hc'; cases hc'; exact hl'),
                            .inr hFroz⟩),
                      fun _ _ h => by cases h⟩
                · intro tr hBad; rw [hStepEq o] at hBad; cases hBad
                · intro o _ next hStep
                  rw [hStepEq o] at hStep; cases hStep
                  exact .inr (PendingPlus.close (.inl ⟨v', rt', rfl, rfl⟩))
              -- Step 4: Obtain `Ready Rcomb` at `⟨.call entry input.args, [frSent], input.rt⟩`.
              obtain ⟨d', hLook, hInputs⟩ := entryArgs.params
              rw [found] at hLook; cases hLook
              have hHeld : ∀ i ∈ (Spec.RC.actuals decl.params.toList input.args.toList
                  (Spec.locals (a := .bits32) [] input.base)).borrowed,
                  i ∈ (Spec.locals (a := .bits32) [] input.base).owned := by
                have h := entryArgs.held
                rw [Spec.RC.actual_roots found] at h
                exact h
              have hStack : Spec.RC.Stack mod input.base [frSent] [] :=
                ⟨rfl, fun _ => rfl, fun _ h => by cases h⟩
              have hBodies : ∀ f d t, Spec.RC.Listed mod names f d t →
                  Spec.RC.Enters (a := .bits32) Rcomb mod f d.params t :=
                fun f d t hp => (hGood f hp.1 d t hp.2.1 hp.2.2).2 Rcomb (Spec.RC.callRules_of_good hGood (fun _ _ _ hq => PendingPlus.assumed hq))
              have hReady0 : Spec.RC.Ready Rcomb mod input.base
                  ⟨.call entry input.args, [frSent], input.rt⟩ (Spec.RC.cut []) :=
                (hGood entry hEntryIn decl ty found repr).2 Rcomb
                  (Spec.RC.callRules_of_good hGood (fun _ _ _ hq => PendingPlus.assumed hq)) hStack hRec input.args input.rt hInputs hHeld
              have hOwn0 : Spec.Owned mod ⟨.call entry input.args, [frSent], input.rt⟩
                  [] Spec.noSlots input.base := by
                have hStartEq : Spec.start mod entry input.args input.rt =
                    ⟨.initialize [] entry input.args, [], input.rt⟩ := by
                  simp [Spec.start, hInitOrd]
                rw [hStartEq] at initial
                exact ⟨rfl, initial.heap⟩
              -- Step 5: Relate `Spec.start` run to `[frSent]` run and walk `0 .. k + 1`.
              have hStartEq : Spec.start mod entry input.args input.rt =
                  ⟨.initialize [] entry input.args, [], input.rt⟩ := by
                simp [Spec.start, hInitOrd]
              rw [hStartEq] at reached
              cases n with
              | zero => cases reached
              | succ k =>
                  have hAtK : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                      ⟨.call entry input.args, [], input.rt⟩ k = .inr ⟨.ret v, [], rt⟩ := by
                    have hShift : ∀ j, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        ⟨.initialize [] entry input.args, [], input.rt⟩ (j + 1) =
                        Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        ⟨.call entry input.args, [], input.rt⟩ j := by
                      intro j
                      induction j with
                      | zero => rfl
                      | succ j ih => rw [Spec.atTime, ih, Spec.atTime]
                    rw [← hShift k]; exact reached
                  -- Walk `j = 0 .. k` on the `[frSent]` run, maintaining `Ready Rcomb` and `Owned`.
                  have hWalk : ∀ j, j ≤ k →
                      ∀ sOrig, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        ⟨.call entry input.args, [], input.rt⟩ j = .inr sOrig →
                      ∃ c, Spec.Owned mod ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩
                          c.vars c.slots input.base ∧
                        Spec.RC.Ready Rcomb mod input.base
                          ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩ c := by
                    intro j
                    induction j with
                    | zero =>
                        intro _ sOrig hEq
                        cases hEq
                        exact ⟨Spec.RC.cut [], hOwn0, hReady0⟩
                    | succ j ih =>
                        intro hLe sOrig hAtJ1
                        rw [Spec.atTime] at hAtJ1
                        cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                            ⟨.call entry input.args, [], input.rt⟩ j with
                        | inl _ => rw [hPrev] at hAtJ1; cases hAtJ1
                        | inr sPrev =>
                            rw [hPrev] at hAtJ1
                            obtain ⟨cPrev, ownPrev, readyPrev⟩ := ih (Nat.le_of_succ_le hLe) sPrev hPrev
                            have hStepF : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                                ⟨sPrev.control, sPrev.frames ++ [frSent], sPrev.rt⟩ =
                                .inr ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩ :=
                              step_append_frames trivial hAtJ1
                            obtain ⟨dst, rule, hNext⟩ :=
                              PendingPlus.step_closed hBodies readyPrev ownPrev (Spec.stickyRcPolicy .bits32)
                            have hUse : Spec.Aligned dst.vars sOrig.control (sOrig.frames ++ [frSent]) ∧
                                Spec.StepUse mod ⟨sPrev.control, sPrev.frames ++ [frSent], sPrev.rt⟩
                                  ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩
                                  cPrev.slots dst.slots
                                  (Spec.locals cPrev.vars input.base) (Spec.locals dst.vars input.base) := by
                              rcases rule with plain | ⟨_, _, soft⟩
                              · have run := plain.progress (policy := Spec.stickyRcPolicy .bits32) wf admissible ownPrev
                                cases run with
                                | done act => rw [act] at hStepF; cases hStepF
                                | more act paid post =>
                                    rw [act] at hStepF; cases hStepF
                                    exact ⟨post.aligned, paid⟩
                              · exact (soft oracle admissible wf).1 _ hStepF
                            have hOwnNext : Spec.Owned mod ⟨sOrig.control, sOrig.frames ++ [frSent], sOrig.rt⟩
                                dst.vars dst.slots input.base :=
                              ⟨hUse.1, Spec.step_ownership wf admissible ownPrev.heap hUse.2 hStepF⟩
                            rcases hNext oracle admissible _ hStepF with hRNext | hR0
                            · exact ⟨dst, hOwnNext, hRNext⟩
                            · obtain ⟨_, _, hEqS, _⟩ := hR0
                              have hFr : sOrig.frames ++ [frSent] = [] := congrArg Spec.State.frames hEqS
                              simp at hFr
                  obtain ⟨cK, ownK, readyK⟩ := hWalk k (Nat.le_refl _) ⟨.ret v, [], rt⟩ hAtK
                  dsimp only [List.nil_append] at ownK readyK
                  -- Step 6: Take the final step `k → k + 1` popping `frSent` into `kSent`.
                  let scFinal : Spec.Scope .bits32 := { env := [(xSent, v)], joins := [], result := none }
                  have hFinalStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                      ⟨.ret v, [frSent], rt⟩ = .inr ⟨.code scFinal kSent, [], rt⟩ := by
                    simp [Spec.step, Spec.advance, frSent, Spec.continueLet, hasTy, scFinal,
                      bind, Except.bind, pure, Except.pure]
                  obtain ⟨dst, rule, hNext⟩ :=
                    PendingPlus.step_closed hBodies readyK ownK (Spec.stickyRcPolicy .bits32)
                  have hUse : Spec.Aligned dst.vars (.code scFinal kSent) [] ∧
                      Spec.StepUse mod ⟨.ret v, [frSent], rt⟩ ⟨.code scFinal kSent, [], rt⟩
                        cK.slots dst.slots
                        (Spec.locals cK.vars input.base) (Spec.locals dst.vars input.base) := by
                    rcases rule with plain | ⟨_, _, soft⟩
                    · have run := plain.progress (policy := Spec.stickyRcPolicy .bits32) wf admissible ownK
                      cases run with
                      | done act => rw [act] at hFinalStep; cases hFinalStep
                      | more act paid post =>
                          rw [act] at hFinalStep; cases hFinalStep
                          exact ⟨post.aligned, paid⟩
                    · exact (soft oracle admissible wf).1 _ hFinalStep
                  have hOwnFinal : Spec.Owned mod ⟨.code scFinal kSent, [], rt⟩
                      dst.vars dst.slots input.base :=
                    ⟨hUse.1, Spec.step_ownership wf admissible ownK.heap hUse.2 hFinalStep⟩
                  rcases hNext oracle admissible _ hFinalStep with hReadyBad | hR0
                  · -- `Ready` at `kSent` is impossible because `kSent` goes wrong with `¬ ShapeGuard`!
                    obtain ⟨_, ruleBad, _⟩ :=
                      PendingPlus.step_closed hBodies hReadyBad hOwnFinal (Spec.stickyRcPolicy .bits32)
                    have hGoesWrong : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                        ⟨.code scFinal kSent, [], rt⟩ = .inl (.goesWrong rt.trace) := by
                      simp [Spec.step, Spec.advance, Spec.runCode, scFinal, kSent, Spec.need,
                        throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
                    rcases ruleBad with plain | ⟨_, _, soft⟩
                    · exact False.elim ((plain.progress (policy := Spec.stickyRcPolicy .bits32)
                        wf admissible hOwnFinal).safe rt.trace hGoesWrong)
                    · have hSG := (soft oracle admissible wf).2 rt.trace hGoesWrong
                      dsimp only [kSent] at hSG
                      cases hSG with
                      | jump hLk _ _ => simp [scFinal] at hLk
                  · obtain ⟨v', rt', hEqS, hEqC⟩ := hR0
                    dsimp only [scFinal] at hEqS
                    cases hEqS
                    rw [hEqC] at hOwnFinal
                    have hRootsEq :
                        (⟨.code scFinal kSent, [], rt⟩ : Spec.State .bits32).roots mod
                          (Spec.locals [⟨xSent, v, .own 0⟩] input.base) =
                        (⟨.ret v, [], rt⟩ : Spec.State .bits32).roots mod (Spec.locals (a := .bits32) [] input.base) := by
                      simp only [Spec.State.roots, Spec.savedRoots, Spec.locals, Spec.Roots.add]
                      cases hLoc : v.loc?
                      · rfl
                      · have hMode : (Spec.ResultMode.owned == Spec.ResultMode.borrowed) = false := rfl
                        simp [hMode]
                    refine ⟨rfl, ?_⟩
                    rw [← hRootsEq]
                    exact hOwnFinal.heap

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {x : α} {v : β} {l : List (α × β)} (h : l.lookup x = some v) : (x, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
      rcases hd with ⟨k, w⟩
      simp only [List.lookup] at h
      cases hEq : (x == k) with
      | true =>
          rw [hEq] at h; cases h
          have hXK : x = k := beq_iff_eq.mp hEq
          subst hXK
          exact List.mem_cons_self
      | false =>
          rw [hEq] at h
          exact List.mem_cons_of_mem _ (ih h)

private theorem pairs_mem_of_inputs {ps : List Spec.Param} {vs : List (Spec.Value .bits32)}
    (hIn : Spec.RC.Inputs ps vs) {x : FVarId} {val : Spec.Value .bits32}
    (hMem : (x, val) ∈ Spec.RC.pairs ps vs) :
    ∃ p ∈ ps, ∃ t, p.fvarId = x ∧ ImpureType.ofExpr? p.type = some t ∧ Spec.RC.HasType val t := by
  induction hIn with
  | nil => simp [Spec.RC.pairs] at hMem
  | @cons p v t ps' vs' hT hHas _ ih =>
      simp only [Spec.RC.pairs, List.zip_cons_cons, List.map_cons, List.mem_cons, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | hRest
      · exact ⟨p, List.mem_cons_self, t, rfl, hT, hHas⟩
      · obtain ⟨q, hq, t', hId, hTq, hHasq⟩ := ih hRest
        exact ⟨q, List.mem_cons_of_mem _ hq, t', hId, hTq, hHasq⟩

/-- Helper: connect `entryScope` to `ScopeKindsAligned`. -/
private theorem scopeKindsAligned_entry
    {decl : Spec.Decl} {input : SourceInput} {ty : ImpureType} {fn : Fir.Wasm.Function}
    (inputs : Spec.RC.Inputs decl.params.toList input.args.toList)
    (hParamsScal : ∀ p ∈ decl.params.toList, ∀ s, ImpureType.ofExpr? p.type = some (.scalar s) →
      findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId = some (scalarKind s).abiKind)
    (hParamsNonU8 : ∀ p ∈ decl.params.toList, ∀ t, ImpureType.ofExpr? p.type = some t → t ≠ .scalar .uint8 →
      findLocalKind? (fn.params.toList ++ fn.locals.toList) p.fvarId ≠ some .uint8) :
    ScopeKindsAligned (fn.params.toList ++ fn.locals.toList) (entryScope decl input ty) := by
  constructor
  · intro x sv hGet
    simp only [Spec.Scope.get, Spec.need, entryScope] at hGet
    cases hLk : List.lookup x (Spec.RC.pairs decl.params.toList input.args.toList).reverse with
    | none => simp [hLk] at hGet
    | some val =>
        simp only [hLk, Except.ok.injEq] at hGet
        subst hGet
        have hMem : (x, .scalar sv) ∈ Spec.RC.pairs decl.params.toList input.args.toList :=
          List.mem_reverse.mp (mem_of_lookup_eq_some hLk)
        obtain ⟨p, hp, t, hId, hT, hHas⟩ := pairs_mem_of_inputs inputs hMem
        subst hId
        have hEqT : t = .scalar sv.type := by
          unfold Spec.RC.HasType Spec.checkedValue at hHas
          by_cases hEV : (t == .erased || t == .void) = true
          · simp only [hEV, ↓reduceIte, Spec.ensure, bind, Except.bind, pure, Except.pure,
              Spec.Value.loc?, Spec.Value.matchesType] at hHas
            have hF : (ImpureType.tobject == ImpureType.scalar sv.type) = false := by
              cases sv.type <;> rfl
            simp [hF] at hHas
          · simp only [hEV, Bool.false_eq_true, ↓reduceIte, Spec.ensure, bind, Except.bind] at hHas
            by_cases hM : (Spec.Value.scalar sv).matchesType t = true
            · simp only [Spec.Value.matchesType] at hM
              have hBeqEq : ∀ (a b : ImpureType), (a == b) = true → a = b := by
                intro a b h
                cases a with
                | scalar x =>
                    cases b with
                    | scalar y => cases x <;> cases y <;> first | rfl | cases h
                    | _ => cases h
                | _ => cases b <;> first | rfl | cases h
              exact hBeqEq t (.scalar sv.type) hM
            · simp [hM] at hHas
        subst hEqT
        exact hParamsScal p hp sv.type hT
  · intro x ref hGet
    simp only [Spec.Scope.get, Spec.need, entryScope] at hGet
    cases hLk : List.lookup x (Spec.RC.pairs decl.params.toList input.args.toList).reverse with
    | none => simp [hLk] at hGet
    | some val =>
        simp only [hLk, Except.ok.injEq] at hGet
        subst hGet
        have hMem : (x, .object ref) ∈ Spec.RC.pairs decl.params.toList input.args.toList :=
          List.mem_reverse.mp (mem_of_lookup_eq_some hLk)
        obtain ⟨p, hp, t, hId, hT, hHas⟩ := pairs_mem_of_inputs inputs hMem
        subst hId
        have hNeU8 : t ≠ .scalar .uint8 := by
          intro hEqT; subst hEqT
          unfold Spec.RC.HasType Spec.checkedValue at hHas
          have h1 : (ImpureType.scalar .uint8 == .erased || ImpureType.scalar .uint8 == .void) = false := rfl
          have h2 : (ImpureType.scalar .uint8 == .object || ImpureType.scalar .uint8 == .tobject) = false := rfl
          have h3 : (ImpureType.scalar .uint8 == .tagged || ImpureType.scalar .uint8 == .tobject) = false := rfl
          cases ref <;> simp [h1, h2, h3, Spec.ensure, Spec.Value.matchesType, bind, Except.bind] at hHas
        exact hParamsNonU8 p hp t hT hNeU8

/-- Entry-level behavior theorem for any `ResetReuseBody` under `NoLocalFault`:
either both source and target terminate with matching trace, world, and related
return value / heap, OR the target exhausts with a genuine `ValidCut` that
contradicts `WithinCharge + SmallRun`. -/
theorem resetReuse_behavior_or_exhaust
    {tables : ClosureTables} {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
    {ty : ImpureType} {b : Nat} {hosts : FirTalos.Concrete.ResolvedHosts}
    {input : SourceInput} {init : TargetInit}
    (chain : ResetReuseBody body b)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (tablesEq : tables = ClosureTables.ofModule art.artifact.symbolic)
    (services : HostServices) (tgt : TargetOracle)
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle (HeapRel tables)
      HostedAbiMatches art.abi input)
    (safe : NoLocalFault mod entry oracle input)
    (start : RelatedStart (HeapRel tables) art input init) :
    (∃ finalRt v c am, ∃ finalStore : Wasm.Store Host,
      (∃ finalTime, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) finalTime = .inr ⟨.ret v, [], finalRt⟩) ∧
      finalRt.trace = #[] ∧
      finalRt.world = input.rt.world ∧
      finalRt.globals = input.rt.globals ∧
      PersistentPreserved input.rt.heap finalRt.heap ∧
      StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs ∧
      ∃ am', am.Extends am' ∧
        HeapRel tables finalRt.heap finalStore.host.runtime.heap am' ∧
        SpecValueRel am' c v ∧
        ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
          out = .terminates #[] input.rt.world
            ⟨⟨⟨finalStore.host.runtime.heap, init.state.caches⟩, c⟩, init.hostAddrs⟩) ∨
    (∃ witness,
      (WithinCharge init.state.mem input.rt.heap →
        ¬ (∀ k s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) k = .inr s →
          heapBytes s.rt.heap ≤ floorBytes)) ∧
      (hostedModel services).ValidCut tgt art.artifact art.exportSymbol init
        #[] input.rt.world witness ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .exhausted #[] input.rt.world witness) := by
  obtain ⟨_, _, f, selected, translated⟩ := compiled_function art
  obtain ⟨world, am, related, args⟩ := start
  obtain ⟨d, lookup, inputs⟩ := legal.args.params
  rw [found] at lookup; cases lookup
  obtain ⟨t, result, entered⟩ :=
    regular_start (oracle := oracle) accepted found regular isCode inputs
  rw [repr] at result; cases result
  have lower := chain.lowered art accepted found regular isCode
  have checked := (accepted_start accepted).1
  have unique := checkedModule_declarationParams_nodup checked found
  obtain ⟨order, compiled⟩ := regular_lower unique isCode lower
  obtain ⟨image⟩ := entry_locals (ty := ty) order unique inputs args translated
  -- Hygiene, `BodyDefaultLast`, and `localKinds` alignment
  have declMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have hyg : ImpureHygiene.declHygienic decl = true :=
    Array.all_eq_true_iff_forall_mem.mp (Spec.checkModule_sound checked).typed.hygiene decl declMem
  have hUniqueAll := ImpureHygiene.declHygienic_binderNamesUnique hyg
  simp only [ImpureHygiene.declBinders, isCode, ImpureHygiene.BinderNamesUnique] at hUniqueAll
  have hSplitAll := List.pairwise_append.mp hUniqueAll
  have uniqueBinders : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders body) := hSplitAll.2.1
  have envDisj : EnvDisjoint (entryScope decl input ty).env (ImpureHygiene.codeBinders body) := by
    intro y hSome b hb
    cases hLk : List.lookup y (entryScope decl input ty).env with
    | none => simp [hLk] at hSome
    | some val =>
        have hMem : (y, val) ∈ Spec.RC.pairs decl.params.toList input.args.toList :=
          List.mem_reverse.mp (mem_of_lookup_eq_some hLk)
        obtain ⟨p, hp, _, hId, _, _⟩ := pairs_mem_of_inputs inputs hMem
        subst hId
        exact hSplitAll.2.2 p.fvarId
          (by simp [ImpureHygiene.paramIds]; exact ⟨p, Array.mem_toList_iff.mp hp, rfl⟩) b hb
  have bodyDefLast : BodyDefaultLast body := by
    obtain ⟨_, g, _, _, hCodeOk⟩ := (Spec.checkModule_sound checked).typed.declarations decl declMem
    rw [isCode] at hCodeOk
    exact bodyDefaultLast_of_check hCodeOk
  obtain ⟨hParamsScal, bodyScal⟩ := chain.localKinds_aligned isCode hyg lower
  obtain ⟨hParamsNonU8, bodyNonU8⟩ := chain.localKinds_nonUInt8 isCode hyg lower
  have scKinds : ScopeKindsAligned
      (art.exportSymbol.symbolicFunction.params.toList ++ art.exportSymbol.symbolicFunction.locals.toList)
      (entryScope decl input ty) :=
    scopeKindsAligned_entry inputs hParamsScal hParamsNonU8
  -- Extract symbolic validation (`checkInstructions`) from `adapt_source_valid`
  have modValid := adapt_source_valid art.artifact.adaptedFromSource
  have fnMem : art.exportSymbol.symbolicFunction ∈ art.artifact.symbolic.functions.toList := by
    obtain ⟨_, _, atSrc, _, _, _⟩ := hostedLookupExport_source_fields art.exported
    exact List.mem_of_getElem? (by simpa using atSrc)
  have fnValid := Fir.Wasm.validateFunction_ok_of_validateModule
    art.artifact.symbolic art.exportSymbol.symbolicFunction modValid fnMem
  obtain ⟨flValid, hValidBody⟩ := Fir.Wasm.checkInstructions_ok_of_validateFunction
    art.artifact.symbolic art.exportSymbol.symbolicFunction fnValid
  have hLocNodup := Fir.Wasm.localNamesNodup_of_validateFunction
    art.artifact.symbolic art.exportSymbol.symbolicFunction fnValid
  let vctx := Fir.Wasm.validationContext art.artifact.symbolic.checkIndex
    art.artifact.symbolic art.exportSymbol.symbolicFunction
  have vctxKinds : ∀ x, vctx.localKind? x =
      findLocalKind? (art.exportSymbol.symbolicFunction.params.toList ++
        art.exportSymbol.symbolicFunction.locals.toList) x := by
    intro x
    simpa [vctx, Array.toList_append] using
      validationContext_localKind?_eq_findLocalKind? art.artifact.symbolic
        art.exportSymbol.symbolicFunction x hLocNodup
  -- Emit `instructions` and invoke `ResetReuseBody.run_or_exhaust`
  unfold FirTalos.function at translated
  cases prog : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
      art.exportSymbol.symbolicFunction.body with
  | error => simp [prog, bind, Except.bind] at translated
  | ok code =>
      simp [prog, bind, Except.bind, pure, Except.pure] at translated
      subst f
      let store0 := entryStore art.artifact init (services.externals tgt)
      have desc0 : store0.host.closureDescriptors = tables.descriptors := by
        rw [tablesEq]; rfl
      have keptSc : KeepsResult (entryScope decl input ty) := by
        intro t' h; cases h; exact kept
      have hValid' : Fir.Wasm.checkInstructions { vctx with labels := [] } (some [])
          art.exportSymbol.symbolicFunction.body = .ok flValid := hValidBody
      rcases chain.run_or_exhaust (time := 0)
        (initial := entryFrame store0 _ init)
        (outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction)
        (store := store0) (cache := fun _ => init.state.caches) (trap := services.trap tgt)
        (vctx := vctx) (vLabels := []) (sValid := []) (flValid := flValid)
        accepted admissible legal.args legal.owned safe entered rfl rfl rfl keptSc
        rfl vctxKinds bodyScal bodyNonU8 uniqueBinders envDisj bodyDefLast
        (fun _ h => by simp [entryScope] at h) (fun _ _ h => by simp [entryScope] at h)
        compiled prog image scKinds rfl related.heap desc0 rfl
        art.artifact.adaptedFromSource resolved (FrameStack.nil) hValid' rfl with
        ⟨fN, fTime, fRt, v, c, am', fStore, fSrc, fTr, fW, fGl, fPers, ext, fHeap, fVal, _, _, fTerm⟩ |
        ⟨fAt, witness, cut, noRoom, idxEq, classified, live, stopped⟩
      · left
        refine ⟨fRt, v, c, am, fStore, ⟨fN, fSrc⟩, fTr.trans legal.trace, fW, fGl, fPers, related,
          am', ext, fHeap, fVal, ?_⟩
        intro out
        rw [hostedModel.behaves_empty services tgt art resolved empty,
          localBehaves_iff_terminal resolved selected fTerm]
        simp [filterMapEvents, keepHost, store0, entryStore, initialStore, initialHost, world]
      · right
        have fresh : store0.host.runtime.trace = #[] := rfl
        have worldStore0 : store0.host.runtime.world = input.rt.world := by
          simp [store0, entryStore, world]
        rw [fresh, worldStore0] at classified stopped
        cases idxEq
        refine ⟨witness, noRoom, ?_, ?_⟩
        · refine ⟨by simp [initializeInstance_empty empty, entryStore, initialStore, initialHost], ?_, ?_⟩
          · intro hosts' f' hRes hSel
            cases resolved.symm.trans hRes
            rw [selected] at hSel; cases hSel
            rw [initializeInstance_empty empty, readInstance_empty empty]
            exact live
          · have hCutEq : initializeInstance art.artifact init (services.externals tgt) = store0 :=
              initializeInstance_empty empty
            refine ⟨hosts, _, #[], resolved, selected, ?_, ?_, by simp⟩
            · exact hCutEq ▸ cut
            · generalize hInitStore : initializeInstance art.artifact init (services.externals tgt) =
                stInit at hCutEq ⊢
              cases hCutEq
              exact classified
        · intro out
          rw [hostedModel.behaves_empty services tgt art resolved empty,
            localBehaves_iff_terminal resolved selected stopped]
          simp [filterMapEvents, keepHost]

/-! ## Section 4: Universally quantified `MeetsContract` theorems -/

/-- **Universally quantified `MeetsContract` theorem for `ResetReuseProgram`**
(Tier 1 `Accepted` entries with closed returns, ordinary traps, and static
allocation budget within the 4 GiB Wasm32 headroom).

Covers arbitrary finite compositions of:
- `isShared` branching and multi-arm `UInt8` / object `cases` dispatch
- destructive constructor updates (`oset`, `uset`, `sset` for all 6 packed
  scalar types, `setTag`) and shallow `del` on mixed heaps
- heap-allocating reference constructors and immediate empty constructors
- checked/unchecked nonpersistent `inc`/`dec` and persistent `inc`/`dec`
- scalar literals and read-only projections (`oproj`/`uproj`/`sproj`/`unbox`/`isShared`)
- arbitrary-arity nested local joins (`jp`/`jmp`)
- scalar, tagged, or heap-object returns (`ty ≠ .erased ∧ ty ≠ .void`). -/
theorem ResetReuseProgram.meetsContract
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
    {ty : ImpureType} {b : Nat}
    (fragment : ResetReuseProgram mod.program)
    (chain : ResetReuseBody body b)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (fitsBudget : heapBase + floorBytes + b ≤ wordModulus)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt)) :
    MeetsContract (hostedModel services) art oracle tgt := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (meets_contract_iff (H := HeapRel tables) (hostedModel services) art rfl oracle tgt).mpr
  obtain ⟨hosts, resolved⟩ := fragment.resolved_hosts art accepted
  have empty := fragment.empty_initializers art
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨out, runs⟩ := (hostedModel services).total tgt art.artifact art.exportSymbol dst
    exact ⟨_, out, runs, rfl⟩
  · intro src dst legal start out run
    by_cases safe : NoLocalFault mod entry oracle src
    · rcases resetReuse_behavior_or_exhaust chain art accepted admissible found regular isCode
        repr kept resolved empty rfl services tgt legal safe start with
        ⟨finalRt, v, c, am, finalStore, ⟨fTime, final⟩, fTr, fW, fGl, fPers, related,
          am', ext, fHeap, fVal, runs⟩ |
        ⟨witness, _, validCut, runs⟩
      · rw [(runs out).mp run]
        obtain ⟨d, hLook, hIns⟩ := legal.args.params
        rw [found] at hLook; cases hLook
        obtain ⟨t0, hRepr0, hAt2⟩ :=
          regular_start (oracle := oracle) accepted found regular isCode hIns
        rw [repr] at hRepr0; cases hRepr0
        obtain ⟨fTime', v', finalRt', final', _, _, hHasTy'⟩ :=
          resetReuse_source_terminates_aux safe (sizeOf body) chain (Nat.le_refl _) hAt2 rfl rfl rfl trivial
        obtain ⟨_, hVEq, _⟩ := atTime_ret_unique final final'
        subst hVEq
        have ownedFinal :=
          owned_return_of_accepted accepted found regular repr legal.args legal.owned admissible final hHasTy'
        refine ⟨_, source_of_owned_return legal.trace final ownedFinal, ?_, fW.symm, ?_⟩
        · simp [publicObservedTrace, fTr, Spec.publicTrace, TraceRel]
        · have cachesRel' : CachesRel am' finalRt.globals dst.state.caches := by
            rw [fGl]
            refine ⟨related.caches.1, ?_⟩
            intro i h1 h2
            obtain ⟨hName, hVal⟩ := related.caches.2 i h1 h2
            exact ⟨hName, hVal.mono ext⟩
          have genuine' : GenuineCaches mod oracle finalRt :=
            genuineCaches_of_persistentPreserved legal.owned.heap legal.caches fGl fPers
          exact ResultRel.of_owned_return (init := dst)
            (out := ⟨finalStore.host.runtime.heap, dst.state.caches⟩)
            related.host (fun _ _ _ h => ext _ _ h) fHeap cachesRel' genuine' ownedFinal fVal
      · rw [(runs out).mp run]
        obtain ⟨d, hLook, hIns⟩ := legal.args.params
        rw [found] at hLook; cases hLook
        obtain ⟨t0, hRepr0, hAt2⟩ :=
          regular_start (oracle := oracle) accepted found regular isCode hIns
        rw [repr] at hRepr0; cases hRepr0
        obtain ⟨fTime, v, finalRt, final, fTr, fW, hHasTy⟩ :=
          resetReuse_source_terminates_aux safe (sizeOf body) chain (Nat.le_refl _) hAt2 rfl rfl rfl trivial
        have ownedFinal :=
          owned_return_of_accepted accepted found regular repr legal.args legal.owned admissible final hHasTy
        have hSrc := source_of_owned_return legal.trace final ownedFinal
        rw [fTr, legal.trace, fW] at hSrc
        refine ⟨_, hSrc, validCut, ⟨by simp [publicObservedTrace, Spec.publicTrace],
          fun i hi => by simp at hi⟩, fun _ => rfl⟩
    · -- Source faults (`¬ NoLocalFault`): source produces `.goesWrong #[]`
      have hFault : ∃ n, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry src.args src.rt) n = .inl (.goesWrong src.rt.trace) := by
        by_contra hAll; apply safe; intro n h; exact hAll ⟨n, h⟩
      obtain ⟨nBad, hBad⟩ := hFault
      have hSrcWrong : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry src (.goesWrong #[]) :=
        ⟨legal.trace, .goesWrong src.rt.trace, .finite hBad, by simp [legal.trace, Spec.publicTrace]⟩
      refine ⟨.goesWrong #[], hSrcWrong, ?_⟩
      cases out with
      | terminates _ _ _ | definedFail _ _ _ | silentDiverges _ _ | goesWrong _ =>
          exact ⟨by simp, fun i hi => by simp at hi⟩
      | reacts _ =>
          exact fun i hi => by simp at hi
      | exhausted tr w ev =>
          rcases chain.ends_or_validCut art accepted found regular isCode resolved empty
            services tgt ordinary (.exhausted tr w ev) run with hNo | ⟨tr', w', ev', hEq, hCut, _⟩
          · exact False.elim (hNo tr w ev rfl)
          · cases hEq
            exact ⟨hCut, .inr ⟨by simp, fun i hi => by simp at hi⟩⟩
  · -- `NoExhaustionWithinHeadroom`: holds unconditionally via static budget `b`!
    intro src dst legal start headroom tr w ev exhausted
    obtain ⟨withinCharge, _, srcOracle, _, _, small⟩ := headroom
    have hCur0 : dst.state.mem.heapCursor ≤ heapBase + floorBytes := by
      have hBytes0 : heapBytes src.rt.heap ≤ floorBytes := small.heap (n := 0) rfl
      unfold WithinCharge at withinCharge
      omega
    rcases chain.ends_or_validCut art accepted found regular isCode resolved empty
      services tgt ordinary (.exhausted tr w ev) exhausted with hNo | ⟨_, _, _, _, _, hGt⟩
    · exact hNo tr w ev rfl
    · omega
  · intro src dst legal start tr w ev cut
    exact hostedModel.cut_real cut

/-- **Universally quantified `MeetsContract` theorem for strictly checked
`ResetReuseProgram` entries** (`Spec.checkOwnership .bits32 mod entry = .ok ()`).

Requires NO external `ClosedReturn`, NO `OrdinaryTraps`, and NO static budget
cap: strict ownership guarantees `NoLocalFault` and closed returns on every
legal input, so `ResetReuseBody.run_or_exhaust` + `smallRun_transport_resetReuse`
discharge the entire `MeetsContract` obligation directly. -/
theorem ResetReuseProgram.meetsContract_of_checkOwnership
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
    {ty : ImpureType} {b : Nat}
    (fragment : ResetReuseProgram mod.program)
    (chain : ResetReuseBody body b)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (meets_contract_iff (H := HeapRel tables) (hostedModel services) art rfl oracle tgt).mpr
  obtain ⟨hosts, resolved⟩ := fragment.resolved_hosts art accepted
  have empty := fragment.empty_initializers art
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨out, runs⟩ := (hostedModel services).total tgt art.artifact art.exportSymbol dst
    exact ⟨_, out, runs, rfl⟩
  · intro src dst legal start out run
    have safe := noLocalFault_of_checkOwnership strict legal.args legal.owned legal.trace admissible
    rcases resetReuse_behavior_or_exhaust chain art accepted admissible found regular isCode
      repr kept resolved empty rfl services tgt legal safe start with
      ⟨finalRt, v, c, am, finalStore, ⟨_, final⟩, fTr, fW, fGl, fPers, related,
        am', ext, fHeap, fVal, runs⟩ |
      ⟨witness, _, validCut, runs⟩
    · rw [(runs out).mp run]
      have ownedFinal := owned_return_of_checkOwnership strict legal.args legal.owned admissible final
      refine ⟨_, source_of_owned_return legal.trace final ownedFinal, ?_, fW.symm, ?_⟩
      · simp [publicObservedTrace, fTr, Spec.publicTrace, TraceRel]
      · have cachesRel' : CachesRel am' finalRt.globals dst.state.caches := by
          rw [fGl]
          refine ⟨related.caches.1, ?_⟩
          intro i h1 h2
          obtain ⟨hName, hVal⟩ := related.caches.2 i h1 h2
          exact ⟨hName, hVal.mono ext⟩
        have genuine' : GenuineCaches mod oracle finalRt :=
          genuineCaches_of_persistentPreserved legal.owned.heap legal.caches fGl fPers
        exact ResultRel.of_owned_return (init := dst)
          (out := ⟨finalStore.host.runtime.heap, dst.state.caches⟩)
          related.host (fun _ _ _ h => ext _ _ h) fHeap cachesRel' genuine' ownedFinal fVal
    · rw [(runs out).mp run]
      obtain ⟨d, hLook, hIns⟩ := legal.args.params
      rw [found] at hLook; cases hLook
      obtain ⟨t0, hRepr0, hAt2⟩ :=
        regular_start (oracle := oracle) accepted found regular isCode hIns
      rw [repr] at hRepr0; cases hRepr0
      obtain ⟨_, v, finalRt, final, fTr, fW, _⟩ :=
        resetReuse_source_terminates_aux safe (sizeOf body) chain (Nat.le_refl _) hAt2 rfl rfl rfl trivial
      have ownedFinal := owned_return_of_checkOwnership strict legal.args legal.owned admissible final
      have hSrc := source_of_owned_return legal.trace final ownedFinal
      rw [fTr, legal.trace, fW] at hSrc
      refine ⟨_, hSrc, validCut, ⟨by simp [publicObservedTrace, Spec.publicTrace],
        fun i hi => by simp at hi⟩, fun _ => rfl⟩
  · intro src dst legal start headroom tr w ev exhausted
    obtain ⟨withinCharge, _, srcOracle, _, _, small⟩ := headroom
    have safe := noLocalFault_of_checkOwnership strict legal.args legal.owned legal.trace admissible
    obtain ⟨d, hLook, hIns⟩ := legal.args.params
    rw [found] at hLook; cases hLook
    have smallBound := smallRun_transport_resetReuse (o₁ := oracle) chain accepted found regular isCode hIns small
    rcases resetReuse_behavior_or_exhaust chain art accepted admissible found regular isCode
      repr kept resolved empty rfl services tgt legal safe start with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, runs⟩ |
      ⟨_, noRoom, _, _⟩
    · cases (runs _).mp exhausted
    · exact noRoom withinCharge smallBound
  · intro src dst legal start tr w ev cut
    exact hostedModel.cut_real cut

end FirTalos.HostedSteps

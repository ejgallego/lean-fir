module

public import FirTalos.ConcreteReuse
public import Fir.Wasm.Concrete.ResetReuseCorrectness

/-!
# Frontier growth for successful allocations

The hosted implementation can allocate at the frontier or take an existing
block from a released list. A successful call never reduces the cursor.
These results apply to arbitrary stores without a well-formedness premise.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Concrete
open Fir.Wasm Fir.Wasm.Concrete

theorem allocObject_cursor_mono {s t : MemoryState} {kind : ObjectKind}
    {payloadBytes : Nat} {persistent : Bool} {aux0 aux1 aux2 aux3 : UInt32}
    {address : Word32}
    (h : s.allocateObject kind payloadBytes persistent aux0 aux1 aux2 aux3 = .ok (t, address)) :
    s.heapCursor ≤ t.heapCursor := by
  obtain ⟨middle, halloc, _, hcursor, _⟩ :=
    MemoryState.allocateObject_header s t kind payloadBytes persistent aux0 aux1 aux2 aux3 address h
  have post := MemoryState.allocate_spec s middle
    (align8 (headerBytes + payloadBytes)) address halloc
  rw [hcursor, post.cursor]
  exact Nat.le_trans (align8_ge _) (Nat.le_add_right _ _)

theorem allocateNatural_cursor_mono {s t : MemoryState} {value : Nat} {word : Word32}
    (h : allocateNatural s value = .ok (t, word)) : s.heapCursor ≤ t.heapCursor := by
  unfold allocateNatural at h
  split at h
  · unfold encodeTagged at h
    split at h
    · injection h with pairEq
      cases pairEq
      exact Nat.le_refl _
    · cases h
  · simp only [bind, Except.bind] at h
    cases hcount : checkedPayloadCount s (naturalLimbBytes * (naturalLimbs value).length)
        "natural limb count" (naturalLimbs value).length with
    | error failure =>
      rw [hcount] at h
      cases h
    | ok count =>
      rw [hcount] at h
      simp only at h
      cases halloc : s.allocateObject .natural
          (naturalLimbBytes * (naturalLimbs value).length) false bigNaturalMarker count with
      | error failure =>
        rw [halloc] at h
        cases h
      | ok pair =>
        rcases pair with ⟨middle, address⟩
        rw [halloc] at h
        simp only [liftMemory] at h
        cases hw : writeNaturalLimbs middle.memory address.value 0 (naturalLimbs value) with
        | error failure =>
          rw [hw] at h
          cases h
        | ok memory =>
          rw [hw] at h
          injection h with pairEq
          cases pairEq
          have hm := allocObject_cursor_mono (s := s) (t := middle) halloc
          simpa using hm

theorem allocateString_cursor_mono {s t : MemoryState} {value : String} {word : Word32}
    (h : allocateString s value = .ok (t, word)) : s.heapCursor ≤ t.heapCursor := by
  rw [allocateString_eq (allocateString_small h)] at h
  simp only [bind, Except.bind] at h
  cases hcount : checkedPayloadCount s (stringUtf8Bytes value).length
      "string UTF-8 byte count" (stringUtf8Bytes value).length with
  | error failure =>
    rw [hcount] at h
    cases h
  | ok count =>
    rw [hcount] at h
    simp only at h
    cases halloc : s.allocateObject .string (stringUtf8Bytes value).length false
        stringUtf8Marker count with
    | error failure =>
      rw [halloc] at h
      cases h
    | ok pair =>
      rcases pair with ⟨middle, address⟩
      rw [halloc] at h
      simp only [liftMemory] at h
      cases hw : writeStringBytes middle.memory address.value 0 (stringUtf8Bytes value) with
      | error failure =>
        rw [hw] at h
        cases h
      | ok memory =>
        rw [hw] at h
        injection h with pairEq
        cases pairEq
        have hm := allocObject_cursor_mono (s := s) (t := middle) halloc
        simpa using hm

theorem allocateConstructor_cursor_mono {s t : MemoryState}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array Word32} {word : Word32}
    (h : allocateConstructor s info fields = .ok (t, word)) :
    s.heapCursor ≤ t.heapCursor := by
  unfold allocateConstructor at h
  simp only [bind, Except.bind] at h
  by_cases heq : fields.size = info.size
  · simp [heq] at h
    cases htag : uint32Field "constructor tag" info.cidx with
    | error failure => simp [htag] at h
    | ok tag =>
      simp [htag] at h
      by_cases hz : (info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0
      · simp [hz] at h
        cases hfits : Fir.LeanIR.Spec.layoutFits .bits32 .leanC info with
        | false => simp [hfits] at h
        | true =>
          simp [hfits] at h
          unfold encodeTagged at h
          split at h
          · injection h with pairEq
            cases pairEq
            exact Nat.le_refl _
          · cases h
      · simp [hz] at h
        cases hobj : uint32Field "object-field count" info.size with
        | error failure => simp [hobj] at h
        | ok objectCount =>
          simp [hobj] at h
          cases husize : uint32Field "usize-field count" info.usize with
          | error failure => simp [husize] at h
          | ok usizeCount =>
            simp [husize] at h
            cases hscalar : uint32Field "scalar byte count" info.ssize with
            | error failure => simp [hscalar] at h
            | ok scalarBytes =>
              simp [hscalar] at h
              cases halloc : s.allocateObject .constructor
                  ((ConstructorLayout.ofInfo info).allocationBytes - headerBytes) false
                  tag objectCount usizeCount scalarBytes with
              | error failure =>
                  simp [halloc, liftMemory] at h
              | ok pair =>
                rcases pair with ⟨middle, address⟩
                simp [halloc] at h
                simp only [liftMemory] at h
                cases hw : writeObjectFields middle.memory address.value 0 fields.toList with
                | error failure =>
                    simp [hw] at h
                | ok memory =>
                  simp [hw] at h
                  injection h with pairEq
                  cases pairEq
                  have hm := allocObject_cursor_mono (s := s) (t := middle) halloc
                  simpa using hm
  · simp [heq] at h

theorem allocateClosure_cursor_mono {s t : MemoryState}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {function : Lean.Name} {arity : Nat} {captureKinds : Array AbiKind}
    {captures : Array LaneValue} {word : Word32}
    (h : allocateClosure s dispatch descriptors function arity captureKinds captures =
        .ok (t, word)) : s.heapCursor ≤ t.heapCursor := by
  unfold allocateClosure at h
  simp only [bind, Except.bind] at h
  by_cases hcount : captureKinds.size = captures.size
  · simp [hcount] at h
    by_cases hfixed : captures.size < arity
    · simp [hfixed] at h
      cases htarget : closureTargetId dispatch function with
      | error failure => simp [htarget] at h
      | ok targetId =>
        simp [htarget] at h
        cases hdescriptor : closureDescriptorId descriptors captureKinds with
        | error failure => simp [hdescriptor] at h
        | ok descriptorId =>
          simp [hdescriptor] at h
          cases harity : uint32Field "closure arity" arity with
          | error failure => simp [harity] at h
          | ok arityField =>
            simp [harity] at h
            cases hfixedField : uint32Field "closure fixed count" captures.size with
            | error failure => simp [hfixedField] at h
            | ok fixedField =>
              simp [hfixedField] at h
              cases halloc : s.allocateObject .closure
                  ((ClosureLayout.ofCaptures captureKinds).allocationBytes - headerBytes)
                  false targetId arityField fixedField descriptorId with
              | error failure =>
                  simp [halloc, liftMemory] at h
              | ok pair =>
                rcases pair with ⟨middle, address⟩
                simp [halloc] at h
                simp only [liftMemory] at h
                cases hw : middle.memory.writeClosureCaptures address.value 0
                    (captureKinds.toList.zip captures.toList) with
                | error failure =>
                    simp [hw] at h
                | ok memory =>
                  simp [hw] at h
                  injection h with pairEq
                  cases pairEq
                  have hm := allocObject_cursor_mono (s := s) (t := middle) halloc
                  simpa using hm
    · simp [hfixed] at h
  · simp [hcount] at h

theorem allocateBoxedScalar_cursor_mono {s t : MemoryState}
    {scalar : BoxedScalar} {word : Word32}
    (h : allocateBoxedScalar s scalar = .ok (t, word)) :
    s.heapCursor ≤ t.heapCursor := by
  unfold allocateBoxedScalar at h
  simp only [bind, Except.bind, boxedPayloadBytes] at h
  cases halloc : s.allocateObject .boxed 8 false scalar.kind.code
      (UInt32.ofNat (concreteBytes scalar.kind.abiKind)) with
  | error failure =>
    simp [halloc, liftMemory] at h
  | ok pair =>
    rcases pair with ⟨middle, address⟩
    simp [halloc] at h
    simp only [liftMemory] at h
    cases hw : middle.memory.writeUInt64 (address.value + headerBytes) scalar.payload with
    | error failure =>
      simp [hw] at h
    | ok memory =>
      simp [hw] at h
      injection h with pairEq
      cases pairEq
      have hm := allocObject_cursor_mono (s := s) (t := middle) halloc
      simpa using hm

theorem boxScalar_cursor_mono {s t : MemoryState}
    {scalar : BoxedScalar} {word : Word32}
    (h : boxScalar s scalar = .ok (t, word)) : s.heapCursor ≤ t.heapCursor := by
  unfold boxScalar at h
  split at h
  · unfold encodeTagged at h
    split at h
    · injection h with pairEq
      cases pairEq
      exact Nat.le_refl _
    · cases h
  · have hm := allocateBoxedScalar_cursor_mono (s := s) (t := t) h
    exact hm

/-- If the released list provides a block, the frontier stays fixed.
Both fallback paths delegate to the original allocator. -/
theorem allocateIn_cursor_mono
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    {blocks : ReleasedBlockIndex} {s t : MemoryState} {remaining : ReleasedBlockIndex}
    {word : Word32}
    (opMono : ∀ {before after : MemoryState} {address : Word32},
      op before = .ok (after, address) → before.heapCursor ≤ after.heapCursor)
    (h : allocateIn op blocks s = .ok (t, remaining, word)) :
    s.heapCursor ≤ t.heapCursor := by
  unfold allocateIn at h
  cases hinit : op MemoryState.initial with
  | error failure =>
    simp [hinit] at h
    cases hs : op s with
    | error err => simp [hs, Except.map] at h
    | ok pair =>
      rcases pair with ⟨after, address⟩
      simp [hs, Except.map] at h
      rcases h with ⟨hstate, _, _⟩
      subst t
      exact opMono hs
  | ok initialPair =>
    rcases initialPair with ⟨initialAfter, initialAddress⟩
    cases htake : blocks.takeExact (initialAfter.heapCursor - MemoryState.initial.heapCursor) with
    | none =>
      simp [hinit, htake] at h
      cases hs : op s with
      | error err => simp [hs, Except.map] at h
      | ok pair =>
        rcases pair with ⟨after, address⟩
        simp [hs, Except.map] at h
        rcases h with ⟨hstate, _, _⟩
        subst t
        exact opMono hs
    | some found =>
      rcases found with ⟨block, rest⟩
      simp [hinit, htake] at h
      rcases h with ⟨hstate, _, _⟩
      subst t
      simp [MemoryState.moveTo]

theorem allocStep_cursor_mono
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    {store : Wasm.Store Host} {vs : List Wasm.Value} {after : Wasm.Store Host}
    (opMono : ∀ {before result : MemoryState} {address : Word32},
      op before = .ok (result, address) → before.heapCursor ≤ result.heapCursor)
    (h : allocStep op store = .Return vs after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold allocStep at h
  cases hall : allocateIn op store.host.runtime.heap.released store.host.runtime.heap with
  | error failure => simp [hall, trap] at h
  | ok allocated =>
    rcases allocated with ⟨heap, blocks, address⟩
    simp [hall] at h
    rcases h with ⟨_, hstore⟩
    subst after
    have hm := allocateIn_cursor_mono opMono hall
    simpa [setHeap, replaceHeap, clearFailure] using hm

theorem naturalLiteralReuse_cursor_mono {value : Nat} {store after : Wasm.Store Host}
    {args vs : List Wasm.Value}
    (h : naturalLiteralReuse value store args = .Return vs after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold naturalLiteralReuse at h
  cases args with
  | nil =>
    have hm := allocStep_cursor_mono (op := fun state => allocateNatural state value)
      (opMono := by
        intro before result address halloc
        exact allocateNatural_cursor_mono halloc) h
    simpa [clearFailure] using hm
  | cons arg rest => cases h

theorem stringLiteralReuse_cursor_mono {value : String} {store after : Wasm.Store Host}
    {args vs : List Wasm.Value}
    (h : stringLiteralReuse value store args = .Return vs after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold stringLiteralReuse at h
  cases args with
  | nil =>
    have hm := allocStep_cursor_mono (op := fun state => allocateString state value)
      (opMono := by
        intro before result address halloc
        exact allocateString_cursor_mono halloc) h
    simpa [clearFailure] using hm
  | cons arg rest => cases h

theorem allocCtorReuse_cursor_mono {info : Lean.Compiler.LCNF.CtorInfo}
    {fieldKinds : Array AbiKind} {store after : Wasm.Store Host}
    {args vs : List Wasm.Value}
    (h : allocCtorReuse info fieldKinds store args = .Return vs after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold allocCtorReuse at h
  by_cases hlen : args.length = fieldKinds.size
  · simp [hlen] at h
    cases hdecode : decodeConstructorWords 0 args with
    | error failure => simp [hdecode, trap] at h
    | ok fields =>
      simp [hdecode] at h
      have hm := allocStep_cursor_mono
        (op := fun state => allocateConstructor state info fields.toArray)
        (opMono := by
          intro before result address halloc
          exact allocateConstructor_cursor_mono halloc) h
      simpa [clearFailure] using hm
  · simp [hlen, trap] at h

theorem boxReuse_cursor_mono {kind : BoxedScalarKind} {store after : Wasm.Store Host}
    {args vs : List Wasm.Value}
    (h : boxReuse kind store args = .Return vs after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold boxReuse at h
  cases args with
  | nil => cases h
  | cons physical rest =>
    cases rest with
    | cons extra more => cases h
    | nil =>
      cases hdecode : decodeBoxedScalar kind physical with
      | error failure => simp [hdecode, trap] at h
      | ok scalar =>
        simp [hdecode] at h
        have hm := allocStep_cursor_mono (op := fun state => boxScalar state scalar)
          (opMono := by
            intro before result address halloc
            exact boxScalar_cursor_mono halloc) h
        simpa [clearFailure] using hm

theorem partialApplyReuse_cursor_mono {function : Lean.Name} {arity fixed : Nat}
    {fieldKinds : Array AbiKind} {store after : Wasm.Store Host}
    {args vs : List Wasm.Value}
    (h : partialApplyReuse function arity fixed fieldKinds store args = .Return vs after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold partialApplyReuse at h
  by_cases hlen : args.length = fixed
  · simp [hlen] at h
    cases hdecode : decodePhysicalLanes 0 fieldKinds.toList args with
    | error failure => simp [hdecode, trap] at h
    | ok captures =>
      simp [hdecode] at h
      have hm := allocStep_cursor_mono
        (op := fun state => allocateClosure state store.host.closureDispatch
          store.host.closureDescriptors function arity fieldKinds captures.toArray)
        (opMono := by
          intro before result address halloc
          exact allocateClosure_cursor_mono halloc) h
      simpa [clearFailure] using hm
  · simp [hlen, trap] at h

/-! ## Reset and reuse -/

theorem resetStep_cursor_mono {count : Nat} {store after : Wasm.Store Host}
    {args vs : List Wasm.Value}
    (returned : resetStep count store args = .Return vs after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  cases args with
  | nil => simp [resetStep] at returned; cases returned
  | cons value rest =>
      cases rest with
      | cons value' rest => simp [resetStep] at returned; cases returned
      | nil =>
          cases value with
          | i32 bits =>
              let initial := clearFailure store
              change (match resetObject initial.host.runtime.heap count (Word32.ofUInt32 bits)
                  initial.host.closureDescriptors with
                | .ok (heap, token) =>
                    Wasm.HostResult.Return [.i32 (UInt32.ofNat token.value)] (replaceHeap initial heap)
                | .error failure => trap initial (.runtime failure.toTrap)) =
                  Wasm.HostResult.Return vs after at returned
              cases operation : resetObject initial.host.runtime.heap count
                  (Word32.ofUInt32 bits) initial.host.closureDescriptors with
              | error failure => simp [operation] at returned; cases returned
              | ok pair =>
                  rcases pair with ⟨heap, token⟩
                  simp only [operation] at returned
                  cases returned
                  have hCursor := resetObject_preserves_heapCursor operation
                  simpa [initial, clearFailure, replaceHeap] using hCursor.symm.le
          | _ => simp [resetStep] at returned; cases returned

private theorem reuseObject_cursor_ge
    {state result : MemoryState} {token word : Word32}
    {info : Lean.Compiler.LCNF.CtorInfo} {updateHeader : Bool}
    {fields : Array Word32}
    (reused : reuseObject state token info updateHeader fields = .ok (result, word)) :
    state.heapCursor ≤ result.heapCursor := by
  by_cases zero : token == Word32.zero
  · unfold reuseObject at reused
    rw [ite_eq_left zero] at reused
    exact allocateConstructor_cursor_mono reused
  · have preserved := reuseObject_nonzero_preserves_heapCursor
      (nonzero := by simpa using zero) reused
    exact preserved.symm.le

theorem reuseStep_cursor_mono {info : Lean.Compiler.LCNF.CtorInfo} {updateHeader : Bool}
    {fieldKinds : Array Fir.Wasm.AbiKind} {resultKind : Fir.Wasm.AbiKind}
    {store after : Wasm.Store Host} {args vs : List Wasm.Value}
    (returned : reuseStep info updateHeader fieldKinds resultKind store args = .Return vs after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold reuseStep at returned
  by_cases arity : args.length = fieldKinds.size + 1
  · cases decoded : decodeReuseWords args with
    | error failure => rw [ite_eq_left arity, decoded] at returned; cases returned
    | ok pair =>
        rcases pair with ⟨token, fields⟩
        rw [ite_eq_left arity] at returned
        simp only [decoded] at returned
        cases reused : reuseObject (clearFailure store).host.runtime.heap token info updateHeader fields.toArray with
        | error failure => rw [reused] at returned; cases returned
        | ok pair =>
            rcases pair with ⟨heap, word⟩
            rw [reused] at returned
            cases returned
            have hCursor := reuseObject_cursor_ge reused
            simpa [clearFailure, replaceHeap] using hCursor
  · rw [ite_eq_right arity] at returned
    cases returned

end FirTalos.Concrete

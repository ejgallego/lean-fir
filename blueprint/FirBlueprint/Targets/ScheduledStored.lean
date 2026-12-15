import FirBlueprint.Targets.ScheduledHeader
import FirBlueprint.Targets.PairHeader
import FirBlueprint.Targets.WarmPost
import Fir.Wasm.Concrete.HeapRefinement
import Fir.Wasm.Concrete.ClosureProjectionCorrectness

/-! For any `Invocation` with `1 < q.owners`, `q.consumed` keeps the singleton
closure cell at location `0` live with reference count `q.owners - 1`. From any
`LiveHeapRel heap w q.consumed`, this module derives the live closure header,
the physical capture-0 field readback at `closureCaptureAddress addr.value 0`
(`addr.value + headerBytes`) with canonical zero high padding, the runtime
`projectClosureCapture` projection at `.tobject` (requiring no extra dispatch
or header premise beyond `w`'s tables), and `readTag heap word = .ok q.a` for
arbitrary `q.a : UInt64` (covering both 31-bit immediates and promoted heap
tags without assuming equality with any initial input word). -/

open Lean Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem scheduledStored_abiKind_refines_tobject
    {actual k : AbiKind}
    (h1 : actual.refines k = true)
    (h2 : k.refines .tobject = true) :
    actual.refines .tobject = true ∧ actual.valueType = .i32 := by
  cases actual <;> cases k <;> simp_all [AbiKind.refines, AbiKind.valueType]

private theorem scheduledStored_readWord32_to_readUInt32
    {memory : LinearMemory} {pos : Nat} {word : Word32}
    (hread : memory.readWord32 pos = .ok word) :
    memory.readUInt32 pos = .ok (UInt32.ofNat word.value) := by
  unfold LinearMemory.readWord32 at hread
  cases hu : memory.readUInt32 pos with
  | error e =>
      rw [hu] at hread
      cases hread
  | ok u =>
      rw [hu] at hread
      simp only [Bind.bind, Except.bind] at hread
      have huLt : u.toNat < wordModulus := by
        simpa [wordModulus] using u.toNat_lt
      simp only [Word32.ofNat?, huLt, ↓reduceDIte] at hread
      have hwEq : (⟨u.toNat, huLt⟩ : Word32) = word := Except.ok.inj hread
      have hval : word.value = u.toNat := (congrArg Word32.value hwEq).symm
      rw [hval, UInt32.ofNat_toNat]

private theorem scheduledStored_readClosureCapture_i32_ok
    {memory : LinearMemory} {pos : Nat} {k : AbiKind} {word : Word32}
    (hk : k.valueType = .i32)
    (hread : memory.readClosureCapture pos k = .ok (.word32 word)) :
    memory.readWord32 pos = .ok word ∧
    memory.readUInt32 pos = .ok (UInt32.ofNat word.value) ∧
    memory.readUInt32 (pos + 4) = .ok 0 := by
  unfold LinearMemory.readClosureCapture at hread
  rw [hk] at hread
  dsimp only at hread
  cases hw : memory.readWord32 pos with
  | error e =>
      rw [hw] at hread
      cases hread
  | ok w' =>
      rw [hw] at hread
      simp only [Bind.bind, Except.bind] at hread
      cases hp : memory.readUInt32 (pos + 4) with
      | error e =>
          rw [hp] at hread
          cases hread
      | ok pad =>
          rw [hp] at hread
          cases hpad : (pad == 0) with
          | false =>
              simp only [hpad] at hread
              cases hread
          | true =>
              simp only [hpad, ↓reduceIte] at hread
              have hwEq : w' = word := LaneValue.word32.inj (Except.ok.inj hread)
              subst hwEq
              have hpadEq : pad = 0 := beq_iff_eq.mp hpad
              subst hpadEq
              exact ⟨rfl, scheduledStored_readWord32_to_readUInt32 hw, rfl⟩

private theorem scheduledStored_liftMemory_eq_ok
    {α : Type} {x : Except MemoryError α} {a : α}
    (h : liftMemory x = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok v => exact congrArg Except.ok (Except.ok.inj h)

private theorem scheduledStored_projectClosureCapture_tobject
    {heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {addr : Word32} {fn : Name} {arity fixed index : Nat}
    {k : AbiKind} {word : Word32}
    (hproj : projectClosureCapture heap dispatch descriptors addr fn arity fixed index k =
      .ok (.word32 word))
    (href : k.refines .tobject = true) :
    projectClosureCapture heap dispatch descriptors addr fn arity fixed index .tobject =
      .ok (.word32 word) ∧
    heap.memory.readWord32 (closureCaptureAddress addr.value index) = .ok word ∧
    heap.memory.readUInt32 (closureCaptureAddress addr.value index) =
      .ok (UInt32.ofNat word.value) ∧
    heap.memory.readUInt32 (closureCaptureAddress addr.value index + 4) = .ok 0 := by
  unfold projectClosureCapture at hproj ⊢
  cases hmeta : readClosureMetadata heap dispatch descriptors addr with
  | error e =>
      rw [hmeta] at hproj
      cases hproj
  | ok metadata =>
      rw [hmeta] at hproj
      simp only [Bind.bind, Except.bind] at hproj ⊢
      cases hmatch : (metadata.function == fn && metadata.arity == arity &&
          metadata.fixed == fixed) with
      | false =>
          simp only [hmatch] at hproj
          cases hproj
      | true =>
          simp only [hmatch, ↓reduceIte] at hproj ⊢
          by_cases hidx : index < fixed
          · simp only [hidx, ↓reduceIte] at hproj ⊢
            cases hkind : metadata.captureKinds[index]? with
            | none =>
                rw [hkind] at hproj
                cases hproj
            | some actualKind =>
                rw [hkind] at hproj
                dsimp only at hproj ⊢
                cases hact : actualKind.refines k with
                | false =>
                    simp only [hact] at hproj
                    cases hproj
                | true =>
                    simp only [hact, ↓reduceIte] at hproj
                    obtain ⟨hactRef, hactTy⟩ :=
                      scheduledStored_abiKind_refines_tobject hact href
                    simp only [hactRef, ↓reduceIte]
                    have hread :
                        heap.memory.readClosureCapture
                          (closureCaptureAddress addr.value index) actualKind =
                            .ok (.word32 word) :=
                      scheduledStored_liftMemory_eq_ok hproj
                    obtain ⟨hword, hu32, hpad⟩ :=
                      scheduledStored_readClosureCapture_i32_ok hactTy hread
                    exact ⟨hproj, hword, hu32, hpad⟩
          · simp only [hidx, ↓reduceIte] at hproj
            cases hproj

private theorem scheduledStored_valueRel_tagged
    {w : RefinementWitness} {k : AbiKind} {lane : LaneValue} {tag : UInt64}
    (hval : ValueRel w k lane (.object (.tagged tag))) :
    ∃ word : Word32,
      lane = .word32 word ∧ k.refines .tobject = true ∧ TaggedReferenceRel w word tag := by
  cases hval with
  | tagged taggedRel =>
      exact ⟨_, rfl, by decide, taggedRel⟩
  | tobject objRel =>
      cases objRel with
      | tagged taggedRel =>
          exact ⟨_, rfl, by decide, taggedRel⟩

private theorem scheduledStored_word_of_ui32_eq {w1 w2 : Word32}
    (h : UInt32.ofNat w1.value = UInt32.ofNat w2.value) : w1 = w2 := by
  have h' := congrArg Word32.ofUInt32 h
  simpa only [Word32.ofUInt32_ofNat_value] using h'

/-- Project the surviving closure field and read both halves of the stored
slot. The word in that slot represents the original captured tag. -/
theorem consumed_stored_capture
    (q : Invocation) (shared : 1 < q.owners)
    {heap : MemoryState} {w : RefinementWitness}
    (related : LiveHeapRel heap w q.consumed) :
    ∃ addr word,
      w.locations.lookup? 0 = some addr ∧
      heap.memory.readWord32 (closureCaptureAddress addr.value 0) = .ok word ∧
      heap.memory.readUInt32 (addr.value + headerBytes) = .ok (UInt32.ofNat word.value) ∧
      heap.memory.readUInt32 (addr.value + headerBytes + 4) = .ok 0 ∧
      projectClosureCapture heap w.closureDispatch w.closureDescriptors
        addr `project 2 1 0 .tobject = .ok (.word32 word) ∧
      TaggedReferenceRel w word q.a ∧
      (∀ flag : Bool,
        PhysicalValueRel w (ObjectBoundary.Shape.kind flag)
          (.i32 (UInt32.ofNat word.value)) q.left) ∧
      readTag heap word = .ok q.a := by
  obtain ⟨addr, locLookup, cases⟩ := q.consumed_header_cases related
  rcases cases with ⟨one, _⟩ | ⟨_, _, kinds, _, _, _, _, _, _, _, _, _, _, descLookup, kindsSize⟩
  · omega
  have h0lt : 0 < kinds.size := by omega
  let k : AbiKind := kinds[0]
  have kindAt : kinds[0]? = some k := Array.getElem?_eq_getElem h0lt
  obtain ⟨lane, hproj, hval⟩ :=
    related.projectClosureCapture_refines
      (location := 0)
      (cell := { semanticClosureCell `project 2 #[q.left] with
        rc := q.owners - 1, live := decide (1 < q.owners) })
      (function := `project) (arity := 2) (captures := #[q.left])
      (captureKinds := kinds) (index := 0) (kind := k) (value := q.left)
      locLookup (by simp [consumed, findCell?]) (decide_eq_true shared) rfl
      descLookup kindAt rfl
  obtain ⟨word, rfl, hkRef, taggedRel⟩ := scheduledStored_valueRel_tagged hval
  obtain ⟨hprojTobj, hword, hu32, hpad⟩ :=
    scheduledStored_projectClosureCapture_tobject hproj hkRef
  have hphys : ∀ flag : Bool,
      PhysicalValueRel w (ObjectBoundary.Shape.kind flag)
        (.i32 (UInt32.ofNat word.value)) q.left := by
    intro flag
    cases flag
    · exact .word32 (.tobject (.tagged taggedRel))
    · exact .word32 (.tagged taggedRel)
  obtain ⟨word', hwEq, hreadTag⟩ :=
    ObjectBoundary.Shape.physicalValueRel_tagged_readTag (flag := false) related (hphys false)
  have hwordEq : word = word' :=
    scheduledStored_word_of_ui32_eq (Wasm.Value.i32.inj hwEq)
  subst hwordEq
  refine ⟨addr, word, locLookup, hword, ?_, ?_, hprojTobj, taggedRel, hphys, hreadTag⟩
  · simpa [closureCaptureAddress] using hu32
  · simpa [closureCaptureAddress] using hpad

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

import FirBlueprint.Targets.NatAddInstance

/-! Feed mathematical naturals through the concrete allocator, run the
compiled export and read its actual returned word. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatAddRun

def read? (last : Wasm.Store Host) (values : List Wasm.Value) : Option Nat :=
  match values with
  | [.i32 bits] => (decodeNaturalOperand last.host.runtime.heap (Word32.ofUInt32 bits)).toOption
  | _ => none

def run? (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (gas a b : Nat) : Option Nat :=
  let start := initialStore sym target.wasmModule natAddProvider
  match allocateNatural start.host.runtime.heap a with
  | .error _ => none
  | .ok (middle, l) =>
    match allocateNatural middle b with
    | .error _ => none
    | .ok (heap, r) =>
      match target.wasmModule.findExport (``sourceNatAdd).toString with
      | none => none
      | some idx =>
        match Wasm.run gas target.wasmModule idx (replaceHeap start heap)
            [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] hosts.env with
        | .Success values last => read? last values
        | _ => none

def required (a b : Nat) :=
  heapBase + naturalAllocationBytes a + naturalAllocationBytes b + naturalAllocationBytes (a + b)

theorem read_eq {n st vals} (h : decoded n st vals) : read? st vals = some n := by
  obtain ⟨word, rfl, read⟩ := h
  simp [read?, physicalOfLane, Word32.ofUInt32_ofNat_value, read]
  rfl

variable {sym target hosts} {gas a b n : Nat}

theorem complete
    (lower : lowerSupported natAddProgram = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (fits : required a b ≤ wordModulus) :
    ∃ threshold, ∀ gas ≥ threshold, run? sym target hosts gas a b = some (a + b) := by
  unfold required at fits
  obtain ⟨middle, heap, l, r, w, first, second, eq, related, left, right, ua, vb⟩ :=
    prepare sym target.wasmModule a b (by omega)
  have pos : 0 < heapBase := by decide
  have budget : heap.AddressSpaceBudget (naturalAllocationBytes (a + b)) :=
    ⟨by omega, by rw [eq]; exact fits⟩
  obtain ⟨_, idx, found, threshold, successes⟩ :=
    add (st := replaceHeap (initialStore sym target.wasmModule natAddProvider) heap)
      lower adapt resolve related rfl left right ua vb budget
  rw [natAddCaptureSignatures.2.1] at found
  refine ⟨threshold, ?_⟩
  intro gas enough
  obtain ⟨values, last, ran, _, post⟩ := successes gas enough
  simp only [run?, first, second, found, ran]
  exact read_eq post

private theorem paid {heap result word n}
    (frontier : MemoryState.FrontierInvariant heap) (valid : heap.AddressSpaceBudget 0)
    (made : allocateNatural heap n = .ok (result, word)) :
    heap.AddressSpaceBudget (naturalAllocationBytes n) := by
  by_contra short
  rw [exhausted frontier valid short] at made
  contradiction

theorem sound
    (lower : lowerSupported natAddProgram = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (out : run? sym target hosts gas a b = some n) :
    required a b ≤ wordModulus ∧ n = a + b := by
  let start := initialStore sym target.wasmModule natAddProvider
  have empty : ConcreteRuntimeRel start.host.runtime
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) {} :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  unfold run? at out
  dsimp only at out
  split at out
  · contradiction
  next middle l first =>
    split at out
    · contradiction
    next heap r second =>
      split at out
      · contradiction
      next idx found =>
        split at out
        case _ values last ran =>
          have firstOK := paid empty.heap.frontier initialHeap_zeroBudget first
          have firstCursor : middle.heapCursor = heapBase + naturalAllocationBytes a :=
            cursor empty.heap.frontier first
          have pos : 0 < heapBase := by decide
          have firstFits : heapBase + naturalAllocationBytes a ≤ wordModulus := firstOK.2
          obtain ⟨_, _, _, rel, _⟩ := FirTalos.Concrete.ConcreteRuntimeRel.allocateNatural empty first
          have secondOK := paid rel.heap.frontier
            (show middle.AddressSpaceBudget 0 from ⟨by omega, by omega⟩) second
          have both : heapBase + naturalAllocationBytes a + naturalAllocationBytes b ≤ wordModulus := by
            rw [← firstCursor]
            exact secondOK.2
          obtain ⟨_, _, _, _, _, f, s, eq, related, left, right, ua, vb⟩ :=
            prepare sym target.wasmModule a b both
          cases Except.ok.inj (first.symm.trans f)
          cases Except.ok.inj (second.symm.trans s)
          have valid : heap.AddressSpaceBudget 0 := ⟨by omega, by omega⟩
          obtain ⟨steps, terminal, _⟩ := natAddCapturedExecution _ _ _ a b ua vb
          have source := (SourceFuel.result_iff (fuel := 6) steps terminal).mpr ⟨Nat.le_refl _, rfl⟩
          obtain ⟨_, _, _, ua', vb', _, iff, all⟩ :=
            raw (st := replaceHeap start heap) lower adapt resolve related rfl left right valid source rfl
          rw [← natAddCaptureSignatures.2.1] at found
          cases Except.ok.inj ((decodeNaturalLane_refines related.heap left ua).symm.trans
            (decodeNaturalLane_refines related.heap left ua'))
          cases Except.ok.inj ((decodeNaturalLane_refines related.heap right vb).symm.trans
            (decodeNaturalLane_refines related.heap right vb'))
          have payment := iff.mpr ⟨idx, gas, values, last, found, ran⟩
          have post := all idx gas values last found ran
          have answer := read_eq (readSum ua vb post)
          exact ⟨by unfold required; rw [← eq]; exact payment.2, Option.some.inj (out.symm.trans answer)⟩
        contradiction

end FirBlueprint.Targets.NatAddRun

import FirBlueprint.Targets.UnboxRoundTrip

/-! Local allocation bounds for straight-line boxing. The frame records
a bound per scalar operand, stable when a result shadows a variable. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace

open UnifiedFragment.UnboxFrame.Entry (boxed prepare bytes)
open ScalarFragment (scalarBoxAllocationBytes)
open private FirBlueprint.Targets.ScalarFragment.scalarBoxWithinBudget from FirBlueprint.Targets.ScalarFragmentUniversalPreservation

abbrev Bound := FVarId → Nat

def charge (bound : Bound) (decl : LCNF.LetDecl .impure) : Nat :=
  match decl.value with
  | .box _ id => bound id
  | _ => 0

def Covers (bound : Bound) (env : Env) : Prop :=
  ∀ {id} {x : BoxedScalar}, lookup env id = some x.semanticValue → bytes x ≤ bound id

theorem Covers.bindBox {bound locals} (ok : Covers bound locals)
    (id : FVarId) (rt : RuntimeState) (x : BoxedScalar) :
    Covers bound (bind locals id (boxed rt x).2) := by
  intro y scalar found
  simp only [Fir.LeanIR.Impure.bind, lookup] at found
  split at found
  · unfold boxed at found
    split at found <;> cases scalar <;> cases found
  · exact ok found

def BoxFrame (bound : Bound) (fn : Fir.Wasm.Function) (remaining : Nat)
    (rt : RuntimeState) (env : Env) (st : Wasm.Store Host) (ls : Wasm.Locals)
    (w : RefinementWitness) : Prop :=
  ConcreteBudgetedLocalFrame fn remaining rt env st ls w ∧ Covers bound env

theorem allocate {heap : MemoryState} {remaining cost : Nat} (rt : RuntimeState) (x : BoxedScalar)
    (frontier : heap.FrontierInvariant) (budget : heap.AddressSpaceBudget remaining)
    (bound : bytes x ≤ cost) (fits : cost ≤ remaining) :
    ∃ next word, boxScalar heap x = .ok (next, word) ∧ next.AddressSpaceBudget (remaining - cost) := by
  have eq : bytes x = scalarBoxAllocationBytes (boxed rt x).2 := by
    unfold bytes boxed
    split <;> rfl
  apply FirBlueprint.Targets.ScalarFragment.scalarBoxWithinBudget (scalar := x) frontier (prepare rt x).1
  exact budget.weaken (show scalarBoxAllocationBytes (boxed rt x).2 + (remaining - cost) ≤ remaining by
    rw [← eq]; omega)

theorem simulate {p ctx src sym fn target hosts name labels rt middle locals decl value raw code st ls dest remaining w}
    (spec : ConcreteSupportedExport p ctx src sym fn target hosts name)
    (bound : Bound) (supported : BoxSupported ctx decl) (fits : charge bound decl ≤ remaining)
    (inv : BoxFrame bound fn remaining rt locals st ls w)
    (step : SourceLetResult ctx rt locals decl middle value)
    (rel : StateRelated fn rt locals st ls w)
    (compiled : compileLetValue ctx decl = .ok raw)
    (adapted : FirTalos.instructions sym fn labels raw = .ok code)
    (written : FirTalos.findFVar? (functionBindings fn) decl.fvarId = some dest) :
    ∃ after updated next,
      LetStepSimulates ctx fn target.wasmModule hosts.env decl code rt middle locals value
        st after ls updated dest w next ∧
      after.host.externals = st.host.externals ∧
      after.host.closureDescriptors = st.host.closureDescriptors ∧
      next.closureDescriptors = w.closureDescriptors ∧
      BoxFrame bound fn (remaining - charge bound decl) middle (bind locals decl.fvarId value)
        after updated next ∧
      ∃ (x : BoxedScalar) (id : FVarId) (word : Word32), lookup locals id = some x.semanticValue ∧
        charge bound decl = bound id ∧
        boxScalar st.host.runtime.heap x = .ok (after.host.runtime.heap, word) := by
  obtain ⟨id, kind, resultKind, source, inferred, result, input, abi, output⟩ := supported
  obtain ⟨operand, found, _⟩ := sourceLetResult_box_eq source step
  obtain rfl := Except.ok.inj (compiled.symm.trans (compileLetValue_box source inferred input abi))
  obtain ⟨indices, idx, slots, call, rfl⟩ := instructions_localGets_call_eq
    (fvarIds := [id]) (operation := .box kind.abiKind resultKind) adapted
  cases slots with
  | cons indexed tail =>
    cases tail
    obtain ⟨index, slot, kindAt⟩ := spec.localsAligned input
    cases Option.some.inj (slot.symm.trans indexed)
    obtain ⟨_, slot', kindAt'⟩ := spec.localsAligned output
    cases Option.some.inj (slot'.symm.trans written)
    obtain ⟨_, loaded, repr⟩ := rel.resolve found indexed kindAt
    obtain ⟨scalar, sk, rfl, rfl⟩ := repr.boxedScalar_of_kind
    obtain ⟨heap, word, allocated, rest⟩ :=
      allocate rt scalar rel.1.heap.frontier inv.1.2 (inv.2 found)
        (by simpa [charge, source] using fits)
    obtain ⟨updated, stored⟩ := FirTalos.Correctness.locals_set?_exists
      (locals := ls) (inv.1.1.validIndex written)
    obtain ⟨_, imported, valid, contract, params, results⟩ := spec.boxCall call
    obtain ⟨_, _, next, extension, _, _, _, simulation⟩ :=
      letStepSimulates_box (context := ctx) sk result source found rel written kindAt'
        loaded allocated imported spec.hostsSatisfy valid contract params results stored
    obtain ⟨rfl, rfl⟩ := SourceLetResult.deterministic step simulation.1
    have semantics : SourceLetResult ctx rt locals decl (boxed rt scalar).1 (boxed rt scalar).2 := by
      simp [SourceLetResult, evalLetValue, source, lookupValue, found, ← sk, (prepare rt scalar).1,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    have eq := (SourceLetResult.deterministic step semantics).2
    have lengths := FirTalos.Correctness.locals_lengths_of_set? stored
    refine ⟨replaceHeap st heap, updated, next, simulation, by simp [replaceHeap, clearFailure],
      by simp [replaceHeap, clearFailure], extension.closureDescriptors,
      ⟨⟨⟨lengths.1.trans inv.1.1.1, lengths.2.trans inv.1.1.2⟩, ?_⟩, ?_⟩,
      scalar, id, word, found, by rw [charge, source], allocated⟩
    · simpa [charge, source, replaceHeap, clearFailure] using rest
    · rw [eq]
      exact Covers.bindBox inv.2 _ _ _

theorem runtimeLaw {p ctx src sym fn target hosts name labels}
    (spec : ConcreteSupportedExport p ctx src sym fn target hosts name)
    (bound : Bound) :
    DirectLetRuntimeRefinesWithCost ctx sym fn labels target.wasmModule hosts.env
      (BoxSupported ctx) (charge bound) (BoxFrame bound fn) := by
  intro rt middle locals decl value raw code st ls dest remaining w supported fits inv step rel
    compiled adapted written
  obtain ⟨after, updated, next, sim, ext, table, desc, keep, _⟩ :=
    simulate spec bound supported fits inv step rel compiled adapted written
  exact ⟨after, updated, next, sim, ext, table, desc, keep⟩

end FirBlueprint.Targets.AddressSpace

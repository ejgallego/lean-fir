import FirBlueprint.Targets.BoxSpace
import FirBlueprint.Targets.BoxSpine
import FirTalos.ConcreteObservationSensitivity

/-! The first unpaid allocation traps at the generated import. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace

open UnifiedFragment.UnboxFrame.Entry (bytes)

def Tight (bound : Bound) (locals : Env) : Prop :=
  ∀ {id} {x : BoxedScalar}, lookup locals id = some x.semanticValue → bound id = bytes x

theorem Tight.bindObject {bound locals value} (exactPrice : Tight bound locals)
    (id : FVarId) (obj : SemanticValueAtAbi .tobject value) :
    Tight bound (bind locals id value) := by
  intro y scalar found
  simp only [Fir.LeanIR.Impure.bind, lookup] at found
  split at found
  · cases obj
    cases scalar <;> cases found
  · exact exactPrice found

def outOfSpace (cursor : Nat) : HostFailure :=
  .runtime (ConcreteError.toTrap (.target (.addressSpaceExhausted (cursor + 40))))

/-- Largest reachable cursor after spending whole 40-byte blocks. -/
def limit (cursor : Nat) := cursor + (wordModulus - cursor) / 40 * 40

theorem limit_step {heap after : MemoryState} {x : BoxedScalar}
    (valid : after.AddressSpaceBudget 0)
    (advance : after.heapCursor = heap.heapCursor + bytes x) :
    limit heap.heapCursor = limit after.heapCursor := by
  have within := valid.2
  have cost : bytes x = 0 ∨ bytes x = 40 := by
    rw [UnifiedFragment.UnboxFrame.Entry.bytes_eq]
    split <;> simp
  unfold limit
  omega

/-- The fault keeps the heap at the first allocation that could not fit. -/
def exhaustedPost (endCursor : Nat) (st : Wasm.Store Host) (_msg : String) : Prop :=
  st.host.runtime.heap.heapCursor = endCursor ∧
  wordModulus < st.host.runtime.heap.heapCursor + 40 ∧
  st.host.failure? = some (outOfSpace st.host.runtime.heap.heapCursor)

variable {p ctx src sym fn target hosts name labels rt middle locals decl value raw code ls w bound}
  {st : Wasm.Store Host}

theorem firstTrap
    (spec : ConcreteSupportedExport p ctx src sym fn target hosts name)
    (supported : BoxSupported ctx decl)
    (exactPrice : Tight bound locals)
    (budget : st.host.runtime.heap.AddressSpaceBudget 0)
    (short : ¬st.host.runtime.heap.AddressSpaceBudget (charge bound decl))
    (step : SourceLetResult ctx rt locals decl middle value)
    (rel : StateRelated fn rt locals st ls w)
    (compiled : compileLetValue ctx decl = .ok raw)
    (adapted : FirTalos.instructions sym fn labels raw = .ok code)
    (rest : Wasm.Program) :
    Wasm.wp target.wasmModule (code ++ rest)
      (ConcreteFunctionFaultPost (exhaustedPost (limit st.host.runtime.heap.heapCursor))) st {ls with values := []} hosts.env := by
  obtain ⟨id, kind, resultKind, source, inferred, _, input, abi, _⟩ := supported
  obtain ⟨operand, found, _⟩ := sourceLetResult_box_eq source step
  obtain rfl := Except.ok.inj (compiled.symm.trans (compileLetValue_box source inferred input abi))
  obtain ⟨indices, idx, slots, call, rfl⟩ := instructions_localGets_call_eq
    (fvarIds := [id]) (operation := .box kind.abiKind resultKind) adapted
  cases slots with
  | cons indexed tail =>
    cases tail
    obtain ⟨index, slot, kindAt⟩ := spec.localsAligned input
    cases Option.some.inj (slot.symm.trans indexed)
    obtain ⟨_, loaded, repr⟩ := rel.resolve found indexed kindAt
    obtain ⟨x, sk, rfl, rfl⟩ := repr.boxedScalar_of_kind
    subst kind
    rw [charge, source] at short
    change ¬st.host.runtime.heap.AddressSpaceBudget (bound id) at short
    rw [exactPrice found] at short
    have failed := Writer.exhausted rel.1.heap.frontier budget short
    have overflow : wordModulus < st.host.runtime.heap.heapCursor + 40 := by
      have max : bytes x ≤ 40 := by
        rw [UnifiedFragment.UnboxFrame.Entry.bytes_eq]
        split <;> decide
      exact Nat.lt_of_not_ge (fun h => short ((show st.host.runtime.heap.AddressSpaceBudget 40
        from ⟨budget.1, h⟩).weaken max))
    obtain ⟨imp, imported, valid, contract, params, _⟩ := spec.boxCall call
    have operation : boxStep x.kind resultKind st [physicalOfLane x.lane] =
        trap (clearFailure st) (outOfSpace st.host.runtime.heap.heapCursor) := by
      simp [boxStep, show (clearFailure st).host.runtime.heap = st.host.runtime.heap by rfl, failed]
      rfl
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [Wasm.wp_localGet_cons]
    simp only [Wasm.Locals.get] at loaded ⊢
    rw [loaded]
    apply wp_exact_host_call_of_trap (step := boxStep x.kind resultKind)
      (physicalArgs := [physicalOfLane x.lane]) imported spec.hostsSatisfy valid contract
    · simp [params]
    · exact operation
    · exact ⟨show st.host.runtime.heap.heapCursor = limit st.host.runtime.heap.heapCursor by
        unfold limit; omega, overflow, rfl⟩


theorem trapWP {impl body final v cost tape}
    (spec : ConcreteSupportedExport p ctx src sym fn target hosts name)
    (derived : Spine ctx impl bound rt locals body final v cost)
    (ad : CodeAdaptedWithSuffix ctx sym fn labels body tape)
    (prices : Tight bound locals)
    (related : StateRelated fn rt locals st ls w)
    (aligned : ConcreteLocalFrameAligned fn rt locals st ls w)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (short : ¬st.host.runtime.heap.AddressSpaceBudget cost) :
    Wasm.wp target.wasmModule tape (ConcreteFunctionFaultPost (exhaustedPost (limit st.host.runtime.heap.heapCursor)))
      st {ls with values := []} hosts.env := by
  induction derived generalizing tape st ls w with
  | ret => contradiction
  | externalLet impossible => contradiction
  | @letValue decl start env middle value tail final result cost support step rest ih =>
    obtain ⟨raw, head, suffix, dest, compiled, adapted, written, next, rfl⟩ := ad.let_eq
    by_cases fits : st.host.runtime.heap.AddressSpaceBudget (charge bound decl)
    · have covered : Covers bound env := fun found => Nat.le_of_eq (prices found).symm
      obtain ⟨after, updated, witness, simulation, _, _, _, frame, x, id, word,
          found, price, allocated⟩ :=
        simulate spec bound support (Nat.le_refl _) ⟨⟨aligned, fits⟩, covered⟩ step related
          compiled adapted written
      have cursor := Writer.cursor related.1.heap.frontier allocated
      have zero := frame.1.2.weaken (Nat.zero_le _)
      have unpaid : ¬after.host.runtime.heap.AddressSpaceBudget cost := by
        intro enough
        apply short
        refine ⟨valid.1, ?_⟩
        rw [price, prices found, ← Nat.add_assoc, ← cursor]
        exact enough.2
      have obj : SemanticValueAtAbi .tobject value := by
        obtain ⟨_, _, _, eq, _⟩ := support
        obtain ⟨_, _, made⟩ := sourceLetResult_box_eq eq step
        exact objectOfBox made
      rw [limit_step (heap := st.host.runtime.heap) (x := x) zero cursor]
      exact simulation.2.2.2 suffix _ []
        (ih next (Tight.bindObject prices _ obj) simulation.2.2.1 frame.1.1 zero unpaid)
    · exact firstTrap spec support prices valid fits step related compiled adapted _

end FirBlueprint.Targets.AddressSpace

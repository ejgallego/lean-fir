import FirBlueprint.Targets.UnpaidExample

/-! The weakest space condition that excludes incorrect successful numeric returns from every table satisfying the result laws. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.Unpaid

variable {test : Test} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {fn : Fir.Wasm.Function}
  {rt : RuntimeState} {env : Env} {impl : ExternalImpl} {a b : Nat}
  {w : RefinementWitness} {st : Wasm.Store Host} {l r : Word32}

def install (st : Wasm.Store Host) (table : ConcreteExternalImpl) : Wasm.Store Host :=
  { st with host := {st.host with externals := table} }

/-- A partial correctness statement. A table which traps is allowed. -/
def Safe (test : Test) (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (a b : Nat) (rt : RuntimeState) (st : Wasm.Store Host) (l r : Word32) : Prop :=
  ∀ table, Laws table NumericBody.source → ∀ gas vs last,
    Wasm.run (gas+1) target.wasmModule 1 (install st table) (params l r) hosts.env =
      .Success vs last →
    RefinedReturnPost (final test a b rt) (output test a b rt) .tobject [] last vs

def Total (test : Test) (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (a b : Nat) (rt : RuntimeState) (st : Wasm.Store Host) (l r : Word32) : Prop :=
  ∀ table, Laws table NumericBody.source → ∀ gas tail, ∃ vs last,
    Wasm.run (gas+1) target.wasmModule 1 (install st table) (params l r ++ tail) hosts.env =
      .Success vs last ∧
    Success test a b rt (install st table) l r tail last vs

theorem total_safe (total : Total test target hosts a b rt st l r) :
    Safe test target hosts a b rt st l r := by
  intro table laws k vs last h
  obtain ⟨_,_,ran,refines,_⟩ := total table laws k []
  rw [List.append_nil,h] at ran
  cases ran
  exact refines

theorem robust (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0) :
    let fits := st.host.runtime.heap.heapCursor + price (answer test a b) ≤ wordModulus
    (Safe test target hosts a b rt st l r ↔ fits) ∧
    (Total test target hosts a b rt st l r ↔ fits) := by
  dsimp only
  have enough (h : st.host.runtime.heap.heapCursor + price (answer test a b) ≤ wordModulus) :
      Total test target hosts a b rt st l r := by
    intro table laws k tail
    have exactRun := (exact_iff (st := install st table) (w := w) (rt := rt)
      low ad res rel laws left right ha hb valid).mpr (fun short => (Nat.not_lt_of_ge h short).elim)
    have ran := exactRun k tail
    rw [ite_eq_left (show (install st table).host.runtime.heap.heapCursor +
      price (answer test a b) ≤ wordModulus from h)] at ran
    exact ran
  have necessary (safe : Safe test target hosts a b rt st l r) :
      st.host.runtime.heap.heapCursor + price (answer test a b) ≤ wordModulus := by
    by_contra insufficient
    have short := Nat.lt_of_not_ge insufficient
    let word := Word32.encodeImmediate 0 (by decide)
    let table := replaceError NumericBody.provider word
    have laws : Laws NumericBody.provider NumericBody.source :=
      ⟨NumericBody.integer,NumericBody.natural,NumericBody.scalar⟩
    have ran := arbitrary (st := install st table) (rt := rt) (w := w) word low ad res rel
      rfl left right ha hb valid short 0 []
    have bad := wrong (st := install st table) (rt := rt) (w := w) test (n := 0)
      (by decide) rel l r valid short
    exact bad.2.2.2 (safe table (unchanged word laws) 0 _ _ ran)
  exact ⟨⟨necessary,fun h => total_safe (enough h)⟩,
    ⟨fun total => necessary (total_safe total),enough⟩⟩


theorem entry_iff {p : Fir.LeanIR.ImpureProgram} {code : LCNF.Code .impure}
    {label : String} {facts : ReuseCapacityFacts} {reserve : Nat} {params : List Wasm.Value}
    (spec : ConcreteSupportedExport p ctx code sym fn target hosts label)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (table : ConcreteExternalImpl) :
    LCNFEntryCondition spec impl facts reserve rt env (install st table) w params ↔
      Laws table impl := by
  obtain ⟨len,⟨⟨⟨base,_⟩,desc⟩,cache,tables⟩,aligned⟩ := entry
  refine ⟨fun e => e.2.1.1.1.2,?_⟩
  intro laws
  refine ⟨len,⟨⟨⟨base,laws⟩,desc⟩,
    ⟨cache.checked,cache.hostLayout,cache.semanticCovered,?_⟩,
    ⟨tables.dispatch,tables.descriptors⟩⟩,aligned⟩
  intro i decl found
  obtain ⟨kind,h,slot⟩ := cache.slots found
  refine ⟨_,h,?_⟩
  cases slot with
  | empty sem flag value => exact .empty sem flag value
  | populated rel => exact .populated ⟨rel.semanticFound,rel.flagPublished,
      rel.valuePublished,rel.valueRelated⟩

end FirBlueprint.Targets.Unpaid

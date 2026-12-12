import FirBlueprint.Targets.NatFragmentFuel

/-! The runner retains the actual Wasm result and store, including the
post-prefix store at a trap. The decoded projection returns only numbers. -/

open private paid from FirBlueprint.Targets.NatAddExecutable

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}

def inputEnd (a b : Nat) := heapBase + naturalAllocationBytes a + naturalAllocationBytes b

def prepare? (sym : Fir.Wasm.Module) (target : Wasm.Module)
    (a b : Nat) : Option (Wasm.Store Host × Word32 × Word32) := do
  let st := initialStore sym target natAddProvider
  let (middle, l) ← (allocateNatural st.host.runtime.heap a).toOption
  let (heap, r) ← (allocateNatural middle b).toOption
  return (replaceHeap st heap, l, r)

def execute? (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (entry : Name) (gas a b : Nat) : Option (Wasm.Result Host) := do
  let (st, l, r) ← prepare? sym target.wasmModule a b
  let idx ← target.wasmModule.findExport entry.toString
  return Wasm.run gas target.wasmModule idx st
    [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] hosts.env

def answer? (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (entry : Name) (gas a b : Nat) : Option Nat := do
  let .Success values last ← execute? sym target hosts entry gas a b | none
  NatAddRun.read? last values

def Formula.required (f : Formula) (a b : Nat) := inputEnd a b + f.bytes a b

variable {a b : Nat}

theorem prepare_fits {m : Wasm.Module} {st l r}
    (prepared : prepare? sym m a b = some (st, l, r)) : inputEnd a b ≤ wordModulus := by
  let start := initialStore sym m natAddProvider
  have empty : ConcreteRuntimeRel start.host.runtime
      (initialWitness (closureDispatch sym) (closureDescriptors sym)) {} :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  cases first : allocateNatural start.host.runtime.heap a with
  | error err => simp [prepare?, Except.toOption, ← show start = initialStore sym m natAddProvider by rfl, first] at prepared
  | ok pair =>
    obtain ⟨middle, x⟩ := pair
    have firstOK := paid empty.heap.frontier initialHeap_zeroBudget first
    have firstCursor : middle.heapCursor = heapBase + naturalAllocationBytes a :=
      NatAddRun.cursor empty.heap.frontier first
    have pos : 0 < heapBase := by decide
    have fits : heapBase + naturalAllocationBytes a ≤ wordModulus := firstOK.2
    obtain ⟨_, _, _, rel, _⟩ := FirTalos.Concrete.ConcreteRuntimeRel.allocateNatural empty first
    cases second : allocateNatural middle b with
    | error err =>
      simp [prepare?, Except.toOption, ← show start = initialStore sym m natAddProvider by rfl, first, second] at prepared
    | ok pair =>
      obtain ⟨heap, y⟩ := pair
      have valid : middle.AddressSpaceBudget 0 := ⟨by omega, by omega⟩
      have secondOK := paid rel.heap.frontier valid second
      rw [inputEnd, ← firstCursor]
      exact secondOK.2

theorem preparedPair (sym : Fir.Wasm.Module) (m : Wasm.Module)
    (fits : inputEnd a b ≤ wordModulus) :
    ∃ st l r w rt u v,
      prepare? sym m a b = some (st, l, r) ∧
      st.host.runtime.heap.heapCursor = inputEnd a b ∧
      st.host.runtime.heap.AddressSpaceBudget 0 ∧
      ConcreteRuntimeRel st.host.runtime w rt ∧ st.host.externals = natAddProvider ∧
      ValueRel w .tobject (.word32 l) u ∧ ValueRel w .tobject (.word32 r) v ∧
      NatArgument rt u a ∧ NatArgument rt v b := by
  obtain ⟨middle, heap, l, r, w, first, second, cursor, related, left, right, ua, vb⟩ :=
    NatAddRun.prepare sym m a b fits
  have pos : 0 < heapBase := by decide
  unfold inputEnd at fits
  have valid : heap.AddressSpaceBudget 0 := ⟨by omega, by omega⟩
  exact ⟨_, _, _, _, _, _, _, by simp [prepare?, Except.toOption, first, second], cursor,
    valid, related, rfl, left, right, ua, vb⟩

end FirBlueprint.Targets.NatFragment

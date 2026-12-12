import FirBlueprint.Targets.NatFragmentTableBody

/-! Compare the source meter against *actual* free space even if
the caller promised fewer bytes. Preserve the first failed request. -/

open FirBlueprint.Contracts FirBlueprint.Targets.SourceSafety
open FirBlueprint.Targets.UnifiedFragment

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


namespace Body

variable {p : EntryProfile program entryName} {id : FVarId} {u v : Value} {a b fuel : Nat}
  {hosts : ResolvedHosts} {st : Wasm.Store Host} {w : RefinementWitness} {name : String}
  {x y : Wasm.Value} {parameters : List Wasm.Value} {impl : ExternalImpl}
  {facts : ReuseCapacityFacts} {reserve : Nat}

def scan? (program : Fir.LeanIR.ImpureProgram) (entry : Name) (rt : RuntimeState) (env : Env)
    (cursor : Nat) : Option (Option (Nat × Nat)) := do
  let some decl := program.findDecl? entry | none
  let [x,y] := decl.params.toList | none
  let (a,b) ← decode? program entry rt (argument env x.fvarId) (argument env y.fvarId)
  return firstUnpaid cursor ((formula program entry).demands a b)

theorem scan_eq (p : EntryProfile program entryName) (cursor : Nat)
    (got : decode? program entryName rt (left p env) (right p env) = some (a,b)) :
    scan? program entryName rt env cursor =
      some (firstUnpaid cursor ((formula program entryName).demands a b)) := by
  unfold left right at got
  simp [scan?, p.findEntry, p.entryParams, got]

def Classified (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (entry : Name) (rt : RuntimeState) (env : Env) (st : Wasm.Store Host)
    (params : List Wasm.Value) (final : RuntimeState) (value : Value) (result : Nat)
    (safe : Prop) : Prop :=
  (safe ↔ ConcreteExportTerminatesWith hosts.env target.wasmModule name st params
    (fun last results => RefinedReturnPost final value spec.sourceResultKind [] last results ∧
      NatAddRun.read? last results = some result)) ∧
  (safe ↔ scan? program entry rt env st.host.runtime.heap.heapCursor = some none) ∧
  (¬safe ↔ ∃ stop n, scan? program entry rt env st.host.runtime.heap.heapCursor = some (some (stop,n)) ∧
    ConcreteExportTrapsWith hosts.env target.wasmModule name st params (unpaidPost stop n))

theorem classify (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (space : st.host.runtime.heap.AddressSpaceBudget 0)
    (got : decode? program entryName rt (left p env) (right p env) = some (a,b))
    {final : RuntimeState} {safe : Prop}
    (iffFits : safe ↔ (formula program entryName).bytes a b ≤
      wordModulus - st.host.runtime.heap.heapCursor)
    (runs : ∀ gas, RawOutcome (formula program entryName) a b st.host.runtime.heap.heapCursor final answer
        (Wasm.run (gas + 1) target.wasmModule spec.targetFunctionIndex st parameters hosts.env)) :
    Classified spec entryName rt env st parameters final answer
      ((formula program entryName).answer.atPair a b) safe := by
  have valid : st.host.runtime.heap.heapCursor ≤ wordModulus := space.2
  have ok : safe ↔ firstUnpaid st.host.runtime.heap.heapCursor
      ((formula program entryName).demands a b) = none := by
    rw [Formula.fits _ _ _ _ valid, iffFits]
    omega
  unfold Classified
  rw [scan_eq p _ got]
  have yes : safe → ConcreteExportTerminatesWith hosts.env target.wasmModule name st parameters
      (fun last results => RefinedReturnPost final answer spec.sourceResultKind [] last results ∧
        NatAddRun.read? last results = some ((formula program entryName).answer.atPair a b)) := by
    intro paid
    refine ⟨_, spec.exported, 1, fun gas positive => ?_⟩
    cases gas with
    | zero => omega
    | succ k =>
      have actual := runs k
      rw [RawOutcome, ok.mp paid] at actual
      rw [(Source.uniqueRow p spec.toConcreteSupportedFunction).1]
      exact actual
  have no : ¬safe → ∃ stop n, some (firstUnpaid st.host.runtime.heap.heapCursor
      ((formula program entryName).demands a b)) = some (some (stop,n)) ∧
      ConcreteExportTrapsWith hosts.env target.wasmModule name st parameters (unpaidPost stop n) := by
    intro short
    cases scan : firstUnpaid st.host.runtime.heap.heapCursor
        ((formula program entryName).demands a b) with
    | none => exact (short (ok.mpr scan)).elim
    | some row =>
      obtain ⟨stop,n⟩ := row
      refine ⟨_, _, rfl, _, spec.exported, 1, fun gas positive => ?_⟩
      cases gas with
      | zero => omega
      | succ k =>
        have actual := runs k
        rw [RawOutcome, scan] at actual
        exact actual
  refine ⟨⟨yes, fun success => Classical.byContradiction fun short => ?_⟩, by simpa using ok,
    ⟨no, ?_⟩⟩
  · obtain ⟨_, _, _, trapped⟩ := no short
    exact success.not_trapsWith trapped
  · rintro ⟨_, _, _, trapped⟩ paid
    exact (yes paid).not_trapsWith trapped

end Body

end FirBlueprint.Targets.NatFragment

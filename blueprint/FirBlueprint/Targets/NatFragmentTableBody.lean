import FirBlueprint.Targets.NatFragmentTableResult
import FirBlueprint.Targets.NatFragmentPredictionPaid

/-! The address-space decision for an actual body entry depends
on the heap cursor and the measured charge. The machine can still succeed
when the declared reserve falls short of that charge. -/

open FirBlueprint.Contracts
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

theorem runAt (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (arity : parameters.length = spec.targetFunction.numParams)
    (rel : StateRelated fn rt env st (spec.targetFunction.toLocals parameters.reverse) w)
    (table : Table.Compatible st.host.externals)
    (space : st.host.runtime.heap.AddressSpaceBudget 0)
    (got : decode? program entryName rt (left p env) (right p env) = some (a,b)) :
    ∃ final value, Evaluates p rt env a b final value ∧
      ∀ gas, RawOutcome (formula program entryName) a b st.host.runtime.heap.heapCursor final value
        (Wasm.run (gas + 1) target.wasmModule spec.targetFunctionIndex st parameters hosts.env) := by
  obtain ⟨_, _, _, low, _, ad, res, preservation⟩ :=
    natFragmentCompilerPreservation source canonical
  cases Except.ok.inj (spec.lowered.symm.trans low)
  cases Except.ok.inj (spec.adapted.symm.trans ad)
  cases Except.ok.inj (spec.hostsResolved.symm.trans res)
  obtain ⟨x, y, rfl, aligned⟩ := slots p spec arity rel
  have bound := boundOfDecode got
  obtain ⟨final, value, idx, named, found, runs⟩ :=
    p.rawExport (st := Table.put st natAddProvider) spec.lowered spec.adapted spec.hostsResolved
      preservation rel.1 rfl (fun h => aligned.first _ (bound _ (by simp) h))
      (fun h => aligned.second _ (bound _ (by simp) h)) space got
  have exported := spec.exported
  conv_lhs at exported => rw [(shape p spec).2]
  cases Option.some.inj (exported.symm.trans found)
  obtain ⟨other, val, eval⟩ := evaluate rel.1.heap.locationsBeforeNext got
  have eq := RunResult.done.inj (((named.2 _).1.mpr (Nat.le_refl _)).symm.trans
    ((eval.1.2 _).1.mpr (Nat.le_refl _)))
  refine ⟨final, value, ⟨named, fun k => ?_⟩, fun gas => ?_⟩
  · rw [eq]
    exact eval.2 k
  · rw [Table.sameExport p spec.lowered spec.adapted spec.hostsResolved exported table]
    exact Table.outcome _ (runs gas)

theorem physical (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    (arity : parameters.length = spec.targetFunction.numParams)
    (rel : StateRelated fn rt env st (spec.targetFunction.toLocals parameters.reverse) w)
    (table : Table.Compatible st.host.externals)
    (space : st.host.runtime.heap.AddressSpaceBudget 0)
    {q : Prediction} (read : predict? program entryName rt env = some q) :
    ∃ final value, Exact impl (sourceCodeState ctx rt env code) q final value ∧
      ∀ gas, (∃ values last, Wasm.run gas target.wasmModule spec.targetFunctionIndex st parameters
        hosts.env = .Success values last) ↔
        0 < gas ∧ st.host.runtime.heap.heapCursor + q.bytes ≤ wordModulus := by
  obtain ⟨p⟩ := entryProfile source canonical
  rw [predict_eq p, Option.map_eq_some_iff] at read
  obtain ⟨⟨a,b⟩, got, rfl⟩ := read
  obtain ⟨final, value, eval, outcomes⟩ :=
    runAt source canonical p spec arity rel table space got
  refine ⟨_, _, exactBody p spec.toConcreteSupportedFunction provider incl eval, ?_⟩
  rintro (_ | gas)
  · have exported := spec.exported
    conv_lhs at exported => rw [(shape p spec).2]
    have zero := (p.oneFuel spec.lowered spec.adapted exported st parameters hosts.env 0).2
    exact iff_of_false (by rintro ⟨_, _, ran⟩; exact zero _ _ ran) (by simp)
  · simpa using (outcomes gas).success space.2

end Body

end FirBlueprint.Targets.NatFragment

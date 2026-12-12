import FirBlueprint.Targets.NatFragmentBodyReplay

/-! Inspect a body environment directly from the program, without
a proof object, a source run or physical input decoding. -/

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

structure Prediction where
  fuel : Nat
  bytes : Nat
  result : Nat
  deriving Repr, DecidableEq

def predict? (program : Fir.LeanIR.ImpureProgram) (entry : Name) (rt : RuntimeState) (env : Env) :
    Option Prediction := do
  let some decl := program.findDecl? entry | none
  let [x,y] := decl.params.toList | none
  let (a,b) ← decode? program entry rt (argument env x.fvarId) (argument env y.fvarId)
  let f := formula program entry
  return ⟨neededFuel program entry - 1, f.bytes a b, f.answer.atPair a b⟩

theorem predict_eq (p : EntryProfile program entryName) :
    predict? program entryName rt env =
      (decode? program entryName rt (left p env) (right p env)).map fun (a,b) =>
        ⟨advances p.code + 1, (formula program entryName).bytes a b,
          (formula program entryName).answer.atPair a b⟩ := by
  have count : neededFuel program entryName = advances p.code + 2 := (Source.ofProfile p).fuel
  simp [predict?, p.findEntry, p.entryParams, count, left, right]
  cases decode? program entryName rt (argument env p.left.fvarId) (argument env p.right.fvarId) <;> rfl

theorem predict_iff (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters) :
    (∃ obs value, run fuel impl (sourceCodeState ctx rt env code) = .done obs ∧
      obs.outcome = .returned value) ↔
      ∃ q, predict? program entryName rt env = some q ∧ q.fuel ≤ fuel := by
  obtain ⟨p⟩ := entryProfile source canonical
  rw [success_iff p spec provider incl entry, predict_eq p,
    Source.selectedBody p spec.toConcreteSupportedFunction]
  cases decode? program entryName rt (left p env) (right p env) <;> simp

def Exact (impl : ExternalImpl) (s : MachineState) (q : Prediction)
    (final : RuntimeState) (value : Value) : Prop :=
  NatArgument final value q.result ∧
  ∀ k, (run k impl s = .done (ReturnedObservation final value) ↔ q.fuel ≤ k) ∧
    (SourceMeter.measure impl localCharge? k s =
      some (.done (ReturnedObservation final value), q.bytes) ↔ q.fuel ≤ k)

theorem exactBody (p : EntryProfile program entryName)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    {final : RuntimeState} (computed : Evaluates p rt env a b final answer) :
    Exact impl (sourceCodeState ctx rt env code)
      ⟨advances p.code + 1, (formula program entryName).bytes a b,
       (formula program entryName).answer.atPair a b⟩ final answer := by
  have eq : sourceCodeState ctx rt env code = bodyState program rt env p.code := by
    simp [sourceCodeState, bodyState, spec.contextProgram, Source.selectedBody p spec]
  have ok := run_done_sound _ _ _ _ ((computed.2 _).1.mpr (Nat.le_refl _))
  rw [← eq] at ok
  have actual := realizes p spec provider ⟨ok, _, rfl⟩
  refine ⟨computed.1.1, fun k => ?_⟩
  obtain ⟨raw, measured⟩ := incl.replay actual rfl localCharge? k
  rw [raw, measured, eq]
  exact computed.2 k

end Body

end FirBlueprint.Targets.NatFragment

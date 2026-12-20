import FirBlueprint.Targets.NatFragmentReady

/-! Discharge the production source invariant laws at every compatible
validated compiler focus. The module has exactly one defined function. -/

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


namespace Source

variable {base : RuntimeState} {a b : Nat} {p : EntryProfile program entryName}
  {steps cost : Nat} {s : MachineState} {hosts : ResolvedHosts}

private theorem selectedRow (p : EntryProfile program entryName)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts) :
    spec.sourceDeclaration = p.entry ∧ ctx.localKinds = p.bindings := by
  obtain ⟨k, _, lowered⟩ := p.lowered
  have eq := Except.ok.inj (spec.lowered.symm.trans lowered)
  have mem := Array.mem_of_getElem? spec.sourceFunctionFound
  rw [eq] at mem
  change fn ∈ #[p.symbolicFunction k] at mem
  simp at mem
  have name : spec.sourceDeclaration.name = entryName :=
    spec.sourceFunctionName.symm.trans (congrArg Fir.Wasm.Function.name mem)
  have found := spec.sourceDeclarationFound
  rw [name] at found
  have decl := Option.some.inj (found.symm.trans p.findEntry)
  refine ⟨decl, ?_⟩
  rw [spec.localKindsExact, mem]
  simp [functionBindings, EntryProfile.symbolicFunction, objectRows]

theorem uniqueRow (p : EntryProfile program entryName)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts) :
    spec.sourceResultKind = .tobject ∧ ctx.localKinds = p.bindings := by
  obtain ⟨decl, locals⟩ := selectedRow p spec
  have selected := spec.sourceResultSelected
  rw [decl] at selected
  exact ⟨Option.some.inj (selected.symm.trans p.resultKind), locals⟩

theorem selectedBody (p : EntryProfile program entryName)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts) : code = p.code := by
  have body := spec.sourceDeclarationBody
  rw [(selectedRow p spec).1] at body
  exact LCNF.DeclValue.code.inj (body.symm.trans p.entryCode)

theorem Invariant.admission (h : Invariant (ofProfile p) base a b steps cost s)
    (thisProgram : ctx.program = program) (locals : ctx.localKinds = p.bindings)
    (current : s.control = .code code) (facts : ReuseCapacityFacts) :
    ConcreteStructuredSourceAdmissionSafeAt ctx sym validationExternals .tobject facts
      s.runtime s.env s code := by
  cases h with
  | body pos bindings _ =>
    cases current
    exact (readyBody pos bindings thisProgram locals).2 facts
  | _ => cases current

theorem Invariant.readyAt (h : Invariant (ofProfile p) base a b steps cost s) :
    ConcreteStructuredSourceReadyAt program sym target hosts validationExternals s := by
  constructor
  intro context fnCode function spec labels entryRuntime sourceRuntime entryStore targetStore
    entryWitness witness functionResult expected facts remaining sourceEnv sourceCode targetLocals
    targetCode after physical active related step
  obtain ⟨resultKind, locals⟩ := uniqueRow p spec
  have focus := related.core.core.focus
  rw [← active, resultKind, ← focus.sourceRuntimeEq, ← focus.sourceEnvEq]
  exact h.admission spec.contextProgram locals focus.sourceControlEq facts

def Holds (q : Shape program entryName) (s : MachineState) : Prop :=
  ∃ base a b steps cost, Invariant q base a b steps cost s

theorem laws (p : EntryProfile program entryName) :
    ConcreteStructuredSourceInvariantLaws program sym target hosts validationExternals
      (Holds (ofProfile p)) := by
  constructor
  · rintro s ⟨_, _, _, _, _, h⟩
    exact h.readyAt
  · rintro s t ⟨_, _, _, _, _, h⟩ step
    obtain ⟨_, _, _, _, _, _, after⟩ := h.preserve provides step
    exact ⟨_, _, _, _, _, after⟩

end Source

end FirBlueprint.Targets.NatFragment

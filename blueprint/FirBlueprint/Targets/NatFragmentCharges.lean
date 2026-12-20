import FirBlueprint.Targets.NatFragmentReplay
import FirBlueprint.Targets.UnifiedMeter

/-! Charges read by the source meter at each code location are precisely
usable in the production admission rules, including the call stage. -/

open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.SourceMeter
open private literalKind from FirBlueprint.Targets.NatFragmentLowering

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

/-- The unified meter must be defined. Each code control has a production
admission at its measured charge, independently of outstanding reuse facts. -/
def SiteOK (ctx : Fir.Wasm.Context) (sym : Fir.Wasm.Module) (s : MachineState) : Prop :=
  ∃ price, localCharge? s = some price ∧
    ∀ code, s.control = .code code → ∀ facts,
      ConcreteStructuredCodeStepAdmission ctx sym validationExternals .tobject facts
        s.runtime s.env price code

/-- Count transitions between the entry body and its final yielded result. -/
def advances : LCNF.Code .impure → Nat
  | .let decl tail =>
    match decl.value with
    | .fap .. => advances tail + 3
    | _ => advances tail + 1
  | _ => 1

structure Admitted (ctx : Fir.Wasm.Context) (sym : Fir.Wasm.Module)
    (start : MachineState) (obs : Observation) (count : Nat) : Prop where
  sites : ∀ {i current}, ExecSteps validationExternals i start current → SiteOK ctx sym current
  terminal : ∃ last, ExecSteps validationExternals count start last ∧
    executeStep validationExternals last = .done obs
  cost : ∃ bytes, ∀ fuel > count, measure validationExternals localCharge? fuel start =
    some (.done obs, bytes)

variable {s t : MachineState} {count : Nat}

theorem Admitted.prepend (step : executeStep validationExternals s = .next t)
    (here : SiteOK ctx sym s) (rest : Admitted ctx sym t obs count) :
    Admitted ctx sym s obs (count + 1) := by
  obtain ⟨there, ⟨last, steps, done⟩, bytes, measured⟩ := rest
  refine ⟨?_, ⟨last, .step step steps, done⟩, ?_⟩
  · intro i current reached
    cases reached with
    | refl => exact here
    | step first tail =>
      cases ExecResult.next.inj (first.symm.trans step)
      exact there tail
  · obtain ⟨price, charge, _⟩ := here
    refine ⟨price + bytes, ?_⟩
    rintro (_ | fuel) enough
    · omega
    · simp [SourceMeter.measure, step, charge, measured fuel (by omega)]

theorem SiteOK.literal {decl : LCNF.LetDecl .impure} {n : Nat}
    (value : decl.value = .lit (.nat n)) (ty : decl.type = LCNF.ImpureType.tobject)
    (dst : findLocalKind? ctx.localKinds decl.fvarId = some .tobject) :
    SiteOK ctx sym (bodyState program rt env (.let decl code)) := by
  refine ⟨directLetAllocationCost decl, ?_, ?_⟩
  · simp [localCharge?, bodyState, letCharge?, directCharge?, value]
  · intro body control facts
    cases control
    exact .directLet (.inr (.inl (.intro n value (literalKind value ty) (by rw [getLocal, dst]))))

theorem EntryProfile.addSite (p : EntryProfile program entryName)
    {decl : LCNF.LetDecl .impure} {x y : FVarId} {u v : Value} {a b : Nat}
    (thisProgram : ctx.program = program)
    (op : decl.value = .fap ``Nat.add #[.fvar x, .fvar y])
    (ty : decl.type = LCNF.ImpureType.tobject)
    (first : findLocalKind? ctx.localKinds x = some .tobject)
    (second : findLocalKind? ctx.localKinds y = some .tobject)
    (dst : findLocalKind? ctx.localKinds decl.fvarId = some .tobject)
    (args : evalArgs env #[.fvar x, .fvar y] = .ok #[u, v])
    (left : NatArgument rt u a) (right : NatArgument rt v b) :
    SiteOK ctx sym (bodyState program rt env (.let decl code)) := by
  refine ⟨naturalAllocationBytes (a + b), ?_, ?_⟩
  · simp only [localCharge?, bodyState, letCharge?, op, p.findExternal, p.externalValue, args]
    exact externalCharge?_iff.mpr (ExternalInputs.nat (op := .add) rfl left right)
  · intro body control facts
    cases control
    exact .pureExternal (.inr (.inl (p.addSupported Source.provides thisProgram op ty first second dst args left right code)))


theorem Admitted.ret {x : FVarId} {v : Value}
    (read : lookup env x = some v) (typed : SemanticValueAtAbi .tobject v)
    (source : findLocalKind? ctx.localKinds x = some .tobject)
    (ok : Returns obs (bodyState program rt env (.return x))) :
    Admitted ctx sym (bodyState program rt env (.return x)) obs 1 := by
  have observed := observationsEqual ok.1 (returnBody read)
  subst obs
  let final : MachineState := { program, runtime := rt, env, control := .yielded v }
  have yielded : executeStep validationExternals (bodyState program rt env (.return x)) =
      .next final := by simp [executeStep, coreStep, bodyState, lookupValue, read, final]
  have done : executeStep validationExternals final = .done (ReturnedObservation rt v) := rfl
  refine Admitted.prepend yielded ⟨0, rfl, ?_⟩ ⟨?_, ⟨_, .refl _, done⟩, 0, ?_⟩
  · intro body control facts
    cases control
    refine .ret (actualResult := .tobject) (by rw [getLocal, source]) rfl ?_
    intro other found
    cases Option.some.inj (read.symm.trans found)
    exact typed
  · intro i current reached
    cases reached with
    | refl => exact ⟨0, rfl, fun _ h => nomatch h⟩
    | step step _ => rw [done] at step; contradiction
  · rintro (_ | fuel) enough
    · omega
    · rw [SourceMeter.measure, done]

end FirBlueprint.Targets.NatFragment

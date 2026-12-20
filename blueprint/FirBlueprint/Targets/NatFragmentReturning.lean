import FirBlueprint.Targets.NatFragmentEntryLaw

/-! Recover source readiness from a *returning* body invocation on an
arbitrary environment. There is no assumption that every caller binding
denotes a natural, or even that an unused binding is present. -/

open private Produced Produced.push from FirBlueprint.Targets.NatFragmentAdmission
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


namespace Source

variable {p : EntryProfile program entryName} {s t : MachineState} {hosts : ResolvedHosts}

def Current (p : EntryProfile program entryName) (s : MachineState) : Prop :=
  ∀ {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {code : LCNF.Code .impure},
    ctx.program = program → ctx.localKinds = p.bindings → s.control = .code code →
    ∀ facts, ConcreteStructuredSourceAdmissionSafeAt ctx sym validationExternals .tobject facts
      s.runtime s.env s code

def Along (p : EntryProfile program entryName) (s : MachineState) : Prop :=
  ∀ ⦃i current⦄, ExecSteps validationExternals i s current → Current p current

theorem Along.before (step : executeStep validationExternals s = .next t)
    (now : Current p s) (later : Along p t) : Along p s := by
  intro i current path
  cases path with
  | refl => exact now
  | step h rest =>
    cases ExecResult.next.inj (h.symm.trans step)
    exact later rest

theorem Along.ready (ok : Along p s) :
    ConcreteStructuredReachablySourceReady program sym target hosts validationExternals s := by
  intro count current steps
  constructor
  intro context fnCode function spec labels entryRuntime sourceRuntime entryStore targetStore
    entryWitness witness functionResult expected facts remaining sourceEnv sourceCode targetLocals
    targetCode after physical active related step
  obtain ⟨resultKind, locals⟩ := uniqueRow p spec
  have focus := related.core.core.focus
  rw [← active, resultKind, ← focus.sourceRuntimeEq, ← focus.sourceEnvEq]
  exact ok steps spec.contextProgram locals focus.sourceControlEq facts

private theorem fromSuffix
    (valid : SourceCode (ofProfile p).paramsScope produced code)
    (pos : Position (ofProfile p) produced code)
    (bound : Produced produced env)
    (ok : Returns obs (bodyState program rt env code)) :
    Along p (bodyState program rt env code) := by
  induction valid generalizing env rt with
  | @ret produced id owned =>
    obtain ⟨v, read, type⟩ := bound id owned
    let final : MachineState := { program, runtime := rt, env, control := .yielded v }
    have next : executeStep validationExternals (bodyState program rt env (.return id)) =
        .next final := by simp [executeStep, coreStep, bodyState, lookupValue, read, final]
    refine Along.before next ?_ ?_
    · intro ctx sym code prog locals control facts
      cases control
      refine .ret ?_
      intro x other here found
      cases here
      cases Option.some.inj (read.symm.trans found)
      exact type
    · intro i current path
      cases path with
      | refl => exact fun _ _ h => nomatch h
      | step h _ => cases h
  | @literal produced decl tail n op fresh next ih =>
    have step := literalBodyStep (program := program) (runtime := rt) (env := env) (tail := tail) op
    refine Along.before step ?_ (ih pos.tail (Produced.push bound _ _) (ok.next step))
    intro ctx sym code prog locals control facts
    cases control
    obtain ⟨typed, kinds⟩ := pos.covered locals
    cases typed with
    | letBind ty _ =>
      have dst := kinds decl.fvarId (by simp [localNames])
      exact .directLet (.inr (.inl (.intro n op (literalKind op ty) (by rw [getLocal, dst]))))
  | @add produced decl tail x y op first second fresh next ih =>
    obtain ⟨u, v, a, b, staged, resumed, args, left, right, stage, invoked,
      respond, yielded, restore⟩ := p.replayAdd op ok
    refine Along.before stage ?_ (Along.before respond ?_ (Along.before restore ?_
      (ih pos.tail (Produced.push bound _ _) (((ok.next stage).next respond).next restore))))
    · intro ctx sym code prog locals control facts
      cases control
      obtain ⟨typed, kinds⟩ := pos.covered locals
      cases typed with
      | letBind ty _ =>
        have l := kinds x (List.mem_append_left _ first)
        have r := kinds y (List.mem_append_left _ second)
        have dst := kinds decl.fvarId (by simp [localNames])
        exact .pureExternal (.inr (.inl (p.addSupported Source.provides prog op ty l r dst args left right tail)))
    · intro ctx sym code prog locals control
      rw [invoked] at control
      contradiction
    · intro ctx sym code prog locals control
      rw [yielded] at control
      contradiction

theorem returningReady (p : EntryProfile program entryName)
    (ok : Returns obs (bodyState program rt env p.code)) :
    ConcreteStructuredReachablySourceReady program sym target hosts validationExternals
      (bodyState program rt env p.code) := by
  have along : Along p (bodyState program rt env p.code) :=
    fromSuffix p.sourceCode .start (by intro id member; cases member) ok
  intro i current path
  exact along.ready path

end Source

end FirBlueprint.Targets.NatFragment

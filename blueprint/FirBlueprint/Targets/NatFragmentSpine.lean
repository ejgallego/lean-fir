import FirBlueprint.Targets.RootedBudget
import FirBlueprint.Targets.NatFragmentReturning

/-! Obtain the exact paid path by replay of a successful body invocation
with arbitrary initial environment. This constructs admissions directly at
the selected context and charges calls only once. -/

open private Produced Produced.push from FirBlueprint.Targets.NatFragmentAdmission
open private literalKind from FirBlueprint.Targets.NatFragmentLowering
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


namespace Source

variable {p : EntryProfile program entryName} {impl : ExternalImpl}

def Routed (impl : ExternalImpl) (ctx : Fir.Wasm.Context) (sym : Fir.Wasm.Module) (s : MachineState)
    (code : LCNF.Code .impure) (obs : Observation) : Prop :=
  ∃ last bytes, Rooted.Spine ctx sym impl .tobject s code last bytes ∧
    executeStep impl last = .done obs ∧
    SourceMeter.measure validationExternals localCharge? (advances code + 1) s =
      some (.done obs, bytes)

private theorem prepend {s t : MachineState} {fuel price cost : Nat}
    (step : executeStep validationExternals s = .next t)
    (charged : localCharge? s = some price)
    (tail : SourceMeter.measure validationExternals localCharge? fuel t =
      some (.done obs, cost)) :
    SourceMeter.measure validationExternals localCharge? (fuel + 1) s =
      some (.done obs, price + cost) := by
  rw [SourceMeter.measure, step]
  simp [charged, tail]

private theorem route (provider : ProvidesAdd impl)
    (valid : SourceCode (ofProfile p).paramsScope produced code)
    (pos : Position (ofProfile p) produced code)
    (bound : Produced produced env)
    (thisProgram : ctx.program = program)
    (locals : ctx.localKinds = p.bindings)
    (ok : Returns obs (bodyState program rt env code)) :
    Routed impl ctx sym (bodyState program rt env code) code obs := by
  induction valid generalizing env rt with
  | @ret produced id owned =>
    obtain ⟨v, read, type⟩ := bound id owned
    have observed := observationsEqual ok.1 (returnBody read)
    subst obs
    let final : MachineState := { program, runtime := rt, env, control := .yielded v }
    have next : executeStep validationExternals (bodyState program rt env (.return id)) =
        .next final := by simp [executeStep, coreStep, bodyState, lookupValue, read, final]
    have done : executeStep validationExternals final = .done (ReturnedObservation rt v) := rfl
    have kind := (pos.covered locals).2 id (by simp [owned])
    have ret : executeStep impl (bodyState program rt env (.return id)) =
        .next final := by simp [executeStep, coreStep, bodyState, lookupValue, read, final]
    refine ⟨final, 0, .ret ?_ ret, rfl, ?_⟩
    · intro facts
      refine .ret (actualResult := .tobject) (by rw [getLocal, kind]) rfl ?_
      intro other found
      cases Option.some.inj (read.symm.trans found)
      exact type
    · change SourceMeter.measure _ _ 2 _ = _
      rw [SourceMeter.measure, next]
      simp [SourceMeter.measure, done, localCharge?, bodyState]
  | @literal produced decl tail n op fresh next ih =>
    obtain ⟨typed, kinds⟩ := pos.covered locals
    cases typed with
    | letBind ty _ =>
      have dst := kinds decl.fvarId (by simp [localNames])
      have step := literalBodyStep (program := program) (runtime := rt) (env := env) (tail := tail) op
      obtain ⟨last, cost, path, done, measured⟩ := ih pos.tail (Produced.push bound _ _) (ok.next step)
      have price : localCharge? (bodyState program rt env (.let decl tail)) =
          some (directLetAllocationCost decl) := by
        simp [localCharge?, bodyState, letCharge?, directCharge?, op]
      refine ⟨_, _, .direct (fun _ =>
        .inr (.inl (.intro n op (literalKind op ty) (by rw [getLocal, dst]))))
        (materialize op).1 path, done, ?_⟩
      rw [advances, op]
      exact prepend step price measured
  | @add produced decl tail x y op first second fresh next ih =>
    obtain ⟨typed, kinds⟩ := pos.covered locals
    cases typed with
    | letBind ty _ =>
      obtain ⟨u, v, a, b, staged, resumed, args, left, right, stage, invoked,
        respond, yielded, restore⟩ := p.replayAdd op ok
      obtain ⟨last, cost, path, done, measured⟩ :=
        ih pos.tail (Produced.push bound _ _) (((ok.next stage).next respond).next restore)
      have l := kinds x (List.mem_append_left _ first)
      have r := kinds y (List.mem_append_left _ second)
      have dst := kinds decl.fvarId (by simp [localNames])
      have price := ((ofProfile p).prepare (impl := validationExternals) (code := tail)
        op args left right).2
      have callCost : localCharge? staged = some 0 := by simp [localCharge?, invoked]
      have bindCost : localCharge? resumed = some 0 := by simp [localCharge?, yielded]
      refine ⟨_, _, .external (.inr (.inl
        (p.addSupported provider thisProgram op ty l r dst args left right tail)))
        ((ofProfile p).prepare op args left right).1
        ((ofProfile p).invoke provider left right) rfl path, done, ?_⟩
      rw [advances, op]
      simpa only [Nat.zero_add] using
        prepend stage price (prepend respond callCost (prepend restore bindCost measured))

theorem routed (p : EntryProfile program entryName) (provider : ProvidesAdd impl)
    (thisProgram : ctx.program = program) (locals : ctx.localKinds = p.bindings)
    (ok : Returns obs (bodyState program rt env p.code)) :
    Routed impl ctx sym (bodyState program rt env p.code) p.code obs :=
  route provider p.sourceCode .start (by intro id member; cases member) thisProgram locals ok

end Source

end FirBlueprint.Targets.NatFragment

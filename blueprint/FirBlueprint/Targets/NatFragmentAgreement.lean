import FirBlueprint.Targets.NatFragmentReadSet

/-! Changing unused source bindings preserves the returned observation,
including the ordered external trace and total interpreter charge. -/

open FirBlueprint.Targets.UnifiedFragment
open private uniqueNat from FirBlueprint.Targets.NatFragmentCompute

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

def Agree (code : LCNF.Code .impure) (env other : Env) : Prop :=
  ∀ id : FVarId, id.name ∈ reads code → lookup env id = lookup other id

structure SameReturn (obs : Observation) (s t : MachineState) : Prop where
  reached : Returns obs t
  run : ∀ fuel, Fir.LeanIR.Impure.run fuel validationExternals s = .done obs →
    Fir.LeanIR.Impure.run fuel validationExternals t = .done obs
  cost : ∀ fuel bytes,
    SourceMeter.measure validationExternals localCharge? fuel s = some (.done obs, bytes) →
    SourceMeter.measure validationExternals localCharge? fuel t = some (.done obs, bytes)

variable {s t s' t' : MachineState} {other : Env}

theorem Agree.bind (eq : Agree code env other) (id : FVarId) (v : Value) :
    Agree code (bind env id v) (bind other id v) := by
  intro x used
  simp [Fir.LeanIR.Impure.bind, lookup, eq x used]

theorem SameReturn.step (head : executeStep validationExternals s = .next s')
    (other : executeStep validationExternals t = .next t')
    (charge : localCharge? s = localCharge? t) (tail : SameReturn obs s' t') :
    SameReturn obs s t := by
  refine ⟨⟨prependStep other tail.reached.1, tail.reached.2⟩, ?_, ?_⟩
  · rintro (_ | fuel) raw
    · contradiction
    · rw [Fir.LeanIR.Impure.run, head] at raw
      rw [Fir.LeanIR.Impure.run, other]
      exact tail.run fuel raw
  · rintro (_ | fuel) bytes measured
    · simp [SourceMeter.measure] at measured
    · rw [SourceMeter.measure, head, charge] at measured
      rw [SourceMeter.measure, other]
      cases price : localCharge? t with
      | none => simp [price] at measured
      | some amount =>
        cases next : SourceMeter.measure validationExternals localCharge? fuel s' with
        | none => simp [price, next] at measured
        | some pair =>
          obtain ⟨out, rest⟩ := pair
          simp [price, next] at measured
          obtain ⟨rfl, rfl⟩ := measured
          simp [tail.cost _ _ next]

private theorem sameRet {id : FVarId}
    (ok : Returns obs (bodyState program rt env (.return id)))
    (eq : lookup env id = lookup other id) :
    SameReturn obs (bodyState program rt env (.return id))
      (bodyState program rt other (.return id)) := by
  cases read : lookup env id with
  | none =>
    exact False.elim (ok.noFault (other := bodyState program rt env (.return id))
      (fault := .unknownVar id) (by simp [bodyState, executeStep, coreStep, lookupValue, read, fail]))
  | some value =>
    have e := observationsEqual ok.1 (returnBody read)
    subst obs
    let final (locals : Env) : MachineState :=
      { program, runtime := rt, env := locals, control := .yielded value }
    have done (locals) : executeStep validationExternals (final locals) =
        .done (ReturnedObservation rt value) := rfl
    have next (locals) (found : lookup locals id = some value) :
        executeStep validationExternals (bodyState program rt locals (.return id)) =
          .next (final locals) := by
      simp [executeStep, coreStep, bodyState, lookupValue, found, final]
    refine SameReturn.step (next env read) (next other (eq.symm.trans read)) rfl
      ⟨⟨⟨0, _, .refl _, done other⟩, value, rfl⟩, ?_, ?_⟩
    · rintro (_ | fuel) raw
      · contradiction
      · rw [run, done]
    · rintro (_ | fuel) bytes metered
      · simp [SourceMeter.measure] at metered
      · rw [SourceMeter.measure, done] at metered ⊢
        exact metered


def AgreesOn (borrowed produced : FirBlueprint.Contracts.NatFragment.Scope)
    (code : LCNF.Code .impure) (env other : Env) : Prop :=
  ∀ id : FVarId, id.name ∈ borrowed ++ produced → id.name ∈ reads code →
    lookup env id = lookup other id

theorem AgreesOn.bind (eq : AgreesOn borrowed produced code env other) (id : FVarId) (v : Value) :
    AgreesOn borrowed (id.name :: produced) code (bind env id v) (bind other id v) := by
  intro x inside used
  by_cases same : id.name = x.name
  · simp [Fir.LeanIR.Impure.bind, lookup, same]
  have old : x.name ∈ borrowed ++ produced := by
    simpa [Ne.symm same] using inside
  simp [Fir.LeanIR.Impure.bind, lookup, same, eq x old used]

theorem EntryProfile.sameOn (p : EntryProfile program entryName)
    (valid : SourceCode borrowed produced code)
    (ok : Returns obs (bodyState program rt env code)) (agree : AgreesOn borrowed produced code env other) :
    SameReturn obs (bodyState program rt env code) (bodyState program rt other code) := by
  induction valid generalizing env other rt with
  | @ret produced id owned => exact sameRet ok (agree id (List.mem_append_right _ owned) (by simp [reads]))
  | @literal produced decl tail n op fresh next ih =>
    have step := literalBodyStep (program := program) (runtime := rt) (env := env) (tail := tail) op
    have same : AgreesOn borrowed produced tail env other :=
      fun id inside mem => agree id inside (by simpa [reads, op] using mem)
    refine SameReturn.step step (literalBodyStep op) ?_ (ih (ok.next step) (same.bind _ _))
    simp [localCharge?, letCharge?, directCharge?, bodyState, op]
  | @add produced decl tail x y op xOk yOk fresh next ih =>
    obtain ⟨l, r, a, b, _, _, args, left, right, stage, invoked, call, yielded, restore⟩ :=
      p.replayAdd op ok
    have same : AgreesOn borrowed produced tail env other :=
      fun id inside mem => agree id inside (by simp [reads, op, mem])
    have nextOK := ((ok.next stage).next call).next restore
    have rest := ih nextOK (same.bind _ _)
    have lx : lookup other x = some l :=
      (agree x xOk (by simp [reads, op])).symm.trans (pair_lookup args).1
    have ry : lookup other y = some r :=
      (agree y yOk (by simp [reads, op])).symm.trans (pair_lookup args).2
    have alt : Returns obs (bodyState program rt other (.let decl tail)) :=
      ⟨additionBodySteps p op lx ry left right rest.reached.1, ok.2⟩
    obtain ⟨l', r', a', b', _, _, args', left', right', stage', invoked', call', yielded', restore'⟩ :=
      p.replayAdd op alt
    cases Option.some.inj (lx.symm.trans (pair_lookup args').1)
    cases Option.some.inj (ry.symm.trans (pair_lookup args').2)
    cases uniqueNat left left'
    cases uniqueNat right right'
    refine SameReturn.step stage stage' ?_ (SameReturn.step call call' ?_
      (SameReturn.step restore restore' ?_ rest))
    · simp only [localCharge?, letCharge?, bodyState, op, p.findExternal, p.externalValue, args, args']
    · simp [localCharge?, invoked, invoked']
    · simp [localCharge?, yielded, yielded']

theorem EntryProfile.sameBody (p : EntryProfile program entryName)
    (valid : SourceCode borrowed produced code)
    (ok : Returns obs (bodyState program rt env code)) (agree : Agree code env other) :
    SameReturn obs (bodyState program rt env code) (bodyState program rt other code) := by
  exact p.sameOn valid ok (fun id _ used => agree id used)

theorem EntryProfile.sameEntry (p : EntryProfile program entryName) {u v u' v' : Value}
    (ok : Returns obs (initialState program entryName #[u, v] rt))
    (l : p.left.fvarId.name ∈ reads p.code → u = u')
    (r : p.right.fvarId.name ∈ reads p.code → v = v') :
    SameReturn obs (initialState program entryName #[u, v] rt)
      (initialState program entryName #[u', v'] rt) := by
  have step := enteredBody p rt u v
  refine SameReturn.step step (enteredBody p rt u' v') rfl
    (p.sameBody p.sourceCode (ok.next step) ?_)
  intro id mem
  by_cases first : p.left.fvarId.name = id.name
  · have eq := l (first.symm ▸ mem)
    simp [Fir.LeanIR.Impure.bind, lookup, ← first, p.different, eq]
  by_cases second : p.right.fvarId.name = id.name
  · have eq := r (second.symm ▸ mem)
    simp [Fir.LeanIR.Impure.bind, lookup, ← second, eq]
  simp [Fir.LeanIR.Impure.bind, lookup, first, second]

end FirBlueprint.Targets.NatFragment

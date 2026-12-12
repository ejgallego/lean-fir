import FirBlueprint.Targets.NatFragmentCharges

/-! Every reached code state on a returning source execution of the
canonical fragment has a production admission at the meter's charge. -/

open FirBlueprint.Targets.UnifiedFragment
open private findObjectRow from FirBlueprint.Targets.NatFragmentLowering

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

private def Produced (scope : FirBlueprint.Contracts.NatFragment.Scope) (env : Env) : Prop :=
  ∀ id : FVarId, id.name ∈ scope →
    ∃ value, lookup env id = some value ∧ SemanticValueAtAbi .tobject value

private theorem Produced.push (bound : Produced produced env) (id : FVarId) (n : Nat) :
    Produced (id.name :: produced) (bind env id (literal rt (.nat n)).2) := by
  intro candidate member
  by_cases same : candidate.name = id.name
  · have typed {runtime value n} (arg : NatArgument runtime value n) :
        SemanticValueAtAbi .tobject value := by cases arg <;> exact .tobject _
    exact ⟨_, by simp [Fir.LeanIR.Impure.bind, lookup, same], typed (literalNatArgument rt n)⟩
  · obtain ⟨v, read, type⟩ := bound candidate (by simpa [same] using member)
    exact ⟨v, by simp [Fir.LeanIR.Impure.bind, lookup, Ne.symm same, read], type⟩

private theorem bodyAdmission (p : EntryProfile program entryName)
    (thisProgram : ctx.program = program)
    (valid : SourceCode borrowed produced code) (typed : CanonicalTObjectCode code)
    (covers : ∀ id : FVarId, id.name ∈ borrowed ++ produced ++ localNames code →
      findLocalKind? ctx.localKinds id = some .tobject)
    (bound : Produced produced env)
    (ok : Returns obs (bodyState program rt env code)) :
    Admitted ctx sym (bodyState program rt env code) obs (advances code) := by
  induction valid generalizing env rt with
  | @ret produced id owned =>
    obtain ⟨v, read, type⟩ := bound id owned
    exact Admitted.ret read type (covers id (by simp [owned])) ok
  | @literal produced decl tail n op fresh next ih =>
    cases typed with
    | letBind ty rest =>
      have step := literalBodyStep (program := program) (runtime := rt) (env := env) (tail := tail) op
      have dst := covers decl.fvarId (by simp [localNames])
      rw [advances, op]
      refine Admitted.prepend step (SiteOK.literal op ty dst)
        (ih rest ?_ (bound.push _ _) (ok.next step))
      intro id member
      apply covers
      simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member
  | @add produced decl tail x y op first second fresh next ih =>
    cases typed with
    | letBind ty rest =>
      have l := covers x (List.mem_append_left _ first)
      have r := covers y (List.mem_append_left _ second)
      have dst := covers decl.fvarId (by simp [localNames])
      obtain ⟨u, v, a, b, staged, resumed, args, left, right, stage, invoked,
        respond, yielded, restore⟩ := p.replayAdd op ok
      have stageOK : SiteOK ctx sym staged := by
        refine ⟨0, by simp [localCharge?, invoked], ?_⟩
        intro _ h
        rw [invoked] at h
        contradiction
      have resumeOK : SiteOK ctx sym resumed := by
        refine ⟨0, by simp [localCharge?, yielded], ?_⟩
        intro _ h
        rw [yielded] at h
        contradiction
      rw [advances, op]
      refine Admitted.prepend stage (p.addSite thisProgram op ty l r dst args left right)
        (Admitted.prepend respond stageOK (Admitted.prepend restore resumeOK
          (ih rest ?_ (bound.push _ _) (((ok.next stage).next respond).next restore))))
      intro id member
      apply covers
      simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member

theorem EntryProfile.admitted (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (row : ConcreteGeneratedInternalDeclaration program p.entry ctx p.code sym fn target)
    {u v : Value} (ok : Returns obs (initialState program entryName #[u, v] rt)) :
    Admitted ctx sym (initialState program entryName #[u, v] rt) obs (advances p.code + 1) := by
  have enter := enteredBody p rt u v
  refine Admitted.prepend enter ⟨0, rfl, fun _ h => nomatch h⟩
    (bodyAdmission p row.contextProgram p.sourceCode p.canonical ?_ ?_ (ok.next enter))
  · intro id member
    rw [(p.generated lower row).2]
    apply findObjectRow
    simpa [codeBinderNames p.sourceCode] using member
  · intro id member
    contradiction

end FirBlueprint.Targets.NatFragment

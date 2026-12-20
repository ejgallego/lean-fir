import FirBlueprint.Targets.NatFragmentPrefixes
import FirTalos.ConcreteResumableWasm

/-! The canonical profile, supplied separately, gives the actual
declaration row. Every invariant state is ready at that row without
assuming any successful run. -/

open private findObjectRow literalKind from FirBlueprint.Targets.NatFragmentLowering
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

variable {base : RuntimeState} {a b : Nat} {p : EntryProfile program entryName}
  {steps cost : Nat} {s : MachineState}

theorem Position.covered (pos : Position (ofProfile p) produced code)
    (locals : ctx.localKinds = p.bindings) :
    CanonicalTObjectCode code ∧
    ∀ id : FVarId, id.name ∈ (ofProfile p).paramsScope ++ produced ++ localNames code →
      findLocalKind? ctx.localKinds id = some .tobject := by
  induction pos with
  | start =>
    refine ⟨p.canonical, ?_⟩
    intro id member
    rw [locals]
    apply findObjectRow
    simpa [ofProfile, Shape.paramsScope, codeBinderNames p.sourceCode] using member
  | tail _ ih =>
    obtain ⟨typed, kinds⟩ := ih
    cases typed with
    | letBind ty rest =>
      refine ⟨rest, ?_⟩
      intro id member
      apply kinds
      simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member

theorem readyBody {ν}
    (pos : Position (ofProfile p) produced code)
    (bindings : Bindings base (ofProfile p).paramsScope produced ν rt env)
    (thisProgram : ctx.program = program) (locals : ctx.localKinds = p.bindings) :
    SiteOK ctx sym (bodyState program rt env code) ∧
    ∀ facts, ConcreteStructuredSourceAdmissionSafeAt ctx sym validationExternals .tobject facts rt env
      (bodyState program rt env code) code := by
  obtain ⟨typed, kinds⟩ := pos.covered locals
  cases pos.checked with
  | @ret _ id owned =>
    obtain ⟨v, read, arg⟩ := bindings.meaning.read id (List.mem_append_right _ owned)
    have kind := kinds id (by simp [owned])
    have typedValue : SemanticValueAtAbi .tobject v := by
      generalize ν id.name = n at arg
      cases arg <;> exact .tobject _
    refine ⟨⟨0, rfl, ?_⟩, ?_⟩
    · intro body control facts
      cases control
      refine .ret (actualResult := .tobject) (by rw [getLocal, kind]) rfl ?_
      intro other found
      cases Option.some.inj (read.symm.trans found)
      exact typedValue
    · intro facts
      refine .ret ?_
      intro x other control found
      cases control
      cases Option.some.inj (read.symm.trans found)
      exact typedValue
  | @literal _ decl tail n op _ _ =>
    cases typed with
    | letBind ty _ =>
      have dst := kinds decl.fvarId (by simp [localNames])
      exact ⟨SiteOK.literal op ty dst, fun _ =>
        .directLet (.inr (.inl (.intro n op (literalKind op ty) (by rw [getLocal, dst]))))⟩
  | @add _ decl tail x y op first second _ _ =>
    obtain ⟨u, readX, left⟩ := bindings.meaning.read x first
    obtain ⟨v, readY, right⟩ := bindings.meaning.read y second
    cases typed with
    | letBind ty _ =>
      have l := kinds x (List.mem_append_left _ first)
      have r := kinds y (List.mem_append_left _ second)
      have dst := kinds decl.fvarId (by simp [localNames])
      have args := operands readX readY
      exact ⟨p.addSite thisProgram op ty l r dst args left right, fun _ =>
        .pureExternal (.inr (.inl (p.addSupported Source.provides thisProgram op ty l r dst args left right tail)))⟩

theorem Invariant.ready (h : Invariant (ofProfile p) base a b steps cost s)
    (lower : lowerSupported program = .ok sym)
    (row : ConcreteGeneratedInternalDeclaration program p.entry ctx p.code sym fn target) :
    SiteOK ctx sym s := by
  cases h with
  | body pos bindings _ => exact (readyBody (sym := sym) pos bindings row.contextProgram (p.generated lower row).2).1
  | _ => exact ⟨0, rfl, fun _ h => nomatch h⟩

end Source

end FirBlueprint.Targets.NatFragment

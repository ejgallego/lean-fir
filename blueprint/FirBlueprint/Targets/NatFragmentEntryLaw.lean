import FirBlueprint.Targets.NatFragmentLaws
import FirBlueprint.Targets.NatFragmentSound

/-! The entry logic is source-only. Typed parameters may be looked up
in any environment. No equality to a prescribed binding list is needed. -/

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

variable {base : RuntimeState} {a b : Nat} {q : Shape program entryName}
  {p : EntryProfile program entryName} {u v : Value} {hosts : ResolvedHosts}

theorem bodyEntry (q : Shape program entryName)
    (bound : Below rt)
    (first : lookup env q.left.fvarId = some u) (second : lookup env q.right.fvarId = some v)
    (left : NatArgument rt u a) (right : NatArgument rt v b) :
    Invariant q rt a b (advances q.body) ((formula program entryName).bytes a b)
      (bodyState program rt env q.body) := by
  rw [q.analysis]
  apply Invariant.body .start
  · rw [specialize_input]
    refine ⟨⟨bound, ?_⟩, Growth.refl bound, by simp⟩
    intro id member
    simp [Shape.paramsScope] at member
    have eqOfName (i j : FVarId) (eq : i.name = j.name) : i = j := by
      cases i; cases j; cases eq; rfl
    rcases member with l | r
    · refine ⟨u, ?_, ?_⟩
      · rw [eqOfName id q.left.fvarId l]
        exact first
      · simpa [inputNaturals, bindNatural, l, Ne.symm q.distinct] using left
    · refine ⟨v, ?_, ?_⟩
      · rw [eqOfName id q.right.fvarId r]
        exact second
      · simpa [inputNaturals, bindNatural, r] using right
  · rw [Predicts, result, q.analysis]

theorem Holds.reachable {s : MachineState} (initial : Holds (ofProfile p) s) :
    ConcreteStructuredReachablySourceReady program sym target hosts validationExternals s := by
  obtain ⟨_, _, _, _, _, invariant⟩ := initial
  intro count current steps
  obtain ⟨_, _, _, _, _, _, reached⟩ := invariant.prefix provides steps
  exact reached.readyAt

theorem entryLaws (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    ∃ p : EntryProfile program entryName, ∃ sym target hosts,
      lowerSupported program = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ConcreteStructuredSourceInvariantLaws program sym target hosts validationExternals
        (Holds (ofProfile p)) ∧
      ∀ {rt u v a b}, Below rt → NatArgument rt u a → NatArgument rt v b →
        Sound (ofProfile p) rt u v a b validationExternals ∧
        Holds (ofProfile p) (initialState program entryName #[u,v] rt) ∧
        ∀ {env}, lookup env p.left.fvarId = some u → lookup env p.right.fvarId = some v →
          Holds (ofProfile p) (bodyState program rt env p.code) := by
  obtain ⟨p, sym, target, hosts, _, _, lower, valid, adapt, resolve, _, _, soundness, _⟩ :=
    canonicalSound source canonical
  refine ⟨p, _, _, _, lower, valid, adapt, resolve, laws p, ?_⟩
  intro rt u v a b bound left right
  exact ⟨soundness bound left right, ⟨_, _, _, _, _, .start bound left right⟩,
    fun x y => ⟨_, _, _, _, _, bodyEntry (ofProfile p) bound x y left right⟩⟩

end Source

end FirBlueprint.Targets.NatFragment

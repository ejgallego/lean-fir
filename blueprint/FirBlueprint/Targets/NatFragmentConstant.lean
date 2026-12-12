import FirBlueprint.Targets.NatFragmentVacuity
import FirBlueprint.Targets.NatFragmentMultiStep

/-! A constant entry with two unused arguments. No execution of
its body requires space or invokes the retained addition import. -/

open private a b total parameter binding multiStepEntry from FirBlueprint.Targets.NatFragmentMultiStep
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


namespace Constant

private def body : LCNF.Code .impure :=
  .let (binding total (.lit (.nat 7))) (.return total)

private def entry : LCNF.Decl .impure :=
  { multiStepEntry with name := `seven, value := .code body }

noncomputable def prog : Fir.LeanIR.ImpureProgram :=
  { natAddProgram with decls := #[natAddExternalDeclaration, entry] }

theorem source : SourceProgram prog `seven := by
  apply Or.inr
  refine ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, ?_, natAddSourcePair.2.2.2.2.2.2.2.2.2.2⟩
  exact ⟨rfl, rfl, by decide, checkSourceCode_sound _ _ _ (by decide)⟩

theorem canonical : CanonicalTObjectProgram prog := by
  apply Or.inr
  refine ⟨rfl, rfl, ?_, natAddCanonicalTObjectPair.2.2.2.1, ?_, natAddCaptureBody.2.2.2⟩
  · intro param member
    change param ∈ [parameter a, parameter b] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · exact .letBind rfl (.ret _)

theorem measured (rt : RuntimeState) (x y : Value) (fuel : Nat) :
    measuredProgram fuel prog `seven #[x,y] rt =
      some (.done (ReturnedObservation rt (immediateNaturalValue 7)), 0) ↔ 4 ≤ fuel := by
  match fuel with
  | 0 | 1 | 2 | 3 => exact iff_of_false (by intro h; cases h) (by decide)
  | k + 4 => exact iff_of_true rfl (by omega)

def shape (kind : AbiKind) : Fir.Wasm.Module :=
  symbolicModule { name := `seven
                   params := (objectRows [a,b]).toArray
                   locals := (objectRows [total]).toArray
                   results := #[kind]
                   body := symbolicBody body }

theorem layout (lower : lowerSupported prog = .ok sym) :
    ∃ k, sym = shape k ∧ AbiKind.tobject.leanCompatible k = true := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨k, compat, low⟩ := p.lowered
  have found : prog.findDecl? `seven = some entry := rfl
  have same := Option.some.inj (p.findEntry.symm.trans found)
  have params := p.entryParams
  have code := p.entryCode
  rw [same] at params code
  change #[parameter a, parameter b] = _ at params
  change LCNF.DeclValue.code body = _ at code
  simp only [Array.mk.injEq, List.cons.injEq] at params
  obtain ⟨eq, eq', _⟩ := params
  refine ⟨k, (Except.ok.inj (lower.symm.trans low)).trans ?_, compat⟩
  unfold EntryProfile.symbolicFunction
  rw [← eq, ← eq', ← LCNF.DeclValue.code.inj code]
  unfold shape
  congr 2
  simp [body, Fir.LeanIR.ImpureHygiene.codeBinders, binding]

end Constant

end FirBlueprint.Targets.NatFragment

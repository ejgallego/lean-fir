import FirBlueprint.Targets.NatFragmentDomain
import FirBlueprint.Targets.NatFragmentMultiStep
import FirBlueprint.Targets.NatFragmentMonotone

/-! A function that adds its first parameter to itself. No input
allocation or encoding assumption is needed for the second slot. -/

open private a b total parameter binding plus multiStepEntry from FirBlueprint.Targets.NatFragmentMultiStep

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


namespace Double

private def body : LCNF.Code .impure :=
  .let (binding total (plus a a)) (.return total)

private def entry : LCNF.Decl .impure :=
  { multiStepEntry with name := `twice, value := .code body }

noncomputable def prog : Fir.LeanIR.ImpureProgram :=
  { natAddProgram with decls := #[natAddExternalDeclaration, entry] }

theorem source : SourceProgram prog `twice := by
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

theorem used (p : EntryProfile prog `twice) :
    p.left.fvarId.name ∈ reads p.code ∧ p.right.fvarId.name ∉ reads p.code := by
  have found : prog.findDecl? `twice = some entry := rfl
  have same := Option.some.inj (p.findEntry.symm.trans found)
  have params := p.entryParams
  have code := p.entryCode
  rw [same] at params code
  change #[parameter a, parameter b] = _ at params
  change LCNF.DeclValue.code body = _ at code
  simp only [Array.mk.injEq, List.cons.injEq] at params
  obtain ⟨eq, eq', _⟩ := params
  rw [← eq, ← eq', ← LCNF.DeclValue.code.inj code]
  decide

theorem returns (rt : RuntimeState) (u ignored : Value) (fuel : Nat)
    (below : Below rt) (old : Earlier rt u) :
    (∃ obs value, runProgram fuel validationExternals prog `twice #[u, ignored] rt = .done obs ∧
      obs.outcome = .returned value) ↔ 6 ≤ fuel ∧ ∃ n, NatArgument rt u n := by
  obtain ⟨p⟩ := entryProfile source canonical
  rw [p.returns_iff below (fun _ => old) (fun h => ((used p).2 h).elim),
    Option.isSome_iff_exists, p.decode_some, EntryProfile.Accepts]
  simp [(used p).1, (used p).2, show neededFuel prog `twice = 6 by rfl]

def read? (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (gas n : Nat) (ignored : Wasm.Value) : Option Nat := do
  let (st, l, _) ← prepare? sym target.wasmModule n 0
  let idx ← target.wasmModule.findExport (`twice).toString
  let .Success values last := Wasm.run gas target.wasmModule idx st
    [ignored, physicalOfLane (.word32 l)] hosts.env | none
  NatAddRun.read? last values

theorem same (p : EntryProfile prog `twice)
    (lower : lowerSupported prog = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (hosts : ResolvedHosts) (gas n : Nat) (ignored : Wasm.Value) :
    read? sym target hosts gas n ignored = answer? sym target hosts `twice gas n 0 := by
  cases prep : prepare? sym target.wasmModule n 0 with
  | none => simp [read?, answer?, execute?, prep]
  | some pair =>
    obtain ⟨st, l, r⟩ := pair
    cases found : target.wasmModule.findExport (`twice).toString with
    | none => simp [read?, answer?, execute?, prep, found]
    | some idx =>
      have eq := p.sameExport lower adapt found (x := physicalOfLane (.word32 l))
        (x' := physicalOfLane (.word32 l)) (y := ignored) (y' := physicalOfLane (.word32 r))
        (fun _ => rfl) (fun h => ((used p).2 h).elim) st hosts.env gas []
      simp [read?, answer?, execute?, prep, found, eq]
      cases Wasm.run gas target.wasmModule idx st
        [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] hosts.env <;> rfl

end Double

end FirBlueprint.Targets.NatFragment

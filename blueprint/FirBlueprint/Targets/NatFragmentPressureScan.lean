import FirBlueprint.Targets.NatFragmentShift
import FirBlueprint.Targets.NatFragmentLimit

/-! Three consecutive 40-byte allocations at the top of wasm32. -/

open FirBlueprint.Contracts FirBlueprint.Targets.SourceSafety FirBlueprint.Targets.UnifiedFragment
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


namespace Multi

open private multiStepSource multiStepCanonical multiStepEntry multiStepBody a b parameter
  from FirBlueprint.Targets.NatFragmentMultiStep

abbrev Profile := EntryProfile multiStepProgram `natFragmentMultiStep

noncomputable def args (p : Profile) :=
  Provider.inputs p (immediateNaturalValue 2147483647) (immediateNaturalValue 2147483647)

theorem used (p : Profile) :
    p.left.fvarId.name ∈ reads p.code ∧ p.right.fvarId.name ∈ reads p.code := by
  have found : multiStepProgram.findDecl? `natFragmentMultiStep = some multiStepEntry := rfl
  have same := Option.some.inj (p.findEntry.symm.trans found)
  have params := p.entryParams
  have code := p.entryCode
  rw [same] at params code
  change #[parameter a, parameter b] = _ at params
  change LCNF.DeclValue.code multiStepBody = _ at code
  simp only [Array.mk.injEq, List.cons.injEq] at params
  obtain ⟨eq, eq', _⟩ := params
  rw [← eq, ← eq', ← LCNF.DeclValue.code.inj code]
  decide

theorem decoded (p : Profile) :
    decode? multiStepProgram `natFragmentMultiStep {} (Body.left p (args p)) (Body.right p (args p)) =
      some (2147483647,2147483647) := by
  obtain ⟨_, _, _, arg⟩ :=
    immediateNaturalInput .initial {} (initialWitness #[] #[]) 2147483647 (by decide)
  apply p.decode_iff.mpr
  rw [select, ite_eq_left (used p).1, select, ite_eq_left (used p).2]
  constructor <;> simpa [Body.left, Body.right, Body.argument, args, Provider.inputs,
    Fir.LeanIR.Impure.bind, lookup, p.different, Ne.symm p.different] using arg

theorem predict (p : Profile) :
    Body.predict? multiStepProgram `natFragmentMultiStep {} (args p) = some ⟨12,120,6442450942⟩ := by
  have fuel : 13 = advances p.code + 2 := (Source.ofProfile p).fuel
  rw [Body.predict_eq p, decoded p, exactPlan.1, show advances p.code = 11 by omega]
  rfl

def stop? (cursor : Nat) : Option (Nat × Nat) :=
  if wordModulus < cursor + 40 then some (cursor,4294967294)
  else if wordModulus < cursor + 80 then some (cursor + 40,2147483648)
  else if wordModulus < cursor + 120 then some (cursor + 80,6442450942)
  else none

theorem scan (p : Profile) {cursor : Nat} (valid : Body.AtCursor cursor) :
    Body.scan? multiStepProgram `natFragmentMultiStep {} (args p) cursor = some (stop? cursor) := by
  rw [Body.scan_eq p _ (decoded p), exactPlan.1, demands]
  change some (firstUnpaid cursor [1,4294967294,2147483648,6442450942]) = _
  simp only [firstUnpaid, show naturalAllocationBytes 1 = 0 by rfl, Nat.add_zero, valid.2.2,
    ↓reduceIte, show naturalAllocationBytes 4294967294 = 40 by rfl,
    show naturalAllocationBytes 2147483648 = 40 by rfl,
    show naturalAllocationBytes 6442450942 = 40 by rfl, Nat.add_assoc, stop?]
  split_ifs <;> first | rfl | omega

end Multi

end FirBlueprint.Targets.NatFragment

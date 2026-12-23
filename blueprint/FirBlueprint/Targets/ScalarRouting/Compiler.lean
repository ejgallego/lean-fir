import FirBlueprint.Targets.ScalarRouting.Behavior
import FirBlueprint.Targets.ScalarRouting.Specialization
import FirBlueprint.Targets.UnifiedFragmentModuleAcceptance

/-!
# Building an executable with its proof

After a syntax test, the existing compiler can still reject a program.
On success it supplies the module and resolved hosts. The proof that selection of
the entry succeeds comes from that same compilation. The runner needs
only the image, so proof data is erased.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.CoreFragment (isCodeDecl)
open FirBlueprint.Contracts.UnifiedFragment FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace Fir.Scalar

variable {p : ImpureProgram} {e : Name}

theorem compile_of_unified (unified : checkUnifiedProgram p e = true) :
    ∃ c, checkUnifiedCompilation p = .ok c := by
  obtain ⟨_, _, _, _, sym, target, hosts, lower, _, adapt, resolve⟩ :=
    unifiedCompilerAcceptance_sourceOnly ((checkUnifiedProgram_iff p e).mp unified)
  exact ⟨⟨sym, target, hosts⟩, by
    simp [checkUnifiedCompilation, lower, adapt, resolve, Bind.bind, Except.bind,
      Pure.pure, Except.pure, Except.mapError]⟩

/-- Compilation fixes the source declaration, the physical signature and a
single exported function. Its simulation applies whenever encoding succeeds. -/
structure Image.Correct (a : Image) (p : ImpureProgram) (e : Name) : Prop where
  compiler : checkUnifiedCompilation p = .ok a.compiled
  source : Entry p e a.params a.result
  target : ∃ fn, Export a.compiled e a.index fn ∧
    ∀ xs inputs, a.encode xs = some inputs →
      ∀ provider, Preserves p e a.compiled (a.initial provider) a.index fn a.result xs inputs

/-- The main simulation consumes the production result directly. There is
no restriction to the narrower source-only compilation guarantee. -/
theorem certified {c : UnifiedCompilation} (shape : eligible p e = true)
    (checked : checkUnifiedCompilation p = .ok c) :
    ∃ a, select? p e c = some a ∧ a.Correct p e := by
  obtain ⟨accepted, entry⟩ := Bool.and_eq_true_iff.mp shape
  cases found : p.findDecl? e with
  | none => rw [found] at entry; contradiction
  | some d =>
    simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at entry
    obtain ⟨⟨entry, pos⟩, result⟩ := entry
    have result : effectiveDeclarationResultKind? d ≠ none := Option.isSome_iff_ne_none.mp result
    obtain ⟨body, code⟩ : ∃ body, d.value = .code body := by
      cases h : d.value with
      | code body => exact ⟨body, rfl⟩
      | extern => simp [isCodeDecl, h] at entry
    have fragment := checkedFragment accepted
    have flow := checkedFlow accepted
    have supported := (wasmSupported_iff_closureFlowSafe_of_lowerSupported
      (compilationEquations checked).1).mpr flow
    have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp supported).1).1
    obtain ⟨ks, i, fn, root, kinds, abi, row, use⟩ :=
      fragment.preserves flow result checked found code pos
    refine ⟨⟨c, i, ks, root⟩, ?_, checked,
      ⟨fragment, valid, d, body, found, code, pos, kinds, abi⟩, fn, row, ?_⟩
    · simp [select?, row.exported, found, kinds, abi]
    intro xs inputs encoded provider
    apply use provider xs inputs
    simpa [freshInputs?, kinds, Image.encode] using encoded

/-- The certificate is erased. Changing the export or signature requires a
proof for the changed data. -/
structure Artifact (p : ImpureProgram) (e : Name) extends Image where
  correct : toImage.Correct p e

/-- A missing export is impossible once the entry and compilation
have been checked. This function consumes the selected value once. -/
private def package (chosen : Option Image)
    (proof : ∃ a, chosen = some a ∧ a.Correct p e) : Artifact p e :=
  let present : chosen.isSome := by
    obtain ⟨_, yes, _⟩ := proof
    rw [yes]
    rfl
  ⟨chosen.get present, by
    obtain ⟨a, yes, ok⟩ := proof
    rw [Option.some.inj ((Option.some_get present).trans yes)]
    exact ok⟩

inductive CompileError where
  | ineligible
  | compiler (error : UnifiedCompilationError)

/-- Separate fragment rejection from errors of the ordinary pipeline.
Compiler errors retain their original stage and payload. -/
def compile (p : ImpureProgram) (e : Name) : Except CompileError (Artifact p e) :=
  if shape : eligible p e then
    match checked : checkUnifiedCompilation p with
    | .ok c => .ok (package (select? p e c) (certified shape checked))
    | .error err => .error (.compiler err)
  else .error .ineligible

theorem compile_error (err : CompileError) :
    compile p e = .error err ↔
      match err with
      | .ineligible => eligible p e = false
      | .compiler cause => eligible p e = true ∧ checkUnifiedCompilation p = .error cause := by
  cases err <;> unfold compile <;> split
  all_goals split
  all_goals simp_all

theorem compile_ok {c : UnifiedCompilation} (shape : eligible p e = true)
    (built : checkUnifiedCompilation p = .ok c) :
    ∃ a, compile p e = .ok a ∧ a.compiled = c := by
  have ok : ∃ a, compile p e = .ok a := by
    unfold compile
    rw [dite_eq_left shape]
    split
    · exact ⟨_, rfl⟩
    · simp_all
  obtain ⟨a, eq⟩ := ok
  exact ⟨a, eq, Except.ok.inj (a.correct.compiler.symm.trans built)⟩

/-- The narrower unified source check plus eligibility guarantees
success. This includes the unified check's restrictions on scalar kinds. -/
theorem compile_of_admitSource (accepted : admitSource p e = true) :
    ∃ a, compile p e = .ok a := by
  obtain ⟨shape, checked⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨_, built⟩ := compile_of_unified checked
  obtain ⟨a, eq, _⟩ := compile_ok shape built
  exact ⟨a, eq⟩

theorem scalarFresh {kinds values}
    (typed : SemanticValuesAtAbi kinds values)
    (scalar : ∀ k ∈ kinds, k.isScalar = true) :
    ∀ v ∈ values, FreshEncodable v := by
  induction typed with
  | nil => simp
  | cons head _ ih =>
    intro v mem
    rcases List.mem_cons.mp mem with rfl | tail
    · have hs := scalar _ List.mem_cons_self
      cases head <;> first | contradiction | trivial
    · exact ih (fun j hj => scalar j (List.mem_cons_of_mem _ hj)) v tail

namespace Artifact
variable {xs : Array Value} (a : Artifact p e)

theorem signature :
    (p.findDecl? e).bind (declarationParameterKinds? p) = some a.params := by
  obtain ⟨_, _, found, _, _, kinds, _⟩ := a.correct.source.entry
  rw [found]
  exact kinds

theorem resultKind :
    (p.findDecl? e).bind effectiveDeclarationResultKind? = some a.result := by
  obtain ⟨_, _, found, _, _, _, kind⟩ := a.correct.source.entry
  rw [found]
  exact kind

theorem encodes_iff : (∃ words, a.encode xs = some words) ↔
    SemanticValuesAtAbi a.params.toList xs.toList := by
  obtain ⟨d, _, found, _, _, kinds, _⟩ := a.correct.source.entry
  have scalar := (a.correct.source.fragment.scalar found).2 _ kinds
  have agree : a.encode xs = freshInputs? p d xs := by simp [Image.encode, freshInputs?, kinds]
  rw [agree, freshInputs?_domain kinds]
  exact ⟨And.left, fun typed => ⟨typed, scalarFresh typed scalar⟩⟩

/-- A conservative sufficient condition. Every byte input must belong
to the covered set, even when the program only passes it through. -/
theorem safe {tags : List UInt8} (typed : SemanticValuesAtAbi a.params.toList xs.toList)
    (checked : accepts p tags = true)
    (within : ∀ b, Value.scalar (.uint8 b) ∈ xs.toList → b ∈ tags) :
    Safety.Safe NamedSafety.closed (fun v => SemanticValueAtAbi a.result v ∧ v ∈ xs.toList)
      (initialState p e xs {}) := by
  exact a.correct.source.safe typed (checkedCoverage checked within)

theorem returns (provider : ConcreteExternalImpl)
    (typed : SemanticValuesAtAbi a.params.toList xs.toList)
    {fuel obs v} (done : runProgram fuel rejectExternals p e xs = .done obs)
    (returned : obs.outcome = .returned v) :
    let st := a.initial provider
    ∃ raw, RefinedReturnPost {} v a.result [] st [raw] ∧
      ∃ limit, ∀ gas ≥ limit, a.run? provider xs gas = some (.Success [raw] st) := by
  obtain ⟨inputs, eq⟩ := a.encodes_iff.mpr typed
  obtain ⟨_, _, use⟩ := a.correct.target
  obtain ⟨_, raw, _, rel, n, run⟩ := (use xs inputs eq provider).finite done returned
  exact ⟨raw, rel, n, fun gas le => by simp [Image.run?, eq, run gas le]⟩

end Artifact
end Fir.Scalar

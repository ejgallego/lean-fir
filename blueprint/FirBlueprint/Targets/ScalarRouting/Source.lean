import FirBlueprint.Targets.ScalarRouting.Image
import FirBlueprint.Targets.ScalarRouting.Typing
import FirBlueprint.Targets.SourceFuel

/-!
# What the source checker guarantees

Every source prefix is safe unless it reaches an uncovered byte case.
This result needs the per-declaration validator and the entry signature.
It is independent of compilation and the choice of external implementation.

Requiring all byte inputs to lie in the covered set is sufficient.
A run outside that policy may succeed, for instance when an uncovered
byte is only passed through as data.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.UnifiedFragment
open private caseBodySmaller from FirBlueprint.Contracts.UnifiedFragment

namespace Fir.Scalar

/-- The source typing claim only inspects declarations. No compiler
success, adapted module, selected provider or final result is required. -/
structure Entry (p : ImpureProgram) (e : Name) (params : Array AbiKind) (root : AbiKind) : Prop where
  fragment : Fragment p
  validated : p.decls.all (supportedDecl p) = true
  entry : ∃ d body, p.findDecl? e = some d ∧ d.value = .code body ∧ 0 < d.params.size ∧
    declarationParameterKinds? p d = some params ∧ effectiveDeclarationResultKind? d = some root

variable {p : ImpureProgram} {e : Name} {ks : Array AbiKind} {root : AbiKind} {xs : Array Value}

/-- The static subset neither emits events nor changes the runtime. -/
theorem Active.after {n s t impl} (fragment : Fragment p) (initial : Active p s)
    (steps : ExecSteps impl n s t) : Active p t ∧ t.runtime = s.runtime := by
  induction steps with
  | refl => exact ⟨initial, rfl⟩
  | step head _ ih =>
    obtain ⟨next, eq, _⟩ := initial.next fragment head
    obtain ⟨last, same⟩ := ih next
    exact ⟨last, same.trans eq⟩

/-- The entry signature supplies both the routing invariant and the
unranked call contract for this particular input. -/
theorem Entry.initial (source : Entry p e ks root)
    (typed : SemanticValuesAtAbi ks.toList xs.toList) :
    Active p (initialState p e xs {}) ∧ TypedCalls p xs.toList e xs (Reply xs.toList root) := by
  obtain ⟨d, body, found, code, pos, params, kind⟩ := source.entry
  exact ⟨.initial found code pos params typed,
    .invoke found code pos params kind typed fun _ mem => mem⟩

def SafeOrMissing (p : ImpureProgram) (e : Name) (xs : Array Value) (root : AbiKind)
    (impl : ExternalImpl := rejectExternals) : Prop :=
  Safety.Safe NamedSafety.closed (Reply xs.toList root) (initialState p e xs {}) ∨
    ∃ n s, runProgram (n + 1) impl p e xs = .outOfFuel s ∧
      NamedProgress.Miss (FromInput p xs.toList) s ∧ s.runtime = {}

/-- Every prefix is safe, or one concrete prefix has a missing byte case.
The switch belongs to the program and the tag comes from an input. -/
theorem Entry.classify (source : Entry p e ks root)
    (typed : SemanticValuesAtAbi ks.toList xs.toList) (impl : ExternalImpl := rejectExternals) :
    SafeOrMissing p e xs root impl := by
  obtain ⟨initial, invoke⟩ := source.initial typed
  rcases NamedProgress.Valid.classify (typedValid source.validated source.fragment)
      invoke {} impl with safe | ⟨n, s, seen, miss⟩
  · exact .inl safe
  · exact .inr ⟨n, s, seen, miss, (initial.after source.fragment
      (FirBlueprint.Targets.SourceFuel.exhausted_iff.mp seen)).2⟩

theorem Entry.safe (source : Entry p e ks root)
    (typed : SemanticValuesAtAbi ks.toList xs.toList) (covered : Covered p xs.toList) :
    Safety.Safe NamedSafety.closed (Reply xs.toList root) (initialState p e xs {}) := by
  apply (source.classify typed).resolve_right
  rintro ⟨_, _, _, miss, _⟩
  exact uncovered miss covered

theorem checkedBody {p tags code} (yes : checkBody p tags code = true) : Body p code := by
  cases code <;> simp only [checkBody] at yes <;> try contradiction
  case «return» => exact .ret
  case «let» decl tail =>
    obtain ⟨site, rest⟩ := Bool.and_eq_true _ _ |>.mp yes
    have next := checkedBody rest
    cases eq : decl.value <;> rw [eq, checkSite] at site <;> try contradiction
    case fap name args =>
      split at site
      · contradiction
      next d found =>
        split at site
        next body h =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at site
          exact .call eq site.1 found h site.2 next
        · contradiction
  case cases cs =>
    apply Body.branch
    intro alt mem
    exact checkedBody (Array.all_eq_true'.mp (Bool.and_eq_true_iff.mp yes).2 ⟨alt, Array.mem_toList_iff.mp mem⟩ (by simp))
termination_by sizeOf code
decreasing_by
  all_goals subst code
  all_goals first | exact caseBodySmaller _ _ (Array.mem_toList_iff.mp mem) | simp_wf

theorem checkedScalar {p tags allow} (yes : accepts p tags allow = true) :
    AllScalarSignatures p := by
  intro name d found
  have h := Array.all_eq_true'.mp yes _ (Array.mem_of_find?_eq_some found)
  simp only [Bool.and_eq_true] at h
  constructor
  · intro k ret
    simpa [ret] using h.1.1
  · intro ks params k mem
    have all : ks.all (·.isScalar) = true := by simpa [params] using h.1.2
    exact Array.all_eq_true'.mp all _ (Array.mem_toList_iff.mp mem)

theorem checkedFragment {p tags} (yes : accepts p tags = true) : Fragment p where
  scalar := checkedScalar yes
  closed := by
    intro name d code found val
    have h := Array.all_eq_true'.mp yes _ (Array.mem_of_find?_eq_some found)
    rw [val, Bool.and_eq_true] at h
    exact checkedBody h.2

/-- A check on bodies found by name applies to every subterm the
machine can reach, including continuations saved before a call. -/
theorem Origin.checked {p : ImpureProgram} {tags code allow}
    (bodies : ∀ {name d c}, p.findDecl? name = some d → d.value = .code c →
      checkBody p tags c allow = true)
    (origin : Origin p code) : checkBody p tags code allow = true := by
  induction origin with
  | declaration found body => exact bodies found body
  | join _ ih => simp [checkBody] at ih
  | branch _ mem ih =>
    rw [checkBody, Bool.and_eq_true, Array.all_eq_true'] at ih
    exact ih.2 ⟨_, Array.mem_toList_iff.mp mem⟩ (by simp)
  | @tail rest code _ next ih =>
    cases code <;> simp only [continuation?, Option.some.injEq] at next <;> try contradiction
    all_goals
      subst rest
      simp only [checkBody, Bool.and_eq_true] at ih
      first | contradiction | exact ih.2

theorem checkedOrigin {p tags code allow} (yes : accepts p tags allow = true)
    (origin : Origin p code) : checkBody p tags code allow = true := by
  apply Origin.checked _ origin
  intro name d c found body
  have h := Array.all_eq_true'.mp yes _ (Array.mem_of_find?_eq_some found)
  rw [body, Bool.and_eq_true] at h
  exact h.2

theorem checkedCoverage {p tags xs} (yes : accepts p tags = true)
    (subset : ∀ b, Value.scalar (.uint8 b) ∈ xs → b ∈ tags) :
    Covered p xs := by
  intro cs origin b mem
  have h := checkedOrigin yes origin
  rw [checkBody, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1 b (subset b mem)

/-- No closure application can appear on any path through these bodies.
This discharges the residual validation obligation of production lowering. -/
theorem checkedBodyFlow {p tags code allow} (body : checkBody p tags code allow = true)
    (shapes : ClosureShapes) : closureFlowSafeCode p shapes code = true := by
  cases code <;> simp only [checkBody] at body <;> try contradiction
  case «return» => simp
  case «let» d tail =>
    obtain ⟨site, next⟩ := Bool.and_eq_true_iff.mp body
    rw [closureFlowSafeCode_let]
    cases h : d.value <;> rw [h, checkSite] at site <;> try contradiction
    exact Bool.and_eq_true_iff.mpr ⟨rfl, checkedBodyFlow next _⟩
  case cases cs =>
    rw [closureFlowSafeCode_cases, Array.all_eq_true']
    intro alt mem
    have sub := Array.all_eq_true'.mp (Bool.and_eq_true_iff.mp body).2 ⟨alt, mem⟩ (by simp)
    have h := checkedBodyFlow sub shapes
    cases alt with
    | ctorAlt => exact (closureFlowSafeAlt_ctorAlt ..).trans h
    | default => exact (closureFlowSafeAlt_default ..).trans h
    | alt _ _ _ no => cases no
termination_by sizeOf code
decreasing_by
  all_goals subst code
  all_goals first | exact caseBodySmaller _ _ mem | simp_wf

theorem checkedFlow {p tags allow} (checked : accepts p tags allow = true) :
    closureFlowSafeProgram p = true := by
  apply (closureFlowSafeProgram_iff _).mpr
  intro d mem
  have h := Array.all_eq_true'.mp checked d mem
  cases defn : d.value with
  | extern => rfl
  | code body =>
    rw [defn, Bool.and_eq_true] at h
    exact checkedBodyFlow h.2 []

end Fir.Scalar

import FirBlueprint.Targets.ReturnParameterKinds
import Fir.LeanIR.NamedProgress
import FirBlueprint.Targets.ScalarRouting.Active
import FirBlueprint.Targets.UnifiedCodeOrigin

/-!
# Static safety for routing

The local environment maps each validated scalar slot to a value
drawn from the original input. A single call contract covers every
named body, including recursive ones. At a case, the chosen arm is
well typed or an input byte gives an explicit gap.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace Fir.Scalar

/-- Only scalar values supplied at entry can circulate. The callee's
answer is drawn from the same list even after subsequent nested calls. -/
def Models (pool : List Value) (locals : LocalKinds) (env : Env) : Prop :=
  ∀ {id k}, findLocalKind? locals id = some k →
    k.isScalar = true ∧ ∃ v, lookup env id = some v ∧ SemanticValueAtAbi k v ∧ v ∈ pool

variable {pool : List Value} {locals : LocalKinds} {env : Env}

theorem Models.insert {id : FVarId} {k : AbiKind} {v : Value}
    (ok : Models pool locals env) (scalar : k.isScalar = true)
    (typed : SemanticValueAtAbi k v) (good : v ∈ pool) :
    Models pool (insertLocal locals id k) (bind env id v) := by
  intro q j h
  rw [Fir.Wasm.findLocalKind?_insertLocal] at h
  split at h
  next same =>
    cases h
    exact ⟨scalar, v, by simp [Fir.LeanIR.Impure.bind, Fir.LeanIR.Impure.lookup, same], typed, good⟩
  next diff =>
    obtain ⟨sc, w, read, kind, safe⟩ := ok h
    exact ⟨sc, w, by simp [Fir.LeanIR.Impure.bind, Fir.LeanIR.Impure.lookup, diff, read], kind, safe⟩

private theorem modelsFold {ks : List AbiKind} {vs : List Value}
    (typed : SemanticValuesAtAbi ks vs) :
    ∀ {ps : List (LCNF.Param .impure)} {ls : LocalKinds} {e : Env},
      ps.length = ks.length → (∀ k ∈ ks, k.isScalar = true) →
      (∀ v ∈ vs, v ∈ pool) → Models pool ls e →
      Models pool ((ps.zip ks).foldl (fun m q => insertLocal m q.fst.fvarId q.snd) ls)
        ((ps.zip vs).foldl (fun m q => bind m q.fst.fvarId q.snd) e) := by
  induction typed with
  | nil => intros ps _ _ _ _ _ ok; cases ps <;> exact ok
  | cons head _ ih =>
    intro ps _ _ arity scalars good models
    cases ps with
    | nil => cases arity
    | cons p ps =>
      exact ih (Nat.succ.inj arity) (fun k hk => scalars k (List.mem_cons_of_mem _ hk))
        (fun v hv => good v (List.mem_cons_of_mem _ hv))
        (models.insert (scalars _ List.mem_cons_self) head (good _ List.mem_cons_self))

theorem modelsParams {p : ImpureProgram} {d : LCNF.Decl .impure} {ks : Array AbiKind}
    {xs : Array Value} (params : addSupportedDeclarationParams? p d = some locals)
    (known : declarationParameterKinds? p d = some ks)
    (scalars : ∀ k ∈ ks.toList, k.isScalar = true)
    (typed : SemanticValuesAtAbi ks.toList xs.toList) (good : ∀ v ∈ xs.toList, v ∈ pool) :
    xs.size = d.params.size ∧ ∃ e, bindParams d.params xs = .ok e ∧ Models pool locals e := by
  have arity := declarationParameterKinds?_size_of_some known
  have same := (by simpa using typed.length : ks.size = xs.size).symm.trans arity
  rw [validated_semantic_parameters params known]
  refine ⟨same, _, ?_, modelsFold (ps := d.params.toList) (ls := []) (e := []) typed
    (by simpa using arity.symm) scalars good (fun {_ _} h => by cases h)⟩
  simp [bindParams, same]

theorem Models.operand {a : LCNF.Arg .impure} {k}
    (models : Models pool locals env)
    (read : supportedArgKind? locals a = some k) (scalar : k.isScalar = true) :
    ∃ v, evalArg env a = .ok v ∧ SemanticValueAtAbi k v ∧ v ∈ pool := by
  cases a with
  | erased => cases read; contradiction
  | type _ no => cases no
  | fvar x =>
    obtain ⟨_, v, found, typed, good⟩ := models (id := x) read
    exact ⟨v, by simp [evalArg, found], typed, good⟩

theorem Models.operands {p d params args expected actual norm}
    (models : Models pool locals env)
    (supported : DeclarationArgumentsSupported p locals d params args expected actual norm)
    (scalar : ∀ k ∈ expected, k.isScalar = true) :
    ∃ vs : List Value, args.mapM (evalArg env) = .ok vs ∧
      SemanticValuesAtAbi expected vs ∧ ∀ v ∈ vs, v ∈ pool := by
  induction supported with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | erased _ _ eq _ _ =>
    have := scalar _ List.mem_cons_self
    rw [eq] at this
    contradiction
  | value _ _ read compatible _ ih =>
    have h := scalar _ List.mem_cons_self
    cases scalar_eq h compatible
    obtain ⟨v, head, t, g⟩ := models.operand read h
    obtain ⟨vs, tail, ts, gs⟩ := ih (fun k hk => scalar k (List.mem_cons_of_mem _ hk))
    refine ⟨v :: vs, ?_, .cons t ts, ?_⟩
    · rw [List.mapM_cons, head]
      simp [tail, Bind.bind, Except.bind, pure, Except.pure]
    · simpa using And.intro g gs

theorem Models.eval {p d args ks norm}
    (models : Models pool locals env)
    (known : declarationParameterKinds? p d = some ks)
    (ok : supportedDeclarationArgumentKinds? p locals d args = some norm)
    (scalar : ∀ k ∈ ks.toList, k.isScalar = true) :
    ∃ xs, evalArgs env args = .ok xs ∧ SemanticValuesAtAbi ks.toList xs.toList ∧
      ∀ v ∈ xs.toList, v ∈ pool := by
  obtain ⟨_, _, aligned⟩ := DeclarationArgumentsSupported.ofValidation known ok
  obtain ⟨vs, eq, typed, good⟩ := models.operands aligned scalar
  refine ⟨vs.toArray, ?_, by simpa using typed, by simpa using good⟩
  rw [evalArgs, Array.mapM_eq_mapM_toList, eq]
  rfl

open Fir.LeanIR.Impure.NamedProgress
open FirBlueprint.Targets.UnifiedFragment

/-- Only the interpreter's choice matters. A default arm may supply any
missing tag. This condition is independent of the Wasm validator. -/
def Covered (p : ImpureProgram) (pool : List Value) : Prop :=
  ∀ {cs : LCNF.Cases .impure}, Origin p (.cases cs) →
    ∀ b : UInt8, Value.scalar (.uint8 b) ∈ pool → (chooseAlt b.toNat cs.alts.toList).isSome = true

/-- A failed discriminator still comes from the entry arguments. -/
def FromInput (p : ImpureProgram) (pool : List Value) : Gaps :=
  fun cs b => Origin p (.cases cs) ∧ Value.scalar (.uint8 b) ∈ pool

theorem uncovered {p pool s} (miss : Miss (FromInput p pool) s) : ¬Covered p pool := by
  obtain ⟨cs, b, _, _, missing, origin, member⟩ := miss
  intro all
  have ok := all origin b member
  rw [missing] at ok
  contradiction

def Reply (pool : List Value) (k : AbiKind) (v : Value) : Prop :=
  SemanticValueAtAbi k v ∧ v ∈ pool

/-- One family for all internal declarations, including recursive ones. -/
inductive TypedCalls (p : ImpureProgram) (pool : List Value) : Calls where
  | invoke {name d code ks k xs}
      (found : p.findDecl? name = some d)
      (body : d.value = .code code)
      (positive : 0 < d.params.size)
      (params : declarationParameterKinds? p d = some ks)
      (result : effectiveDeclarationResultKind? d = some k)
      (typed : SemanticValuesAtAbi ks.toList xs.toList)
      (good : ∀ v ∈ xs.toList, v ∈ pool) :
      TypedCalls p pool name xs (Reply pool k)

variable {p : ImpureProgram} {pool : List Value} {k : AbiKind}
  {facts : SupportedCaseFacts} {sharing : SupportedSharingFacts} {ls : LocalKinds} {env : Env}

private theorem callInfo {d : LCNF.LetDecl .impure} {name args callee body}
    (site : d.value = .fap name args)
    (found : p.findDecl? name = some callee)
    (defined : callee.value = .code body)
    (ok : supportedLetDeclKind? p ls d = some k) :
    effectiveDeclarationResultKind? callee = some k ∧
    ∃ ks norm, declarationParameterKinds? p callee = some ks ∧
      supportedDeclarationArgumentKinds? p ls callee args = some norm := by
  cases ty : abiValueKind? d.type with
  | none => simp [supportedLetDeclKind?, ty] at ok
  | some declared =>
    have named : supportedNamedCall p ls declared name args = true := by
      by_contra no
      simp [supportedLetDeclKind?, ty, site, no] at ok
    have result : effectiveDeclarationResultKind? callee = some k := by
      simpa [supportedLetDeclKind?, ty, site, named, found] using ok
    refine ⟨result, ?_⟩
    cases row : supportedDeclarationArgumentKinds? p ls callee args with
    | none => simp [supportedNamedCall, found, defined, result, row] at named
    | some norm =>
      cases params : declarationParameterKinds? p callee with
      | none =>
        unfold supportedDeclarationArgumentKinds? at row
        split at row <;> simp [params] at row
      | some ks => exact ⟨ks, norm, rfl, rfl⟩

private theorem selectArm {cs : LCNF.Cases .impure}
    (checked : supportedCodeWithJoins p [] ls (some k) facts sharing (.cases cs) = true)
    (models : Models pool ls env) :
    (∃ b, lookup env cs.discr = some (.scalar (.uint8 b)) ∧ Value.scalar (.uint8 b) ∈ pool ∧
      chooseAlt b.toNat cs.alts.toList = none) ∨
    ∃ tag alt, alt ∈ cs.alts.toList ∧
      lookup env cs.discr = some (.scalar (.uint8 tag)) ∧
      chooseAlt tag.toNat cs.alts.toList = some alt.getCode ∧
      ∃ f, supportedCodeWithJoins p [] ls (some k) f sharing alt.getCode = true := by
  rw [supportedCodeWithJoins] at checked
  have valid := (Bool.and_eq_true_iff.mp checked).2
  split at valid
  next kind found =>
    obtain ⟨scalar, v, read, typed, good⟩ := models found
    split at valid
    next mode eq =>
      cases typed <;> simp only [supportedCaseDiscriminatorMode?, AbiKind.isScalar, Option.some.injEq] at eq scalar <;>
        try contradiction
      rename_i b
      cases selected : chooseAlt b.toNat cs.alts.toList with
      | none => exact .inl ⟨b, read, good, selected⟩
      | some arm =>
        right
        obtain ⟨alt, mem, rfl⟩ := selectedAlternative selected
        refine ⟨b, alt, mem, read, selected, ?_⟩
        have h := supportedAltWithJoins_of_mem valid mem
        cases alt with
        | ctorAlt => exact ⟨_, (Bool.and_eq_true_iff.mp h).2⟩
        | default => exact ⟨_, h⟩
        | alt _ _ _ no => cases no
    · contradiction
  · contradiction

private theorem checkBlock {code}
    (frag : Fragment p) (scalar : k.isScalar = true)
    (shape : Body p code) (origin : Origin p code)
    (checked : supportedCodeWithJoins p [] ls (some k) facts sharing code = true)
    (models : Models pool ls env) :
    Block (FromInput p pool) (TypedCalls p pool) (Reply pool k) env code := by
  induction shape generalizing ls env facts sharing with
  | @ret x =>
    cases found : findLocalKind? ls x with
    | none => simp [supportedCodeWithJoins, found] at checked
    | some actual =>
      have compat : actual.leanCompatible k = true := by
        simpa [supportedCodeWithJoins, found] using checked
      obtain ⟨_, v, read, typed, good⟩ := models found
      cases scalar_eq scalar compat
      exact .ret read ⟨typed, good⟩
  | branch _ ih =>
    rcases selectArm checked models with ⟨b, read, good, none⟩ | ⟨_, alt, mem, read, chosen, _, ok⟩
    · exact .missing read none ⟨origin, good⟩
    · exact .branch read chosen (ih alt mem (.branch origin mem) ok models)
  | @call decl tail name args d body site positive found defined arity _ ih =>
    rw [supportedCodeWithJoins] at checked
    split at checked
    next kind ok =>
      obtain ⟨res, _, _, params, valid⟩ := callInfo site found defined ok
      obtain ⟨xs, eval, typed, good⟩ :=
        models.eval params valid ((frag.scalar found).2 _ params)
      have pos := positiveArity positive arity
      refine .call site eval (.invoke found defined pos params res typed good) ?_
      intro v reply
      exact ih (.tail origin rfl) checked (models.insert ((frag.scalar found).1 _ res) reply.1 reply.2)
    · contradiction

/-- Validation supplies local typing and argument checks. Each uncovered
case is tracked through the same call contract. -/
theorem typedValid (supported : p.decls.all (supportedDecl p) = true) (frag : Fragment p) :
    Valid p (TypedCalls p pool) (FromInput p pool) := by
  intro name xs post request
  cases request with
  | @invoke _ d code ks result _ found defined pos params res typed good =>
    have checked := Array.all_eq_true'.mp supported _ (Array.mem_of_find?_eq_some found)
    simp only [supportedDecl, Bool.and_eq_true, defined, res] at checked
    cases h : addSupportedDeclarationParams? p d with
    | none => simp [h] at checked
    | some ls =>
      have valid : supportedCode p ls (some result) code = true := by
        simpa [h] using checked.2.2
      obtain ⟨arity, env, bound, models⟩ := modelsParams h params ((frag.scalar found).2 _ params) typed good
      exact ⟨d, code, env, found, defined, arity.symm ▸ pos, arity, bound,
        checkBlock frag ((frag.scalar found).1 _ res)
          (frag.closed found defined) (.declaration found defined) valid models⟩

end Fir.Scalar

import FirBlueprint.Targets.OriginNamedCall

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Fir.Wasm

/-- A syntactic occurrence of a partial application, including code
inside joins and case alternatives. -/
inductive PapSite (fn : Name) : LCNF.Code .impure → Prop where
  /-- The current binding partially applies the function. -/
  | here {decl : LCNF.LetDecl .impure} {args k} (atSite : decl.value = .pap fn args) :
      PapSite fn (.let decl k)
  /-- Look in the continuation after a binding. -/
  | letTail {decl k} : PapSite fn k → PapSite fn (.let decl k)
  /-- Look in the stored join body. -/
  | joinBody {decl : LCNF.FunDecl .impure} {k} : PapSite fn decl.value → PapSite fn (.jp decl k)
  /-- Look in the continuation that can jump to the join. -/
  | joinTail {decl k} : PapSite fn k → PapSite fn (.jp decl k)
  /-- Look in any case alternative. -/
  | branch {cs : LCNF.Cases .impure} {a} :
      a ∈ cs.alts → PapSite fn a.getCode → PapSite fn (.cases cs)
  /-- Descend through an object write. -/
  | oset {x i y k} : PapSite fn k → PapSite fn (.oset x i y k)
  /-- Descend through a word write. -/
  | uset {x i y k} : PapSite fn k → PapSite fn (.uset x i y k)
  /-- Descend through a scalar write. -/
  | sset {x i offset y ty k} : PapSite fn k → PapSite fn (.sset x i offset y ty k)
  /-- Descend through a tag update. -/
  | setTag {x tag k} : PapSite fn k → PapSite fn (.setTag x tag k)
  /-- Descend through an increment. -/
  | inc {x n b p k} : PapSite fn k → PapSite fn (.inc x n b p k)
  /-- Descend through a decrement. -/
  | dec {x n b p f k} : PapSite fn k → PapSite fn (.dec x n b p f k)
  /-- Descend through a deletion. -/
  | del {x k} : PapSite fn k → PapSite fn (.del x k)

variable {p : ImpureProgram} {filter : Option (Array Name)}

/-- With no pruning, the complete declaration row is available. -/
def originNames (p : ImpureProgram) (filter : Option (Array Name)) : Array Name :=
  filter.getD (p.decls.map fun d => d.name)

/-- A filter must include the syntactic PAP targets. The unfiltered
compiler has no such side condition. -/
def PapCoverage (p : ImpureProgram) (filter : Option (Array Name)) : Prop :=
  ∀ decl ∈ p.decls, ∀ code, decl.value = .code code →
    ∀ fn, PapSite fn code → filter.elim True (fun ns => ns.contains fn = true)

theorem supportedPap_found {locals : LocalKinds} {decl : LCNF.LetDecl .impure}
    {kind : AbiKind} {fn : Name} {args : Array (LCNF.Arg .impure)}
    (supported : supportedLetDeclKind? p locals decl = some kind)
    (pap : decl.value = .pap fn args) :
    ∃ target, p.findDecl? fn = some target := by
  cases h : p.findDecl? fn with
  | some d => exact ⟨d, rfl⟩
  | none =>
    unfold supportedLetDeclKind? at supported
    cases t : abiValueKind? decl.type <;>
      simp [pap, t, Bind.bind, Option.bind, supportedPartialApply, h] at supported

private theorem selectedPap {locals : LocalKinds} {decl : LCNF.LetDecl .impure}
    {kind : AbiKind} {fn : Name} {args : Array (LCNF.Arg .impure)}
    (supported : supportedLetDeclKind? p locals decl = some kind)
    (pap : decl.value = .pap fn args)
    (covered : filter.elim True (fun ns => ns.contains fn = true)) :
    (originNames p filter).contains fn = true := by
  cases filter with
  | some names => exact covered
  | none =>
    obtain ⟨target, found⟩ := supportedPap_found supported pap
    have mem : target ∈ p.decls := Array.mem_of_find?_eq_some found
    have eq : target.name = fn := beq_iff_eq.mp
      (Array.find?_some (p := fun d : LCNF.Decl .impure => d.name == fn) found)
    simp only [originNames, Option.getD, Array.contains_iff_mem, Array.mem_map]
    exact ⟨target, mem, eq⟩

/-- Validation checks named-call arity at every let. It suffices to
cover PAP names syntactically, even in nested joins and alternatives. -/
theorem supportedCode_origin
    {joins : JoinPoints} {locals : LocalKinds} {expected : Option AbiKind}
    {facts : SupportedCaseFacts} {sharing : SupportedSharingFacts}
    {code : LCNF.Code .impure}
    (supported : supportedCodeWithJoins p joins locals expected facts sharing code = true)
    (covered : ∀ fn, PapSite fn code → filter.elim True (fun ns => ns.contains fn = true)) :
    CodeOrigin p (originNames p filter) code := by
  cases code with
  | «let» decl k =>
    rw [supportedCodeWithJoins] at supported
    split at supported
    · rename_i kind accepted
      rw [CodeOrigin]
      exact ⟨supportedLet_origin accepted fun fn _ eq =>
          selectedPap accepted eq (covered fn (.here eq)),
        supportedCode_origin supported fun fn h => covered fn (.letTail h)⟩
    · contradiction
  | «fun» _ _ h => nomatch h
  | jp decl k =>
    simp only [supportedCodeWithJoins] at supported
    split at supported
    · simp only [Bool.and_eq_true] at supported
      rw [CodeOrigin]
      exact ⟨supportedCode_origin supported.1.2 fun fn h => covered fn (.joinBody h),
        supportedCode_origin supported.2 fun fn h => covered fn (.joinTail h)⟩
    · contradiction
  | cases cs =>
    simp only [supportedCodeWithJoins, Bool.and_eq_true] at supported
    have rows := supported.2
    split at rows
    · split at rows
      · rw [supportedAltsWithJoins_eq_all, List.all_eq_true] at rows
        rw [CodeOrigin]
        intro alt mem
        have h := rows alt (Array.mem_def.mp mem)
        cases alt with
        | alt _ _ _ impossible => nomatch impossible
        | ctorAlt info body =>
          rw [supportedAltWithJoins, Bool.and_eq_true] at h
          rw [AltOrigin]
          exact supportedCode_origin h.2 fun fn occ => covered fn (.branch mem occ)
        | default body =>
          rw [supportedAltWithJoins] at h
          rw [AltOrigin]
          exact supportedCode_origin h fun fn occ => covered fn (.branch mem occ)
      · contradiction
    · contradiction
  | jmp | «return» | unreach => rw [CodeOrigin]; trivial
  | oset =>
    rw [CodeOrigin]
    rw [supportedCodeWithJoins] at supported
    split at supported <;> try contradiction
    exact supportedCode_origin (Bool.and_eq_true_iff.mp supported).2 fun fn h => covered fn (.oset h)
  | uset =>
    rw [CodeOrigin]
    rw [supportedCodeWithJoins] at supported
    exact supportedCode_origin (Bool.and_eq_true_iff.mp supported).2 fun fn h => covered fn (.uset h)
  | sset =>
    rw [CodeOrigin]
    rw [supportedCodeWithJoins] at supported
    split at supported <;> try contradiction
    exact supportedCode_origin (Bool.and_eq_true_iff.mp supported).2 fun fn h => covered fn (.sset h)
  | setTag =>
    rw [CodeOrigin]
    rw [supportedCodeWithJoins] at supported
    exact supportedCode_origin (Bool.and_eq_true_iff.mp supported).2 fun fn h => covered fn (.setTag h)
  | inc =>
    rw [CodeOrigin]
    rw [supportedCodeWithJoins] at supported
    split at supported <;> try contradiction
    · exact supportedCode_origin supported fun fn h => covered fn (.inc h)
    · exact supportedCode_origin (Bool.and_eq_true_iff.mp supported).2 fun fn h => covered fn (.inc h)
  | dec =>
    rw [CodeOrigin]
    rw [supportedCodeWithJoins] at supported
    split at supported <;> try contradiction
    · exact supportedCode_origin supported fun fn h => covered fn (.dec h)
    · exact supportedCode_origin (Bool.and_eq_true_iff.mp supported).2 fun fn h => covered fn (.dec h)
  | del =>
    rw [CodeOrigin]
    rw [supportedCodeWithJoins] at supported
    exact supportedCode_origin (Bool.and_eq_true_iff.mp supported).2 fun fn h => covered fn (.del h)
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals subst code; try subst alt
  all_goals simp <;> try omega
  · cases decl
    simp [LCNF.FunDecl.value]
    omega
  all_goals
    have smaller := Array.sizeOf_lt_of_mem mem
    cases cs
    simp [LCNF.Cases.alts] at smaller ⊢
    omega

/-- Origin only inspects the supported bodies and PAP sites. In particular
it does not require the whole-program closure flow check. -/
theorem programOrigin_of_supportedDecls
    (accepted : p.decls.all (supportedDecl p) = true)
    (covered : PapCoverage p filter) :
    ProgramOrigin p (originNames p filter) := by
  intro fn decl code found body
  have mem : decl ∈ p.decls := Array.mem_of_find?_eq_some found
  have ok := Array.all_eq_true'.mp accepted decl mem
  simp only [supportedDecl, body, Bool.and_eq_true] at ok
  have h := ok.2.2
  cases params : addSupportedDeclarationParams? p decl with
  | none => simp [params] at h
  | some locals =>
    simp only [params, supportedCode] at h
    exact supportedCode_origin h (covered decl mem code body)

/-- The original whole-program criterion supplies the declaration checks. -/
theorem programOrigin_of_coverage
    (accepted : WasmSupported p)
    (covered : PapCoverage p filter) :
    ProgramOrigin p (originNames p filter) := by
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at accepted
  exact programOrigin_of_supportedDecls accepted.1.1 covered

/-- Keeping the whole declaration array needs no PAP scan. -/
theorem programOrigin_unfiltered (accepted : WasmSupported p) :
    ProgramOrigin p (originNames p none) :=
  programOrigin_of_coverage accepted fun _ _ _ _ _ _ => trivial

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

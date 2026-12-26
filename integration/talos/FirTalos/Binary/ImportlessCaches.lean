import FirTalos.Binary.TailStable
import Fir.Compiler.CacheArity
import FirTalos.HostedDirectCallContract

/-!
# No lazy cache slots in an import-free lowering

The source checker allows at most one default alternative, in last
position. Therefore compilation visits every alternative inspected
by cache discovery. A nullary named call would introduce a cacheSet
operation, which cannot be resolved without an import.
-/

set_option autoImplicit false
namespace FirTalos.Linker

open Lean (Name FVarId)
open Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Compiler.Contract Fir.Compiler.Coverage
open FirTalos.Renaming FirTalos.Correctness FirTalos.HostedSteps
open private NoNullaryCall NoNullaryCallAlt collectCode_notMem
  codeLet_parts codeJp_parts
  codeOset_tail codeUset_tail codeSset_tail codeSetTag_tail codeDel_tail
  codeInc_tail codeDec_tail
  from Fir.Compiler.CacheArity
open private check_cases_normalized_and_alts normalized_default_tail normalized_cons_ctor
  from FirTalos.HostedDirectCallContract

private theorem no_runtime_op {m : Mod} (valid : validateModule m = .ok ())
    (bare : m.imports = #[]) {f : Fn} (mem : f ∈ m.functions) : operations f.body = [] := by
  have ok := Fir.Wasm.validateFunction_ok_of_validateModule m f valid (by simpa using mem)
  obtain ⟨_, _, _, checked, _⟩ := validateFunction_facts ok
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro op atOp
  obtain ⟨t, called, eq⟩ := List.mem_filterMap.mp atOp
  obtain ⟨_, sig⟩ := checked_calls checked t called
  obtain ⟨_, idx⟩ := resolved_of_signature ((checkIndex_signature m t).symm.trans sig)
  obtain ⟨_, _, name, _⟩ := defined_target idx (by simp [bare])
  rw [name] at eq
  cases eq

private theorem nonempty_args {ctx : Context} {d : LCNF.LetDecl .impure} {p : List Ins}
    (made : compileLetValue ctx d = .ok p) (pure : operations p = [])
    (n : Name) (args : Array Spec.Arg) (call : d.value = .fap n args) : args.size ≠ 0 := by
  intro empty
  have nil := Array.eq_empty_of_size_eq_zero empty
  subst args
  unfold compileLetValue at made
  obtain ⟨_, _, made⟩ := ok_bind made
  rw [call] at made
  dsimp only at made
  split at made
  case h_2 => cases made
  next target found =>
    split at made
    · split at made
      case h_2 => cases made
      split at made
      case h_2 => cases made
      cases made
      simp [operations, callees] at pure
    · next notEmpty =>
      obtain ⟨_, compiled, _⟩ := ok_bind made
      unfold compileDeclarationArguments at compiled
      split at compiled
      · cases compiled
      · next same =>
        simp at same
        simp [Array.isEmpty, same] at notEmpty

private theorem alternatives_covered
    {compile : Spec.Code → CompileM (List Ins)} {g : Spec.Check.Context}
    {mode : CaseDiscriminatorMode} {x : FVarId} {alts : List (LCNF.Alt .impure)}
    {fb out : List Ins}
    (normal : Spec.Check.normalized g alts = true)
    (fallback : compileCaseFallbackWithM compile alts = some (.ok fb))
    (made : compileCaseChainWithM compile mode x alts fb = some (.ok out))
    (pure : operations out = []) :
    ∀ alt ∈ alts, ∃ q, compile alt.getCode = some (.ok q) ∧ operations q = [] := by
  induction alts generalizing out with
  | nil => simp
  | cons a alts ih =>
    rw [compileCaseChainWithM.eq_def] at made
    cases a with
    | alt _ _ _ h => contradiction
    | default b =>
      cases normalized_default_tail normal
      dsimp only at made
      rw [compileCaseChainWithM.eq_def] at made
      cases made
      intro alt mem
      cases List.mem_singleton.mp mem
      exact ⟨fb, fallback, pure⟩
    | ctorAlt info b =>
      dsimp only at made
      split at made
      · obtain ⟨a, first, made⟩ := core_bind made
        obtain ⟨t, rest, made⟩ := core_bind made
        cases made
        rw [operations_append, List.append_eq_nil_iff] at pure
        have both : operations a = [] ∧ operations t = [] := by
          have last := pure.2
          unfold caseTagEq at last
          split at last <;> simpa [operations, callees, List.filterMap_append] using last
        intro alt mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨a, first, both.1⟩
        · exact ih (normalized_cons_ctor normal) fallback rest both.2 alt tail
      · cases made

private theorem no_nullary (name : Name) (c : Spec.Code) {g : Spec.Check.Context}
    {ctx : Context} {q : List Ins} (checked : Spec.Check.code g c = .ok ())
    (made : compileCodeCore ctx c = some (.ok q)) (pure : operations q = []) :
    NoNullaryCall name c := by
  rw [compileCodeCore.eq_def] at made
  cases c with
  | «let» d k =>
    obtain ⟨_, _, _, ok⟩ := codeLet_parts checked
    obtain ⟨_, value, made⟩ := core_bind made
    obtain ⟨_, tail, made⟩ := core_bind made
    cases made
    rw [operations_append, List.append_eq_nil_iff, operations_append, List.append_eq_nil_iff] at pure
    refine NoNullaryCall.letCode ?_ (no_nullary name k ok tail pure.2)
    cases v : d.value <;> try trivial
    exact Or.inr (nonempty_args (lifted value) pure.1.1 _ _ v)
  | «fun» _ _ h => contradiction
  | jp d k =>
    obtain ⟨_, _, _, body, _, cont⟩ := codeJp_parts checked
    obtain ⟨es, entry, made⟩ := core_bind made
    obtain ⟨_, fn, made⟩ := core_bind made
    cases made
    have both := (List.append_eq_nil_iff.mp ((operations_append _ _).symm.trans pure))
    have e : operations es = [] := by simpa [operations, callees] using both.1
    have := fun_sizeOf d k
    refine NoNullaryCall.jpCode ?_ (no_nullary name k cont entry e)
    rcases body with ok | ⟨_, _, ok⟩ <;> exact no_nullary name d.value ok fn both.2
  | cases cs =>
    obtain ⟨norm, alts⟩ := check_cases_normalized_and_alts checked
    obtain ⟨_, fb, chain⟩ := core_bind made
    apply NoNullaryCall.casesCode
    intro a mem
    have inside := Array.mem_toList_iff.mpr mem
    obtain ⟨_, ok⟩ := alts a inside
    obtain ⟨_, compiled, valid⟩ := alternatives_covered norm fb chain pure a inside
    have lt := alt_sizeOf inside
    cases a with
    | alt _ _ _ h => contradiction
    | default b =>
      have size : sizeOf b < sizeOf (LCNF.Code.cases cs) := Nat.lt_trans (by simp_wf) lt
      exact NoNullaryCallAlt.defaultCode (no_nullary name b ok compiled valid)
    | ctorAlt i b =>
      have size : sizeOf b < sizeOf (LCNF.Code.cases cs) := Nat.lt_trans (by simp_wf) lt
      exact NoNullaryCallAlt.ctorAltCode (no_nullary name b ok compiled valid)
  | jmp _ _ => exact NoNullaryCall.jmpCode
  | «return» _ => exact NoNullaryCall.returnCode
  | unreach => exact NoNullaryCall.unreachCode
  | oset _ _ _ k | uset _ _ _ k | sset _ _ _ _ _ k =>
    obtain ⟨_, _, made⟩ := core_bind made
    obtain ⟨_, _, made⟩ := core_bind made
    obtain ⟨_, tail, made⟩ := core_bind made
    cases made
    rw [operations_append, List.append_eq_nil_iff] at pure
    constructor
    refine no_nullary (g := g) name k ?_ tail pure.2
    first | exact codeOset_tail checked | exact codeUset_tail checked | exact codeSset_tail checked
  | setTag _ _ k | del _ k =>
    obtain ⟨_, _, made⟩ := core_bind made
    obtain ⟨_, tail, made⟩ := core_bind made
    cases made
    rw [operations_append, List.append_eq_nil_iff] at pure
    constructor
    refine no_nullary (g := g) name k ?_ tail pure.2
    first | exact codeSetTag_tail checked | exact codeDel_tail checked
  | inc _ _ _ _ k | dec _ _ _ _ _ k =>
    obtain ⟨_, tail, made⟩ := core_bind made
    have rest : Spec.Check.code g k = .ok () := by
      first | exact codeInc_tail checked | exact codeDec_tail checked
    constructor
    refine no_nullary name k rest tail ?_
    dsimp only at made
    split at made
    · cases made; exact pure
    · obtain ⟨_, _, made⟩ := core_bind made
      cases made
      rw [operations_append, List.append_eq_nil_iff] at pure
      exact pure.2
termination_by sizeOf c
decreasing_by
  all_goals subst c
  all_goals first | assumption | decreasing_tactic

private theorem declaration_no_nullary (name : Name)
    {prog : ImpureProgram} {ctx : Spec.Check.Context} {c : Spec.Code}
    {d : Spec.Decl} {m : Mod} {r : Option Fn}
    (valid : validateModule m = .ok ()) (bare : m.imports = #[])
    (code : d.value = .code c) (checked : Spec.Check.code ctx c = .ok ())
    (made : lowerDeclWithClosureCandidates prog (cachedDeclarationNames prog) none d = .ok r)
    (mem : ∀ f, r = some f → f ∈ m.functions) : NoNullaryCall name c := by
  unfold lowerDeclWithClosureCandidates at made
  rw [code] at made
  dsimp only at made
  obtain ⟨_, _, made⟩ := ok_bind made
  obtain ⟨_, _, made⟩ := ok_bind made
  obtain ⟨_, _, made⟩ := ok_bind made
  obtain ⟨_, body, made⟩ := ok_bind made
  refine no_nullary name c checked (finishCompileResult_eq_ok_iff.mp body) ?_
  split at made
  · cases made; exact no_runtime_op valid bare (mem _ rfl)
  · split at made
    · cases made; exact no_runtime_op valid bare (mem _ rfl)
    · cases made

/-- Every discovered lazy slot needs a runtime import. This uses the
source check also for declarations not reachable from the public entry. -/
theorem no_slots_of_lower {mod : Spec.Module} {m : Mod}
    (checked : Spec.checkModule .bits32 mod = true)
    (lower : Fir.Wasm.lower mod.program = .ok m)
    (valid : validateModule m = .ok ()) (bare : m.imports = #[]) :
    cachedDeclarationNames mod.program = #[] := by
  obtain ⟨_, _, declared, functions, _⟩ := lower_tables lower
  have rows := (collected_array declared).2
  have absent (name : Name) : name ∉ cachedDeclarationNames mod.program := by
    unfold cachedDeclarationNames
    apply Array.foldl_induction (motive := fun _ names => name ∉ names)
    · simp
    · intro i names fresh
      let d := mod.program.decls[i]
      have mem : d ∈ mod.program.decls := Array.getElem_mem _
      obtain ⟨_, ctx, _, _, body⟩ := (Spec.checkModule_sound checked).typed.declarations d mem
      cases value : d.value with
      | extern => simpa [d, value] using fresh
      | code c =>
        obtain ⟨r, made, inside⟩ := rows d mem
        have inside : ∀ f, r = some f → f ∈ m.functions := fun f h => by
          rw [functions]; exact Array.mem_append_left _ (inside f h)
        have ok : Spec.Check.code ctx c = .ok () := by simpa [value] using body
        have safe := declaration_no_nullary name valid bare value ok made inside
        simpa [d, value] using collectCode_notMem name names c safe fresh
  by_contra ne
  obtain ⟨name, mem⟩ := Array.exists_mem_of_ne_empty _ ne
  exact absent name mem

theorem no_slots_of_compilation {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (ok : compileBinaryArtifact mod.program entries = .ok art) (bare : art.source.imports = #[]) :
    art.source.initializers = #[] := by
  have source := compileBinaryArtifact_source ok
  obtain ⟨raw, lower, valid⟩ := (lowerWithTailCalls_success_iff mod.program).mp ⟨_, source⟩
  have out := Except.ok.inj (source.symm.trans (lowerWithTailCalls_eq_of_valid lower valid))
  obtain ⟨_, slots, _⟩ := lower_success_field_equations lower
  rw [out] at bare ⊢
  exact slots.trans (no_slots_of_lower (accepted_start accepted).1 lower valid bare)

end FirTalos.Linker

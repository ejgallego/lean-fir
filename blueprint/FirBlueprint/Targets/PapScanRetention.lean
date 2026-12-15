import FirBlueprint.Targets.PapTargets
import FirBlueprint.Targets.OriginCoverage
import Fir.Wasm.WellFormed

/-! Retention of syntactic PAP targets in filtered closure-candidate arrays.
For any `WasmSupported` program, every syntactic PAP target (including inside
`.jp` join bodies and `.cases` alternatives) resolves to a declaration in
`p.decls`. Under `PapCoverage p (some names)`, every such target declaration
and its name are retained in `p.decls.filter (fun d => names.contains d.name)`. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem findDecl?_mem_and_name
    {p : ImpureProgram} {fn : Name} {target : LCNF.Decl .impure}
    (found : p.findDecl? fn = some target) :
    target ∈ p.decls ∧ target.name = fn := by
  refine ⟨Array.mem_of_find?_eq_some found, ?_⟩
  exact beq_iff_eq.mp
    (Array.find?_some (p := fun d : LCNF.Decl .impure => d.name == fn) found)

/-- Every syntactic PAP target inside a `supportedCodeWithJoins`-accepted
code tree resolves to a declaration in `p.decls` with matching name,
including targets inside `.jp` join bodies and `.cases` alternatives. -/
theorem supportedCodeWithJoins_papSite_found
    {p : ImpureProgram} {joins : JoinPoints} {locals : LocalKinds}
    {expected : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {code : LCNF.Code .impure} {fn : Name}
    (supported : supportedCodeWithJoins p joins locals expected facts sharing code = true)
    (site : PapSite fn code) :
    ∃ target, p.findDecl? fn = some target ∧ target ∈ p.decls ∧ target.name = fn := by
  induction site generalizing joins locals expected facts sharing with
  | here atSite =>
    rw [supportedCodeWithJoins] at supported
    split at supported
    · rename_i kind accepted
      obtain ⟨target, found⟩ := supportedPap_found accepted atSite
      have ⟨mem, eq⟩ := findDecl?_mem_and_name found
      exact ⟨target, found, mem, eq⟩
    · contradiction
  | letTail _ ih =>
    rw [supportedCodeWithJoins] at supported
    split at supported
    · exact ih supported
    · contradiction
  | joinBody _ ih =>
    simp only [supportedCodeWithJoins] at supported
    split at supported
    · simp only [Bool.and_eq_true] at supported
      exact ih supported.1.2
    · contradiction
  | joinTail _ ih =>
    simp only [supportedCodeWithJoins] at supported
    split at supported
    · simp only [Bool.and_eq_true] at supported
      exact ih supported.2
    · contradiction
  | @branch cs alt mem _ ih =>
    simp only [supportedCodeWithJoins, Bool.and_eq_true] at supported
    have rows := supported.2
    split at rows
    · split at rows
      · rw [supportedAltsWithJoins_eq_all, List.all_eq_true] at rows
        have h := rows alt (Array.mem_def.mp mem)
        cases alt with
        | alt _ _ _ impossible => nomatch impossible
        | ctorAlt info body =>
          rw [supportedAltWithJoins, Bool.and_eq_true] at h
          exact ih h.2
        | default body =>
          rw [supportedAltWithJoins] at h
          exact ih h
      · contradiction
    · contradiction
  | oset _ ih =>
    rw [supportedCodeWithJoins] at supported
    split at supported <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp supported).2
  | uset _ ih =>
    rw [supportedCodeWithJoins] at supported
    exact ih (Bool.and_eq_true_iff.mp supported).2
  | sset _ ih =>
    rw [supportedCodeWithJoins] at supported
    split at supported <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp supported).2
  | setTag _ ih =>
    rw [supportedCodeWithJoins] at supported
    exact ih (Bool.and_eq_true_iff.mp supported).2
  | inc _ ih =>
    rw [supportedCodeWithJoins] at supported
    split at supported <;> try contradiction
    · exact ih supported
    · exact ih (Bool.and_eq_true_iff.mp supported).2
  | dec _ ih =>
    rw [supportedCodeWithJoins] at supported
    split at supported <;> try contradiction
    · exact ih supported
    · exact ih (Bool.and_eq_true_iff.mp supported).2
  | del _ ih =>
    rw [supportedCodeWithJoins] at supported
    exact ih (Bool.and_eq_true_iff.mp supported).2

/-- Every declaration referenced as a syntactic PAP target anywhere in a
`WasmSupported` program is found by name in `p.decls`. -/
theorem wasmSupported_papSite_found
    {p : ImpureProgram} {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {fn : Name}
    (accepted : WasmSupported p)
    (mem : decl ∈ p.decls)
    (body : decl.value = .code code)
    (site : PapSite fn code) :
    ∃ target, p.findDecl? fn = some target ∧ target ∈ p.decls ∧ target.name = fn := by
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true, Array.all_eq_true'] at accepted
  have ok := accepted.1.1 decl mem
  simp only [supportedDecl, body, Bool.and_eq_true] at ok
  have h := ok.2.2
  cases params : addSupportedDeclarationParams? p decl with
  | none => simp [params] at h
  | some locals =>
    simp only [params, supportedCode] at h
    exact supportedCodeWithJoins_papSite_found h site

/-- If a syntactic PAP target resolves to `target`, then `PapCoverage p (some names)`
retains `target` in `p.decls.filter (fun d => names.contains d.name)`. -/
theorem papSite_target_mem_filteredDecls
    {p : ImpureProgram} {names : Array Name}
    {decl target : LCNF.Decl .impure} {code : LCNF.Code .impure} {fn : Name}
    (covered : PapCoverage p (some names))
    (mem : decl ∈ p.decls)
    (body : decl.value = .code code)
    (site : PapSite fn code)
    (found : p.findDecl? fn = some target) :
    target ∈ p.decls.filter (fun d => names.contains d.name) := by
  have ⟨targetMem, targetName⟩ := findDecl?_mem_and_name found
  have hContains : names.contains fn = true := covered decl mem code body fn site
  rw [Array.mem_filter]
  exact ⟨targetMem, targetName ▸ hContains⟩

/-- Under `WasmSupported p` and `PapCoverage p (some names)`, every syntactic
PAP target resolves to a declaration retained in the filtered candidate array
`p.decls.filter (fun d => names.contains d.name)`. -/
theorem papSite_retained_in_filteredDecls
    {p : ImpureProgram} {names : Array Name}
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {fn : Name}
    (accepted : WasmSupported p)
    (covered : PapCoverage p (some names))
    (mem : decl ∈ p.decls)
    (body : decl.value = .code code)
    (site : PapSite fn code) :
    ∃ target,
      p.findDecl? fn = some target ∧
      target ∈ p.decls.filter (fun d => names.contains d.name) ∧
      target.name = fn := by
  obtain ⟨target, found, _, targetName⟩ :=
    wasmSupported_papSite_found accepted mem body site
  exact ⟨target, found,
    papSite_target_mem_filteredDecls covered mem body site found, targetName⟩

/-- Under `WasmSupported p` and `PapCoverage p (some names)`, every syntactic
PAP target name occurs in the filtered declaration array's names. -/
theorem papSite_name_mem_filteredDeclNames
    {p : ImpureProgram} {names : Array Name}
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {fn : Name}
    (accepted : WasmSupported p)
    (covered : PapCoverage p (some names))
    (mem : decl ∈ p.decls)
    (body : decl.value = .code code)
    (site : PapSite fn code) :
    fn ∈ (p.decls.filter (fun d => names.contains d.name)).map (fun d => d.name) := by
  obtain ⟨target, _, targetMem, targetName⟩ :=
    papSite_retained_in_filteredDecls accepted covered mem body site
  rw [Array.mem_map]
  exact ⟨target, targetMem, targetName⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

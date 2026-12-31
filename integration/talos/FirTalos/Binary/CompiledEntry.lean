import FirTalos.Binary.HelperExports

/-!
# Entries of a compiled binary have a body

The compiler refuses a primitive as an entry. Lowering exports the functions
that it makes, one for each declaration with a body, and the linker adds
helpers only. The binary name of a source declaration is never a helper name.
-/

set_option autoImplicit false

namespace FirTalos.Binary.CompiledEntry

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open HelperExports

/-! ## A source name is never a helper name -/

private theorem split_length (s sep : String) (b i j : String.Pos.Raw) (r : List String) :
    r.length + 1 ≤ (String.splitOnAux s sep b i j r).length := by
  fun_induction String.splitOnAux s sep b i j r with
  | case1 b i _ r _ =>
    change _ ≤ (List.reverse (String.Pos.Raw.extract s b i :: r)).length
    simp
  | case2 _ _ _ _ _ _ _ _ _ ih => exact Nat.le_of_succ_le ih
  | case3 _ _ _ _ _ _ _ _ _ ih => exact ih
  | case4 _ _ _ _ _ _ ih => exact ih

/-- When a text has one part, the part starts with the first character of the text. -/
private theorem split_first {s sep p : String} {c : Char} {cs : List Char}
    (text : s.toList = c :: cs) (i j : String.Pos.Raw)
    (one : String.splitOnAux s sep 0 i j [] = [p]) : ∃ rest, p.toList = c :: rest := by
  generalize hb : (0 : String.Pos.Raw) = b at one
  generalize hr : ([] : List String) = r at one
  fun_induction String.splitOnAux s sep b i j r with
  | case1 b i j r last =>
    subst hb hr
    have one : [String.Pos.Raw.extract s 0 i] = [p] := one
    cases one
    have size : 0 < s.utf8ByteSize := by
      rcases Nat.eq_zero_or_pos s.utf8ByteSize with zero | pos
      · rw [String.utf8ByteSize_eq_zero_iff.mp zero] at text; simp at text
      · exact pos
    have past : 0 < i.byteIdx := by
      simp only [String.Pos.Raw.atEnd, ge_iff_le, decide_eq_true_eq] at last
      exact Nat.lt_of_lt_of_le size last
    have start : (0 : String.Pos.Raw) ≠ i := by rintro rfl; exact absurd past (by simp)
    refine ⟨String.Pos.Raw.extract.go₂ cs ((0 : String.Pos.Raw) + c) i, ?_⟩
    unfold String.Pos.Raw.extract
    dsimp only
    rw [ite_eq_right (by simpa using Nat.pos_iff_ne_zero.mp past), String.toList_ofList, text]
    simp only [String.Pos.Raw.extract.go₁, ite_true, String.Pos.Raw.extract.go₂,
      ite_eq_right start]
  | case2 b i j r _ _ i' j' _ ih =>
    subst hr
    have := split_length s sep i' i' 0 [String.Pos.Raw.extract s b (i'.unoffsetBy j')]
    rw [one] at this
    simp at this
  | case3 _ _ _ _ _ _ _ _ _ ih => exact ih hb hr one
  | case4 _ _ _ _ _ _ ih => exact ih hb hr one

open private readOrdinary escapedName from Fir.Wasm.Symbol

open private Name.escape Name.toStringWithSep.maybeEscape Name.needsNoEscape
  from Init.Data.ToString.Name in
/-- A name of one component that reads back prints without quotes. -/
private theorem ordinary_simple {s : String} (f : Char) (tail : List Char)
    (text : s.toList = f :: tail) (letter : f ≠ '«')
    (reads : readOrdinary (Name.str .anonymous s).toString = .str .anonymous s) :
    (Name.str .anonymous s).toString = s := by
  have prints : (Name.str .anonymous s).toString = s ∨
      (Name.str .anonymous s).toString = Name.escape s := by
    unfold Name.toString Name.toStringWithToken
    simp only [Name.toStringWithSep, Name.toStringWithSep.maybeEscape]
    split
    · unfold Name.escapePart
      split
      · split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · exact .inr rfl
      · exact .inr rfl
    · exact .inl rfl
  refine prints.resolve_right fun quoted => ?_
  rw [quoted] at reads
  unfold readOrdinary String.splitOn at reads
  rw [ite_eq_right (by decide)] at reads
  generalize parts : String.splitOnAux (Name.escape s) "." 0 0 0 [] = ps at reads
  have single : ps = [s] := by
    rcases List.eq_nil_or_concat ps with rfl | ⟨before, last, rfl⟩
    · cases reads
    · rw [List.concat_eq_append, List.foldl_append] at reads
      simp only [List.foldl_cons, List.foldl_nil] at reads
      split at reads
      · cases reads
      · injection reads with parent eq
        subst eq
        rcases List.eq_nil_or_concat before with rfl | ⟨b, l, rfl⟩
        · rfl
        · rw [List.concat_eq_append, List.foldl_append] at parent
          simp only [List.foldl_cons, List.foldl_nil] at parent
          split at parent <;> cases parent
  subst single
  obtain ⟨rest, first⟩ := split_first (c := '«') (cs := s.toList ++ ['»'])
    (by simp [Name.escape, Lean.idBeginEscape, Lean.idEndEscape, String.toList_append]) 0 0 parts
  rw [text] at first
  injection first with eq
  exact letter eq

/-- The binary name of a source definition is not a helper name. -/
theorem binaryName_not_helper (n : Name) : ¬Helper (Fir.Wasm.Symbol.binaryName n) := by
  rintro ⟨s, eq, tail, pre⟩
  have text : s.toList = 'f' :: ('i' :: 'r' :: '_' :: tail) := by rw [← pre]; rfl
  unfold Fir.Wasm.Symbol.binaryName at eq
  split at eq
  · next plain =>
    subst eq
    simp only [Fir.Wasm.Symbol.binaryPlain, Fir.Wasm.Symbol.ordinary, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true'] at plain
    have prints := ordinary_simple 'f' _ text (by decide) plain.1.1.1.1
    have bad := plain.1.2
    rw [prints, String.startsWith_string_eq_false_iff] at bad
    exact bad ⟨tail, pre⟩
  · unfold escapedName at eq
    injection eq with parent
    cases parent

/-! ## Requested entries have a body -/

section
open private boundOk from FirTalos.HostedAdapterCoverage
open CompiledAbi (mapError_ok output_same requested_of_resolved entry_type)
open private lower_success_has_code_row
  sourceEntryAbi_of_lowerDecl_success from FirTalos.HostedBackend
open private installPanic_facts from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic)

theorem panic_exports {m out : Fir.Wasm.Module} (ok : installPanic m = .ok out) :
    out.exports = m.exports :=
  (installPanic_facts ok).1

/-- Installing the panic report exports one helper. -/
theorem install_grown {config : ResidentPanicReport.Config} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor}
    (ok : ResidentPanicReport.installFunctions config m = .ok (out, d)) :
    Grown m.exports out.exports := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  all_goals
    cases ok
    obtain ⟨rfl, _⟩ := output_same (by assumption)
    rw [← panic_exports (by assumption)]
    refine .push ?_
    helper

/-- Every requested entry of a compiled binary is a declaration that lowering made
a function of. -/
theorem entry_lowered {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {bytes : ByteArray} {lowered : Fir.Wasm.Module}
    (lowering : Fir.Compiler.Contract.lowerWithTailCalls program = .ok lowered)
    (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes)
    {entry : Name} (requested : entry ∈ entries) :
    ∃ d ∈ program.decls, d.name = entry ∧ ∃ f ∈ lowered.functions, f.name = entry := by
  obtain ⟨raw, rawOk, _, sameExports, _, _, functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowering
  have names : ∀ n ∈ lowered.exports.toList, ∃ d ∈ program.decls, d.name = n ∧
      ∃ f ∈ lowered.functions, f.name = n := by
    intro n mem
    rw [sameExports, Array.mem_toList_iff] at mem
    obtain ⟨d, inProgram, named, f, inside, row⟩ :=
      Fir.Compiler.Coverage.lower_success_export_source rawOk mem
    refine ⟨d, inProgram, named, _, by rw [functions]; exact Array.mem_map_of_mem inside, ?_⟩
    rw [(Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape f).1,
      (Fir.Compiler.Coverage.lowerDecl_success_name row).1, named]
  obtain ⟨art, hArt, rfl⟩ := Fir.Compiler.Contract.compileBinary_eq_ok_iff.mp success
  unfold Fir.Compiler.Contract.compileBinaryArtifact at hArt
  rw [lowering] at hArt
  obtain ⟨_, eq, hArt⟩ := boundOk hArt
  cases eq
  dsimp only at hArt
  obtain ⟨⟨linked, d⟩, link, _⟩ := boundOk hArt
  replace link := mapError_ok link
  unfold ResidentPanicReport.link at link
  obtain ⟨⟨installed, d'⟩, install, link⟩ := boundOk link
  dsimp only at link
  obtain ⟨out, link, _⟩ := boundOk link
  have wanted := linkModule_available
    (exports := (entries.map Fir.Wasm.Symbol.binaryName ++
      ResidentLinker.allocatorExports).push ResidentPanicReport.resetName) rfl rfl
    (mapError_ok link) (Fir.Wasm.Symbol.binaryName entry)
    (Array.mem_push.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_map_of_mem requested)))))
  have wanted := wanted.resolve_right (binaryName_not_helper entry)
  have wanted := (install_grown install _ wanted).resolve_right (binaryName_not_helper entry)
  have wanted := Array.mem_toList_iff.mpr wanted
  rw [BinaryNames.prepare_exports lowered fun n mem => by
    obtain ⟨_, _, _, f, inside, rfl⟩ := names n mem
    exact List.mem_map_of_mem (Array.mem_toList_iff.mpr inside)] at wanted
  obtain ⟨n, member, same⟩ := List.mem_map.mp wanted
  have same : n = entry := Fir.Wasm.Symbol.binaryName_inj (congrArg Name.toString same)
  exact same ▸ names n member

/-- Every requested entry of a compiled binary is a declaration with a body.
The compiler refuses a primitive as an entry. -/
theorem entry_defined {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {bytes : ByteArray} (success : Fir.Compiler.Contract.compileBinary program entries = .ok bytes)
    {entry : Name} (requested : entry ∈ entries) :
    ∃ d ∈ program.decls, d.name = entry ∧ ∃ code, d.value = .code code := by
  cases lowering : Fir.Compiler.Contract.lowerWithTailCalls program with
  | error e =>
    obtain ⟨art, hArt, _⟩ := Fir.Compiler.Contract.compileBinary_eq_ok_iff.mp success
    unfold Fir.Compiler.Contract.compileBinaryArtifact at hArt
    rw [lowering] at hArt
    cases hArt
  | ok lowered =>
    obtain ⟨d, inProgram, named, f, member, fName⟩ := entry_lowered lowering success requested
    obtain ⟨raw, rawOk, _, _, _, _, functions⟩ :=
      Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowering
    rw [functions] at member
    obtain ⟨g, inRaw, rfl⟩ := Array.mem_map.mp member
    have name := (Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape g).1
    obtain ⟨d, inProgram, same, row⟩ := Fir.Compiler.Coverage.lower_success_function_of_name rawOk
      inRaw inProgram (name.symm.trans (fName.trans named.symm))
    obtain ⟨_, code, value⟩ := Fir.Compiler.Coverage.lowerDecl_success_name row
    exact ⟨d, inProgram, same.trans named, code, value⟩

/-- `TargetModel.abi` for binaries: the export of an entry has the type of its
declaration. -/
theorem binary_abi {module : Fir.LeanIR.Spec.Module} {entries : Array Name} {entry : Name}
    (artifact : Fir.Compiler.CompiledArtifact (Fir.Compiler.Contract.binaryBackend
      CompiledDecode.typedExportLookup) module.program entries entry)
    (checked : Fir.LeanIR.Spec.checkModule .bits32 module) :
    FirTalos.HostedAbiMatches artifact.abi module entry := by
  have success : Fir.Compiler.Contract.compileBinary module.program entries =
      .ok artifact.artifact.bytes :=
    (CompilerImports.binaryBackend_compile_ok_decomp CompiledDecode.typedExportLookup
      artifact.compiled).2
  have requested := requested_of_resolved success artifact.exported
  obtain ⟨d, member, named, code, isCode⟩ := entry_defined success requested
  cases lowering : Fir.Compiler.Contract.lowerWithTailCalls module.program with
  | error e =>
    obtain ⟨art, hArt, _⟩ := Fir.Compiler.Contract.compileBinary_eq_ok_iff.mp success
    unfold Fir.Compiler.Contract.compileBinaryArtifact at hArt
    rw [lowering] at hArt
    cases hArt
  | ok lowered =>
    obtain ⟨raw, rawOk, _, _, _, _, functions⟩ :=
      Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowering
    obtain ⟨f, row⟩ := lower_success_has_code_row rawOk member isCode
    have source := sourceEntryAbi_of_lowerDecl_success checked member named isCode row
    have inRaw : f ∈ raw.functions :=
      Fir.Compiler.Coverage.lower_success_emitted_function_member rawOk member row
    obtain ⟨name, params, results, _⟩ := Fir.Compiler.Coverage.tailCall_rewrite_preserves_shape f
    obtain ⟨_, _, _, _, fName, _⟩ :=
      Fir.Compiler.Coverage.lowerDecl_code_success_signature isCode row
    have isEntry := name.trans (fName.trans named)
    obtain ⟨i, found⟩ := entry_type lowering success
      (f := (TailCall.rewriteFunction f).1)
      (by rw [functions]; exact Array.mem_map_of_mem inRaw) (isEntry ▸ requested)
    rw [isEntry] at found
    have eq := congrArg Prod.snd (Option.some.inj (artifact.exported.symm.trans found))
    refine source.trans (congrArg some ?_)
    refine Eq.trans ?_ eq.symm
    simp only [FirTalos.symbolicFunctionAbi, params, results]

end
end FirTalos.Binary.CompiledEntry

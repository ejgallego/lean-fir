import Fir.Compiler.LinkCoverage.ExtUSize

/-!
# Coverage of Nat.shiftRight and Nat.log2

The shift step branches on two import checks. Its filtered rules, optional
functions and two export updates agree with the shared installation proof.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.LinkCoverage Internal

namespace NatShiftCoverage
open ExtNames (plainExtName)
open ResidentNatShift (declaration helperName log2Declaration log2HelperName expectedSignature?
  function log2Function callSiteRewrites)

def table : InlineFamily.Table where
  step := .natShiftAvailable
  declarations := #[declaration, log2Declaration]
  helpers := #[helperName, log2HelperName]
  expected := expectedSignature?
  added := InlineFamily.Table.selectFunctions #[function, log2Function]

theorem checks : table.Checked := by
  unfold InlineFamily.Table.Checked
  decide +kernel

set_option maxHeartbeats 800000 in
theorem providers : ∀ ds, ds.toList.Sublist table.declarations.toList → table.Providers ds :=
  InlineFamily.Table.independent table #[function, log2Function] rfl
    (by apply Array.ext'; rw [Array.toList_map, Array.toList_map]; rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def choices (s l : Bool) : Array Name :=
  (if s then #[declaration] else #[]) ++ (if l then #[log2Declaration] else #[])

private def rename (s l : Bool) (n : Name) : Name :=
  if s && n == declaration then helperName else if l && n == log2Declaration then log2HelperName else n

private def keep (s l : Bool) (i : Fir.Wasm.Import) :=
  (!s || i.declaration? != some declaration) && (!l || i.declaration? != some log2Declaration)

private theorem active (m : Fir.Wasm.Module) :
    table.active m = choices (FlatCoverage.hits m declaration) (FlatCoverage.hits m log2Declaration) := by
  apply Array.ext'
  change (#[declaration, log2Declaration].filter (FlatCoverage.hits m)).toList = _
  rw [Array.toList_filter]
  change [declaration, log2Declaration].filter (FlatCoverage.hits m) = _
  cases hs : FlatCoverage.hits m declaration <;> cases hl : FlatCoverage.hits m log2Declaration <;>
    simp [hs, hl, choices]

private theorem rename_eq (s l : Bool) :
    InlineFamily.rename (choices s l) plainExtName = rename s l := by
  funext n
  by_cases a : n = declaration
  · subst n
    cases s <;> cases l <;>
      simp [InlineFamily.rename, choices, rename, declaration, log2Declaration, helperName, plainExtName] <;> rfl
  by_cases b : n = log2Declaration
  · subst n
    cases s <;> cases l <;>
      simp [InlineFamily.rename, choices, rename, declaration, log2Declaration, log2HelperName, plainExtName] <;> rfl
  cases s <;> cases l <;> simp [InlineFamily.rename, choices, rename, a, b]

private theorem keep_eq (s l : Bool) :
    (fun i : Fir.Wasm.Import => match i.declaration? with
      | some n => !(choices s l).contains n | none => true) = keep s l := by
  funext i
  cases he : i.declaration? <;> cases s <;> cases l <;>
    apply Bool.eq_iff_iff.mpr <;> simp [keep, he, choices, bne_iff_ne]

private theorem selected_eq (s l : Bool) :
    SiteTable.selected table.step (choices s l) = if s then callSiteRewrites else #[] := by
  apply Array.ext'
  change (callSiteRewrites.filter (ArrayCoverage.active _)).toList = _
  rw [Array.toList_filter]
  change [callSiteRewrites[0]!].filter (ArrayCoverage.active _) = _
  have act : ArrayCoverage.active (choices s l) callSiteRewrites[0]! = s := by
    change (choices s l).contains declaration = s
    cases s <;> cases l <;> decide +kernel
  cases s <;> rw [List.filter_cons, act] <;> rfl

private def supplied (fs : Array Function) (s l : Bool) : Array Function :=
  let fs := if s then fs.push function else fs
  if l then fs.push log2Function else fs

private def exported (exps : Array Name) (s l : Bool) : Array Name :=
  let exps := if s then Fir.Wasm.addUnique exps helperName else exps
  if l then Fir.Wasm.addUnique exps log2HelperName else exps

private theorem added (fs : Array Function) (s l : Bool) :
    fs ++ table.added (choices s l) = supplied fs s l := by
  have eq : table.added (choices s l) =
      (if s then #[function] else #[]) ++ (if l then #[log2Function] else #[]) := by
    apply Array.ext'
    change (#[function, log2Function].filter _).toList = _
    rw [Array.toList_filter]
    change [function, log2Function].filter
      (fun f => ((choices s l).map plainExtName).contains f.name) = _
    have a : ((choices s l).map plainExtName).contains function.name = s := by
      cases s <;> cases l <;> decide +kernel
    have b : ((choices s l).map plainExtName).contains log2Function.name = l := by
      cases s <;> cases l <;> decide +kernel
    cases s <;> cases l <;> simp only [List.filter_cons, a, b, Bool.false_eq_true, ↓reduceIte] <;> rfl
  rw [eq, ← Array.append_assoc]
  cases s <;> cases l <;> simp [supplied, Array.append_singleton]

private theorem exports (es : Array Name) (s l : Bool) :
    ((choices s l).map plainExtName).foldl Fir.Wasm.addUnique es = exported es s l := by
  rw [← Array.foldl_toList, Array.toList_map]
  cases s <;> cases l <;> rfl

private theorem result (m : Fir.Wasm.Module) (callers : Array Function) (s l : Bool) :
    table.output m (choices s l) (callers.map (InlineFamily.replace (choices s l) plainExtName)) =
      let linked := callers.map fun f =>
        { f with body := f.body.map (Instruction.mapCalls (rename s l) (fun _ => none)) }
      { m with imports := m.imports.filter (keep s l), functions := supplied linked s l,
               exports := exported m.exports s l, runtimeOperations := collectRuntimeOps (supplied linked s l) } := by
  unfold InlineFamily.Table.output
  rw [← keep_eq, added, exports]
  unfold InlineFamily.replace
  rw [rename_eq]
  rfl

private def numeric (s l : Bool) : Array Name :=
  (if s then #[ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName, ResidentBigNumeric.naturalLowName,
      ResidentBigNumeric.naturalHighName, ResidentBigNumeric.allocateName] else #[]) ++
  (if l then #[ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalCountName, ResidentBigNumeric.naturalLowName,
      ResidentBigNumeric.naturalHighName] else #[]) ++ #[ResidentNumeric.makeNaturalName]

private def reserved (s l : Bool) : Array Name :=
  (if s then #[helperName] else #[]) ++ (if l then #[log2HelperName] else #[])

private theorem installedNumeric {m : Fir.Wasm.Module} {ds : Array Name}
    (h : table.Inputs m ds) (s l : Bool) (n : Name) (hn : n ∈ (numeric s l).toList) :
    m.functions.any (·.name == n) = true := by
  have sub : ∀ n ∈ (numeric s l).toList, n ∈
      [ResidentBigNumeric.validateNaturalName, ResidentBigNumeric.naturalCountName,
       ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName,
       ResidentBigNumeric.allocateName, ResidentNumeric.makeNaturalName] := by
    intro x hx
    cases s <;> cases l <;> simp [numeric] at hx ⊢ <;> grind
  have hh := sub n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h.big _ (by decide +kernel) | exact h.numeric _ (by decide +kernel)

private theorem freeNames (s l : Bool) (n : Name) (hn : n ∈ (reserved s l).toList) :
    n ∈ table.helpers.toList := by
  change n ∈ [helperName, log2HelperName]
  cases s <;> cases l <;> simp [reserved] at hn ⊢ <;> grind

private theorem validInputs {m : Fir.Wasm.Module} {ds : Array Name}
    (h : table.Inputs m ds) (d : Name) (hd : d ∈ ds.toList) :
    ((m.imports.filter (·.declaration? == some d)).size == 1) = true ∧
    (expectedSignature? d == some (m.imports.filter (·.declaration? == some d))[0]!.signature) = true := by
  obtain ⟨i, hi, he⟩ := h.imports d hd
  change expectedSignature? d = _ at he
  rw [hi, he]
  exact ⟨by simp, by rw [getElem!_pos #[i] 0 (by simp)]; exact signature_beq_refl _⟩

set_option maxHeartbeats 600000 in
private theorem perform (m : Fir.Wasm.Module) (ds : Array Name) (callers : Array Function)
    (h : table.Inputs m ds)
    (run : ResidentCallSite.rewriteModuleFunctions (SiteTable.selected table.step ds) m = .ok callers)
    (changeNone : ds = #[] → callers.map (InlineFamily.replace ds plainExtName) = m.functions)
    (col : collectRuntimeOps m.functions = m.runtimeOperations) :
    ResidentNatShift.internalizeAvailable m false =
      .ok (table.output m ds (callers.map (InlineFamily.replace ds plainExtName))) := by
  generalize hs : FlatCoverage.hits m declaration = s
  generalize hl : FlatCoverage.hits m log2Declaration = l
  have pick : ds = choices s l := by rw [h.present, active, hs, hl]
  have noMem : (m.memory == some ResidentRuntime.residentMemory) = true := by
    rw [h.memory]; decide +kernel
  unfold FlatCoverage.hits at hs hl
  unfold ResidentNatShift.internalizeAvailable
  simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
    noMem, hs, hl]
  cases none : (!s && !l) with
  | true =>
    have notNeeded : ds = #[] := by
      rw [pick]; cases s <;> cases l <;> first | rfl | contradiction
    rw [changeNone notNeeded, notNeeded, InlineFamily.Table.output_empty table m _ col]
    · rfl
    · simpa [choices, supplied] using (added #[] false false)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    erw [forIn_array_unit_ok (numeric s l) _ (fun n hn => by
      simp only [installedNumeric h s l n hn, ↓reduceIte]; rfl)]
    dsimp only [Bind.bind, Except.bind]
    erw [forIn_array_unit_ok (reserved s l) _ (fun n hn => by
      obtain ⟨a, b, c⟩ := h.free n (freeNames s l n hn)
      simp only [a, b, c, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl)]
    dsimp only [Bind.bind, Except.bind]
    rw [pick, selected_eq] at run
    rw [pick, result]
    cases s <;> cases l
    · contradiction
    · obtain ⟨a, b⟩ := validInputs h log2Declaration (by rw [pick]; decide +kernel)
      simp only [Bool.false_eq_true, ↓reduceIte, a, b, Except.mapError]
      erw [run]; rfl
    · obtain ⟨a, b⟩ := validInputs h declaration (by rw [pick]; decide +kernel)
      simp only [Bool.false_eq_true, ↓reduceIte, a, b, Except.mapError]
      erw [run]; rfl
    · obtain ⟨a, b⟩ := validInputs h declaration (by rw [pick]; decide +kernel)
      obtain ⟨c, d⟩ := validInputs h log2Declaration (by rw [pick]; decide +kernel)
      simp only [↓reduceIte, a, b, c, d, Except.mapError]
      erw [run]; rfl

theorem verified : table.Verified where
  checks := checks
  providers := providers
  run := by
    intro m ds callers h run changeNone col
    change rlApplyStep false .natShiftAvailable m = _
    unfold rlApplyStep rlTransform
    dsimp only
    erw [perform m ds callers h run changeNone col]
    rfl

def shifts : SuiteCatalog :=
  InlineFamily.Table.catalog verified (by decide +kernel)

def withShifts : SuiteCatalog :=
  SuiteCatalog.join USizeCoverage.withUSize shifts (by decide +kernel)

end NatShiftCoverage
end Fir.Compiler.LinkCoverageGeneral

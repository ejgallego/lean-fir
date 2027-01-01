import Fir.Compiler.LinkCoverage.ExtArray
import Fir.Compiler.LinkCoverage.ExtFloat
import Fir.Compiler.LinkCoverage.ExtString

/-!
# Composition of resident external families

The linker selects a family per step. A catalog lists the declarations of
the installed families and bounds the helper names they can introduce.
Disjoint catalogs can be combined without enumerating pairs of steps
again in each new proof. The platform step augments the combined catalog
of fixed-width, ByteArray, String, Float, and Array helpers.

For straight-line direct calls, the lowerer's successful return already
implies the core-linking premise. The mixed example uses the resulting
binary coverage theorem with the complete catalog above.
-/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean Lean.Compiler
open Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage
open Internal

structure SuiteCatalog where
  suite : ExtFamilySuite
  steps : List ResidentLinker.Step
  declarations : List Name
  helpers : List Name
  coversStep : ∀ s f, suite.familyFor s = some f → s ∈ steps
  coversDecl : ∀ d, d ∈ declarations ↔ suite.ownsDecl d = true
  coversHelper : ∀ n, suite.ownsHelper n = true → n ∈ helpers

namespace SuiteCatalog

private def apart {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.all fun x => !(ys.contains x)

private theorem separate {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (h : apart xs ys = true) {x : α} (hx : x ∈ xs) (hy : x ∈ ys) : False := by
  have n := List.all_eq_true.mp h x hx
  simp [hy] at n

def independent (a b : SuiteCatalog) : Bool :=
  apart a.steps b.steps && apart a.declarations b.declarations &&
    apart a.declarations b.helpers && apart b.declarations a.helpers

def compatible (a b : SuiteCatalog) : Bool :=
  independent a b && apart a.helpers b.helpers

private def CompatibleHelpers (a b : SuiteCatalog) : Prop :=
  ∀ s t f g, s ∈ plan2AllExtSteps → t ∈ plan2AllExtSteps → s ≠ t →
    a.suite.familyFor s = some f → b.suite.familyFor t = some g →
    ∀ n, f.ownsHelper n = true → g.ownsHelper n = true → StringOverlap s t n

private def lookup (a b : SuiteCatalog) (s : ResidentLinker.Step) : Option OutOfLineExternalFamily :=
  match a.suite.familyFor s with
  | some f => some f
  | none => b.suite.familyFor s

private theorem lookup_iff {a b : SuiteCatalog} (ok : independent a b = true)
    (s : ResidentLinker.Step) (f : OutOfLineExternalFamily) :
    lookup a b s = some f ↔ a.suite.familyFor s = some f ∨ b.suite.familyFor s = some f := by
  unfold lookup
  cases h : a.suite.familyFor s with
  | none => simp
  | some g =>
    have no : b.suite.familyFor s ≠ some f := by
      intro hb
      simp only [independent, Bool.and_eq_true] at ok
      exact separate ok.1.1.1 (a.coversStep s g h) (b.coversStep s f hb)
    simp [no]

private theorem declared (a : SuiteCatalog) {s f} (hs : s ∈ plan2AllExtSteps)
    (hf : a.suite.familyFor s = some f) {n : Name} (hn : f.ownsDecl n = true) :
    n ∈ a.declarations :=
  (a.coversDecl n).mpr ((a.suite.ownsDecl_iff n).mpr ⟨s, hs, f, hf, hn⟩)

private theorem helper (a : SuiteCatalog) {s f} (hs : s ∈ plan2AllExtSteps)
    (hf : a.suite.familyFor s = some f) {n : Name} (hn : f.ownsHelper n = true) :
    n ∈ a.helpers :=
  a.coversHelper n ((a.suite.ownsHelper_iff n).mpr ⟨s, hs, f, hf, hn⟩)

private def combine (a b : SuiteCatalog) (ok : independent a b = true)
    (cross : CompatibleHelpers a b) : ExtFamilySuite where
  familyFor := lookup a b
  stepMatches := by
    intro s f hf
    rcases (lookup_iff ok s f).mp hf with h | h
    · exact a.suite.stepMatches s f h
    · exact b.suite.stepMatches s f h
  disjDecls := by
    intro s t f g hs ht st hf hg d hd
    have both := lookup_iff ok
    simp only [independent, Bool.and_eq_true] at ok
    rcases (both s f).mp hf with h | h <;> rcases (both t g).mp hg with k | k
    · exact a.suite.disjDecls s t f g hs ht st h k d hd
    · exact Bool.eq_false_iff.mpr fun e => separate ok.1.1.2 (a.declared hs h hd) (b.declared ht k e)
    · exact Bool.eq_false_iff.mpr fun e => separate ok.1.1.2 (a.declared ht k e) (b.declared hs h hd)
    · exact b.suite.disjDecls s t f g hs ht st h k d hd
  disjHelpers := by
    intro s t f g hs ht st hf hg d hd
    have both := lookup_iff ok
    rcases (both s f).mp hf with h | h <;> rcases (both t g).mp hg with k | k
    · exact a.suite.disjHelpers s t f g hs ht st h k d hd
    · cases e : g.ownsHelper d with
      | false => exact .inl rfl
      | true => exact .inr (cross s t f g hs ht st h k d hd e)
    · cases e : g.ownsHelper d with
      | false => exact .inl rfl
      | true =>
        obtain ⟨ht', hs', share⟩ := cross t s g f ht hs (Ne.symm st) k h d e hd
        exact .inr ⟨hs', ht', share⟩
    · exact b.suite.disjHelpers s t f g hs ht st h k d hd
  declsDisjHelpers := by
    intro s t f g hs ht hf hg d hd
    have both := lookup_iff ok
    simp only [independent, Bool.and_eq_true] at ok
    rcases (both s f).mp hf with h | h <;> rcases (both t g).mp hg with k | k
    · exact a.suite.declsDisjHelpers s t f g hs ht h k d hd
    · exact Bool.eq_false_iff.mpr fun e => separate ok.1.2 (a.declared hs h hd) (b.helper ht k e)
    · exact Bool.eq_false_iff.mpr fun e => separate ok.2 (b.declared hs h hd) (a.helper ht k e)
    · exact b.suite.declsDisjHelpers s t f g hs ht h k d hd
  declClean := by
    intro s f hs hf d hd
    rcases (lookup_iff ok s f).mp hf with h | h
    · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,unused,sites⟩ := a.suite.declClean s f hs h d hd
      refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,sites⟩
      intro t ht hn
      apply unused t ht
      cases ha : a.suite.familyFor t with
      | none => rfl
      | some g => rw [(lookup_iff ok t g).mpr (.inl ha)] at hn; cases hn
    · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,unused,sites⟩ := b.suite.declClean s f hs h d hd
      refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,sites⟩
      intro t ht hn
      apply unused t ht
      cases hb : b.suite.familyFor t with
      | none => rfl
      | some g => rw [(lookup_iff ok t g).mpr (.inr hb)] at hn; cases hn

private def joinCore (a b : SuiteCatalog) (ok : independent a b = true)
    (cross : CompatibleHelpers a b) : SuiteCatalog where
  suite := combine a b ok cross
  steps := a.steps ++ b.steps
  declarations := a.declarations ++ b.declarations
  helpers := a.helpers ++ b.helpers
  coversStep := by
    intro s f h
    rcases (lookup_iff ok s f).mp h with ha | hb
    · exact List.mem_append_left _ (a.coversStep _ _ ha)
    · exact List.mem_append_right _ (b.coversStep _ _ hb)
  coversDecl := by
    intro d
    rw [List.mem_append, a.coversDecl, b.coversDecl, ExtFamilySuite.ownsDecl_iff,
      ExtFamilySuite.ownsDecl_iff, ExtFamilySuite.ownsDecl_iff]
    constructor
    · rintro (⟨s, hs, f, hf, hd⟩ | ⟨s, hs, f, hf, hd⟩)
      · exact ⟨s, hs, f, (lookup_iff ok s f).mpr (.inl hf), hd⟩
      · exact ⟨s, hs, f, (lookup_iff ok s f).mpr (.inr hf), hd⟩
    · rintro ⟨s, hs, f, hf, hd⟩
      rcases (lookup_iff ok s f).mp hf with h | h
      · exact .inl ⟨s, hs, f, h, hd⟩
      · exact .inr ⟨s, hs, f, h, hd⟩
  coversHelper := by
    intro n h
    obtain ⟨s, hs, f, hf, hn⟩ := (ExtFamilySuite.ownsHelper_iff _ _).mp h
    rcases (lookup_iff ok s f).mp hf with h | h
    · exact List.mem_append_left _ (a.helper hs h hn)
    · exact List.mem_append_right _ (b.helper hs h hn)

/-- The default composition checks disjointness of all names. -/
def join (a b : SuiteCatalog) (ok : compatible a b = true) : SuiteCatalog := by
  rw [compatible, Bool.and_eq_true] at ok
  apply joinCore a b ok.1
  intro s t f g hs ht _ h k n hf hg
  exact (separate ok.2 (a.helper hs h hf) (b.helper ht k hg)).elim

/-- Only names from the original String slot may overlap an incoming
Hash or Name catalog. A consumer which inherited a name from that slot
already has to satisfy the same overlap condition. -/
def sharesStrings (a b : SuiteCatalog) : Bool :=
  independent a b &&
    (b.steps.all fun s => s == .hashAvailable || s == .nameAvailable) &&
    (a.helpers.all fun n => !b.helpers.contains n || StringCoverage.strPlainHelperNames.contains n)

def joinShared (a b : SuiteCatalog)
    (strings : a.suite.familyFor .stringOperationsAvailable = some StringCoverage.stringFamily)
    (ok : sharesStrings a b = true) : SuiteCatalog := by
  simp only [sharesStrings, Bool.and_eq_true] at ok
  apply joinCore a b ok.1.1
  intro s t f g hs ht _ h k n hf hg
  have ht' : StringSlot t := by
    have m := List.all_eq_true.mp ok.1.2 t (b.coversStep t g k)
    simp only [Bool.or_eq_true, beq_iff_eq] at m
    exact .inr m
  have hn : ResidentString.helperNames.contains n = true := by
    have m := List.all_eq_true.mp ok.2 n (a.helper hs h hf)
    have mem : b.helpers.contains n = true := by simp [b.helper ht k hg]
    rw [mem, Bool.not_true, Bool.false_or, ← StringCoverage.str_helperNames_eq_plain] at m
    exact m
  refine ⟨?_, ht', hn⟩
  by_cases eq : s = .stringOperationsAvailable
  · exact .inl eq
  have disj := a.suite.disjHelpers s _ f _ hs (by decide +kernel) eq h strings n hf
  exact (disj.resolve_left (fun no => Bool.noConfusion (no.symm.trans hn))).1

def single (suite : ExtFamilySuite) (step : ResidentLinker.Step) (f : OutOfLineExternalFamily)
    (ds hs : Array Name) (active : step ∈ plan2AllExtSteps)
    (slot : suite.familyFor step = some f)
    (only : ∀ t g, suite.familyFor t = some g → t = step ∧ g = f)
    (owns : ∀ d, f.ownsDecl d = ds.contains d)
    (aux : ∀ n, f.ownsHelper n = hs.contains n) : SuiteCatalog where
  suite := suite
  steps := [step]
  declarations := ds.toList
  helpers := hs.toList
  coversStep := fun t g h => List.mem_singleton.mpr (only t g h).1
  coversDecl := by
    intro d
    rw [suite.ownsDecl_iff, Array.mem_toList_iff, ← Array.contains_iff_mem, ← owns]
    constructor
    · exact fun h => ⟨step, active, f, slot, h⟩
    · rintro ⟨s, _, g, hg, hd⟩
      rw [(only _ _ hg).2] at hd
      exact hd
  coversHelper := by
    intro n h
    obtain ⟨s, _, g, hg, hn⟩ := (suite.ownsHelper_iff _).mp h
    rw [(only _ _ hg).2, aux] at hn
    exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hn)

open FloatCoverage ArrayCoverage StringCoverage

def floats : SuiteCatalog :=
  single floatSuite .floatAvailable floatFamily ResidentFloat.externalDeclarations
    floatPlainHelperNames (by decide +kernel) rfl
    (by intro s f h; cases s <;> simp [floatSuite] at h; exact ⟨rfl, h.symm⟩)
    (fun _ => rfl) (by intro n; rw [← flt_helperNames_eq_plain]; rfl)

def arrays : SuiteCatalog :=
  single arraySuite .arraysTrustedAvailable arrayFamily ResidentArray.availableExternalDeclarations
    arrPlainHelperNames (by decide +kernel) rfl
    (by intro s f h; cases s <;> simp [arraySuite] at h; exact ⟨rfl, h.symm⟩)
    (fun _ => rfl) (by intro n; rw [← arr_helperNames_eq_plain]; rfl)

private theorem strings_lookup (s : ResidentLinker.Step) (f : OutOfLineExternalFamily)
    (h : stringSuite.familyFor s = some f) :
    (s = .fixedWidthAvailable ∧ f = fixedWidthFamily) ∨
    (s = .byteArraysTrustedAvailable ∧ f = byteArrayFamily) ∨
    (s = .stringOperationsAvailable ∧ f = stringFamily) := by
  cases s <;> simp [stringSuite] at h <;> subst h <;> simp

def strings : SuiteCatalog where
  suite := stringSuite
  steps := [.fixedWidthAvailable, .byteArraysTrustedAvailable, .stringOperationsAvailable]
  declarations := ResidentFixedWidth.externalDeclarations.toList ++
    ResidentByteArray.externalDeclarations.toList ++ ResidentString.availableExternalDeclarations.toList
  helpers := fwPlainHelperNames.toList ++ baPlainHelperNames.toList ++ strPlainHelperNames.toList
  coversStep := by
    intro s f hf
    rcases strings_lookup s f hf with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  coversDecl := by
    intro d
    rw [List.mem_append, List.mem_append, stringSuite.ownsDecl_iff]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨.fixedWidthAvailable, by decide +kernel, fixedWidthFamily, rfl,
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h)⟩
      · exact ⟨.byteArraysTrustedAvailable, by decide +kernel, byteArrayFamily, rfl,
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h)⟩
      · exact ⟨.stringOperationsAvailable, by decide +kernel, stringFamily, rfl,
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp h)⟩
    · rintro ⟨s, _, f, hf, hd⟩
      rcases strings_lookup s f hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .inl (.inl (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd)))
      · exact .inl (.inr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd)))
      · exact .inr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))
  coversHelper := by
    intro n h
    rw [List.mem_append, List.mem_append, ← fw_helperNames_eq_plain, ← ba_helperNames_eq_plain,
      ← str_helperNames_eq_plain]
    obtain ⟨s, _, f, hf, hn⟩ := (stringSuite.ownsHelper_iff _).mp h
    rcases strings_lookup s f hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .inl (.inl (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hn)))
    · exact .inl (.inr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hn)))
    · exact .inr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hn))

def containers : SuiteCatalog := join strings arrays (by decide +kernel)

def withFloat : SuiteCatalog := join containers floats (by decide +kernel)

end SuiteCatalog

namespace FlatCoverage

/-- Selection by actual imports. Every selected declaration has its sole
provider in the external suffix, because runtime imports have no declaration. -/
def hits (m : Fir.Wasm.Module) (d : Name) : Bool := m.imports.any (·.declaration? == some d)

theorem hits_iff {m : Fir.Wasm.Module} {rem : Array Fir.Wasm.Import}
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem) (d : Name) :
    hits m d = true ↔ ∃ imp ∈ rem.toList, imp.declaration? = some d := by
  unfold hits
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp h
    have hn := beq_iff_eq.mp he
    have hm := Array.getElem_mem_toList hi
    generalize m.imports[i] = imp at hn hm
    rw [imps, Array.toList_append, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨k, hk, ha⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hm)
      rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at ha
      rw [← ha] at hn
      simp [runtimeImport, Import.declaration?] at hn
    · exact ⟨imp, hm, hn⟩
  · rintro ⟨imp, hi, he⟩
    have hm : imp ∈ m.imports := by rw [imps]; exact Array.mem_append.mpr (Or.inr (Array.mem_toList_iff.mp hi))
    obtain ⟨i, hi, ha⟩ := Array.mem_iff_getElem.mp hm
    exact Array.any_eq_true.mpr ⟨i, hi, by rw [ha, he]; simp⟩

def replace (ds : Array Name) (h : Name → Name) (f : Function) : Function :=
  { f with body := f.body.map (Instruction.mapCalls (fun n => if ds.contains n then h n else n) (fun _ => none)) }

theorem rewrite_all (ds : Array Name) (helper : Name → Name) (owns : Name → Bool)
    (ops : Array RuntimeOp) (decls : Array Name)
    (rt : RuntimeOp → Option Name) (ext : Name → Option Name)
    (skeletons pre : Array Function)
    (empty : ∀ f ∈ skeletons.toList, f.body = [])
    (nr : ∀ f ∈ pre.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (fir : ∀ f ∈ pre.toList, callsAllFirInstr.callsAllFirList f.body = true)
    (sub : ∀ d ∈ ds.toList, owns d = true)
    (complete : ∀ d ∈ decls.toList, owns d = true → d ∈ ds.toList ∧ ext d = none)
    (external : ∀ d ∈ ds.toList, isFirSimpleName d = false)
    (rtFir : ∀ op nm, rt op = some nm → isFirSimpleName nm = true)
    (extFir : ∀ d nm, ext d = some nm → isFirSimpleName nm = true)
    (flat : SiteTable.flat owns = true) :
    (skeletons ++ #[plan2ExtProbe ops decls rt ext] ++ pre).map (replace ds helper) =
      skeletons ++ #[plan2ExtProbe ops decls rt (fun d => if owns d then some (helper d) else ext d)] ++ pre := by
  have stay (xs : Array Function) (no : ∀ f ∈ xs.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
      (cf : ∀ f ∈ xs.toList, callsAllFirInstr.callsAllFirList f.body = true) :
      xs.map (replace ds helper) = xs := by
    apply Array.ext'
    rw [Array.toList_map]
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro f hf
    have fix : ∀ n, isFirSimpleName n = true → (if ds.contains n then helper n else n) = n := by
      intro n h
      split
      · rename_i he; rw [external n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp he))] at h; cases h
      · rfl
    simp only [replace, mapCalls_id_of_callsAllFir _ (fun _ => none) fix _ (cf f hf) (no f hf), id]
  have sk := stay skeletons (fun f hf => by rw [empty f hf]; simp) (fun f hf => by rw [empty f hf]; rfl)
  rw [Array.map_append, Array.map_append, sk, stay pre nr fir, Array.map_singleton]
  exact congrArg (fun f : Function => skeletons ++ #[f] ++ pre)
    (probe_rewrite_ext ops decls rt ext ds helper owns sub complete external rtFir extFir flat)

theorem runtime (skeletons pre added : Array Function) (ops : Array RuntimeOp)
    (decls : Array Name) (rt : RuntimeOp → Option Name) (ext other : Name → Option Name)
    (empty : ∀ f ∈ skeletons.toList, f.body = [])
    (nr : ∀ f ∈ pre.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (fresh : ∀ f ∈ added.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i) :
    collectRuntimeOps (skeletons ++ #[plan2ExtProbe ops decls rt other] ++ pre ++ added) =
      collectRuntimeOps (skeletons ++ #[plan2ExtProbe ops decls rt ext] ++ pre) := by
  rw [Array.append_assoc, collectRuntimeOps_of_anyProbe _ _ _ empty (by
    intro f hf; rw [Array.toList_append] at hf
    rcases List.mem_append.mp hf with h | h
    · exact nr f h
    · exact fresh f h), collectRuntimeOps_of_anyProbe _ _ _ empty nr]
  exact collectRuntimeOps_plan2ExtProbe_ext_irrel _ _ _ _ _

theorem single_filter (m : Fir.Wasm.Module) (rem : Array Fir.Wasm.Import)
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem) (d : Name) :
    m.imports.filter (·.declaration? != some d) = m.runtimeOperations.mapIdx runtimeImport ++
      rem.filter (fun imp => match imp.declaration? with | some n => !(n == d) | none => true) := by
  have h := imp_filter_drop_owned m rem imps (· == d) #[d]
    (by intro n hn; simp at hn; simp [hn]) (by intro i hi n he h; simp [beq_iff_eq.mp h])
  refine Eq.trans ?_ h
  apply Array.ext'
  rw [Array.toList_filter, Array.toList_filter]
  apply List.filter_congr
  intro i _
  cases i.declaration? <;> apply Bool.eq_iff_iff.mpr <;> simp [bne_iff_ne]

/-- Checks using first-order names allow one certificate for an entire
table, even if the implementation constructs names through pretty printing. -/
def helperCheck (nm : Name) : Bool :=
  decide (coreFamilyOfName nm = 0) && (nm != rlRewriteProbeName) &&
    (nm != `fir_ext_panicCore) && (nm != ResidentPanicReport.appendName) &&
    (nm != ResidentPanicReport.appendBoundsName) && (nm != ResidentPanicReport.resetName) &&
    (nm != `fir_ext_Array_get!InternalBorrowed) && (nm != `fir_ext_Array_get!Internal) &&
    (nm != `fir_ext_Array_set!) &&
    (match nm with
      | .str .anonymous s => (s != "") && isIdFirst s.front && s.toList.all isIdRest &&
          (s.toList.take 4 == ['f', 'i', 'r', '_'])
      | _ => false)

theorem helper_facts {nm : Name} (st : ResidentLinker.Step) (h : helperCheck nm = true) :
    coreFamilyOfName nm = 0 ∧ nm ≠ rlRewriteProbeName ∧ nm.toString ≠ "memory" ∧
    nm ∉ ResidentFallback.helperNames.toList ∧ nm ≠ ResidentPanicReport.appendName ∧
    nm ≠ ResidentPanicReport.appendBoundsName ∧ nm ≠ ResidentPanicReport.resetName ∧
    (∀ b ∈ (ResidentArray.boundsFunctions none).toList, nm = b.name → st = .arraysTrustedAvailable) ∧
    (∀ b ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList,
      nm = b.name → st = .arraysTrustedAvailable) ∧
    (∀ n, nm ≠ binaryName n) ∧ isFirSimpleName nm = true := by
  simp only [helperCheck, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc] at h
  obtain ⟨z, probe, fb, ap, bounds, reset, b1, b2, b3, valid⟩ := h
  obtain ⟨pref, mem, simple⟩ := simpleName_toString_facts valid
  have apart (p : Option Name) (b : Function) (hb : b ∈ (ResidentArray.boundsFunctions p).toList)
      (he : nm = b.name) : st = .arraysTrustedAvailable := by
    have hh := not_any_boundsFunctions_of_ne p nm b1 b2 b3
    obtain ⟨i, hi, hbi⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hb)
    rw [Bool.not_eq_true', Array.any_eq_false] at hh
    exact (hh i hi (beq_iff_eq.mpr (by rw [hbi, he]))).elim
  refine ⟨z, probe, mem, ?_, ap, bounds, reset, apart _, apart _, ?_, simple⟩
  · simp [fallback_helperNames_eq, fb]
  · intro n eq
    rw [eq, (Symbol.binaryName_separate n).2] at pref; cases pref

def clean (step : ResidentLinker.Step) (helper : Name → Name)
    (expected : Name → Option Signature) (d : Name) : Bool :=
  (d != `UInt32.decEq) && (d != `panicCore) &&
    (d != ResidentPanicReport.appendName) && (d != ResidentPanicReport.appendBoundsName) &&
    (d != ResidentPanicReport.resetName) && !ResidentNumeric.externalDeclarations.contains d &&
    !ResidentFloat.externalDeclarations.contains d && !ResidentFallback.externalDeclarations.contains d &&
    (plan2AllExtSteps.all fun st => st == step || !(plan2ExtStepDecls st).contains d) &&
    (plan2Batch.toList.all fun st =>
      (rlCallSiteRewritesForStep st).toList.all fun r =>
        r.target != .declaration d ||
          (st == step && ExtNames.isTwoPartIdent d && helper d == ExtNames.plainExtName d &&
            (expected d).any (· == r.signature)))

/-- Check each declaration against all competing steps and inline sites.
The owning step, fallback name and signature must match every active rule. -/
def catalog (fam : OutOfLineExternalFamily) (ds hs : Array Name)
    (active : fam.step ∈ plan2AllExtSteps)
    (owns : ∀ d, fam.ownsDecl d = ds.contains d)
    (aux : ∀ n, fam.ownsHelper n = hs.contains n)
    (checked : (ds.toList.all fun d => !hs.contains d && clean fam.step fam.helperNameOf fam.expectedSig d) = true) :
    SuiteCatalog := by
  let suite : ExtFamilySuite := {
    familyFor := fun s => if s == fam.step then some fam else none
    stepMatches := by intro s f h; simp at h; rw [← h.2, h.1]
    disjDecls := by
      intro s t f g _ _ ne hf hg
      simp at hf hg; exact (ne (hf.1.trans hg.1.symm)).elim
    disjHelpers := by
      intro s t f g _ _ ne hf hg
      simp at hf hg; exact (ne (hf.1.trans hg.1.symm)).elim
    declsDisjHelpers := by
      intro s t f g _ _ hf hg d hd
      simp at hf hg; rw [← hf.2, owns] at hd; rw [← hg.2, aux]
      have h := List.all_eq_true.mp checked d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.1
    declClean := by
      intro s f _ hf d hd
      simp at hf; rw [← hf.2, owns] at hd
      have hc := List.all_eq_true.mp checked d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))
      rw [Bool.and_eq_true] at hc
      have h := hc.2
      simp only [clean, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', and_assoc] at h
      obtain ⟨h1,h2,h3,h4,h5,h6,other,h7,h8,h9⟩ := h
      refine ⟨h1,h2,h3,h4,h5,?_,Or.inr ?_,?_,?_,?_⟩
      · simpa using h6
      · simpa using other
      · simpa using h7
      · intro st hst hn
        have hh := List.all_eq_true.mp h8 st hst
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hh
        rcases hh with eq | hh
        · simp [eq] at hn
        · simpa using hh
      · intro st hst r hr eq
        have hit := List.all_eq_true.mp (List.all_eq_true.mp h9 st hst) r hr
        simp only [eq, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hit
        rw [← hf.2]
        refine ⟨hit.1.1.1, ?_, ?_⟩
        · simp only [InlineProof.fallbackName, h6, Bool.false_eq_true, ↓reduceIte, hit.1.2]
          exact (ExtNames.externalName_eq_plain hit.1.1.2).symm
        · exact optSig_eq_of_beq _ _ (by
            cases he : fam.expectedSig d with
            | none => rw [he] at hit; cases hit.2
            | some sig => rw [he] at hit; exact hit.2) }
  exact SuiteCatalog.single suite fam.step fam ds hs active (by simp [suite])
    (by intro s f h; simp [suite] at h; exact ⟨h.1, h.2.symm⟩) owns aux

end FlatCoverage

open Lean Elab Command in
local elab "open_priv_misc " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

namespace PlatformCoverage

open ResidentPlatform FlatCoverage
open_priv_misc Fir.Wasm.Emit.ResidentPlatform Fir.Wasm.Emit.ResidentPlatform.rewriteInstruction as platformInstr

private def result (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let fns := (m.functions.map (FlatCoverage.replace #[declaration] (fun _ => helperName))).push function
  { m with
    imports := m.imports.filter (·.declaration? != some declaration)
    functions := fns
    exports := Fir.Wasm.addUnique m.exports helperName
    runtimeOperations := collectRuntimeOps fns }

private theorem apply_present (m : Fir.Wasm.Module)
    (mem : m.memory = some ResidentRuntime.residentMemory)
    (present : hits m declaration = true)
    (unreserved : hits m helperName = false ∧ m.functions.any (·.name == helperName) = false ∧
      m.exports.contains helperName = false)
    (imp : Fir.Wasm.Import) (one : m.imports.filter (·.declaration? == some declaration) = #[imp])
    (sig : imp.signature = signature) :
    rlApplyStep false .platformAvailable m = .ok (result m) := by
  have rename : (fun n => if n == declaration then helperName else n) =
      fun n => if #[declaration].contains n then helperName else n := by
    funext n; simp
  have impl : ResidentPlatform.internalizeAvailable m false = .ok (result m) := by
    have eq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
    have eqSig : (signature == signature) = true := by decide +kernel
    have at0 : (#[imp])[0]! = imp := by simp
    unfold hits at present unreserved
    unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
    simp only [present, Bool.false_eq_true, ↓reduceIte, mem, eq, unreserved.1, unreserved.2.1,
      unreserved.2.2, Bool.or_self, one, at0, sig, eqSig, List.size_toArray, List.length_singleton,
      beq_self_eq_true, platformInstr, rename, result]
    rfl
  unfold rlApplyStep rlTransform
  dsimp only
  rw [impl]; rfl

private theorem function_ok (m : Fir.Wasm.Module) (core : CoreHelpersInModule m) :
    validateFunctionWithIndex m.checkIndex m function = .ok () :=
  validateFunction_of_normRemap_none id coreMemRefModule m function function
    (by decide +kernel) (by decide +kernel) rfl rfl rfl (fun _ => by simp [core.mem])
    (fun idx k h => False.elim (coreMemRefModule_no_globs idx k h))
    (fun t s h => False.elim (coreMemRefModule_no_calls t s h))
    (by decide +kernel)

private theorem function_nr : ∀ i ∈ function.body, NoRuntimeOpInstr i := by
  intro i hi
  exact noRuntimeOp_of_bool i (List.all_eq_true.mp
    (show function.body.all noRuntimeOpBool = true by decide +kernel) i hi)

/-- The Platform pass rewrites the only supported platform query to a
constant-valued function. It contributes no imports or runtime operations. -/
def platformFamily : OutOfLineExternalFamily where
  step := .platformAvailable
  ownsDecl := (· == declaration)
  expectedSig := fun _ => some signature
  helperNameOf := fun _ => helperName
  ownsHelper := (· == helperName)
  declSafe := by
    intro d hd; rw [beq_iff_eq.mp hd]
    unfold SafePlan1ExtName; decide +kernel
  sigAgrees := by
    intro d sig hd h
    rw [beq_iff_eq.mp hd] at h
    exact (optSig_eq_of_beq (ResidentLinker.residentSignature? declaration) (some signature)
      (by decide +kernel)).symm.trans (optSig_eq_of_beq _ _ h)
  paramsNonEmpty := by
    intro _ sig _ h; cases h; decide +kernel
  helperOfOwned := by
    intro d hd; rw [beq_iff_eq.mp hd]; decide +kernel
  helperDisjoint := by
    intro nm hn; rw [beq_iff_eq.mp hn]
    exact helper_facts _ (by decide +kernel)
  step_ok := by
    intro m skeletons ops decls rt ext pre rem _ shape empty nr fir imps col mem valid hRem hOrig
      noFn noExp noImp _ _ _ _ _ _ _ _ _ _ _ _ _ _ rtFir extFir _
    let next : Name → Option Name := fun d => if d == declaration then some helperName else ext d
    cases hit : hits m declaration with
    | false =>
      have missing (imp : Fir.Wasm.Import) (hi : imp ∈ rem.toList) (he : imp.declaration? = some declaration) :
          False := by
        have h := (hits_iff imps _).mpr ⟨imp, hi, he⟩
        rw [hit] at h; cases h
      have absent (d : Name) (hd : d ∈ decls.toList) : (d == declaration) = false := by
        cases h : d == declaration with
        | false => rfl
        | true =>
          obtain ⟨imp, hi, he⟩ := (hOrig d hd h).2
          rw [beq_iff_eq.mp h] at he
          exact (missing imp hi he).elim
      have same : plan2ExtProbe ops decls rt next = plan2ExtProbe ops decls rt ext := by
        apply plan2ExtProbe_congr; intro d hd; simp only [next, absent d hd, Bool.false_eq_true, ↓reduceIte]
      have filt : rem.filter (fun imp => match imp.declaration? with
          | some n => !(n == declaration) | none => true) = rem := by
        apply Array.filter_eq_self.mpr
        intro imp h
        cases he : imp.declaration? with
        | none => rfl
        | some n =>
          by_cases hn : n = declaration
          · exact (missing imp (Array.mem_toList_iff.mpr h) (he.trans (congrArg some hn))).elim
          · simp [hn]
      have skip : rlApplyStep false .platformAvailable m = .ok m := by
        unfold hits at hit
        unfold rlApplyStep rlTransform ResidentPlatform.internalizeAvailable
        simp only [hit, Bool.false_eq_true, ↓reduceIte]; rfl
      refine ⟨m, #[], skip, ?_, rfl, ?_, mem, rfl, rfl, rfl, rfl, rfl, id, fun _ h => h,
        fun _ h => .inl h, by simp, by simp, by simp, ?_, (by intro h; cases h), by simp⟩
      · rw [shape, Array.append_empty, same]
      · exact imps.trans (congrArg (_ ++ ·) filt.symm)
      · intro imp hi d he ho
        rw [beq_iff_eq.mp ho] at he
        exact (missing imp hi he).elim
    | true =>
      obtain ⟨imp, hi, he⟩ := (hits_iff imps _).mp hit
      have sig := (Option.some.inj ((hRem imp hi _ he).2.2 (by simp))).symm
      have unreserved : hits m helperName = false ∧ m.functions.any (·.name == helperName) = false ∧
          m.exports.contains helperName = false := by
        refine ⟨?_, ?_, ?_⟩
        · cases h : hits m helperName with
          | false => rfl
          | true =>
            obtain ⟨i, hmem, eq⟩ := (hits_iff imps _).mp h
            simpa using noImp i hmem helperName eq
        · rw [Array.any_eq_false]
          intro i hh hn
          rw [noFn _ (Array.getElem_mem_toList hh)] at hn; cases hn
        · cases h : m.exports.contains helperName with
          | false => rfl
          | true => simpa using noExp _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))
      have applyOk := apply_present m mem hit unreserved imp
        (imp_filter_single_of_valid m rem imps valid declaration imp hi he) sig
      have fns : (result m).functions = skeletons ++ #[plan2ExtProbe ops decls rt next] ++
          pre ++ #[function] := by
        simp only [result, Array.push_eq_append, shape]
        rw [rewrite_all #[declaration] (fun _ => helperName) (· == declaration) ops decls rt ext
          skeletons pre empty nr fir (by intro d hd; simp at hd; simp [hd])
          (fun d hd ho => ⟨by simp [beq_iff_eq.mp ho], (hOrig d hd ho).1⟩)
          (by intro d hd; simp at hd; rw [hd]; decide +kernel) rtFir extFir (by decide +kernel)]
      have runtimeEq : (result m).runtimeOperations = m.runtimeOperations := by
        change collectRuntimeOps (result m).functions = _
        rw [fns, FlatCoverage.runtime _ _ _ ops decls rt ext next empty nr
          (by intro f hf; simp at hf; rw [hf]; exact function_nr), ← shape, col]
      refine ⟨result m, #[function], applyOk, fns, runtimeEq, single_filter m rem imps declaration,
        mem, rfl, rfl, rfl, rfl, rfl, foldl_addUnique_nodup #[helperName] m.exports,
        foldl_addUnique_sub #[helperName] m.exports, by rw [Array.map_singleton]; exact foldl_addUnique_mem #[helperName] m.exports,
        by simp, ?_, ?_, ?_, (by intro h; cases h), ?_⟩
      · intro f hf g hg eq
        simp at hf; subst f
        have hh := noFn g hg; rw [← eq] at hh
        change (function.name == helperName) = false at hh
        exact absurd hh (by decide +kernel)
      · intro f hf; simp at hf; subst f
        exact ⟨.inl (by decide +kernel), function_nr, by decide +kernel, by decide +kernel⟩
      · intro i hmem d hd ho
        exact ⟨function, by simp, rfl, (sig_eq_of_beq function.signature signature (by decide +kernel)).trans
          (Option.some.inj ((hRem i hmem d hd).2.2 ho))⟩
      · intro dst core _ _ _ f hf
        simp at hf; rw [hf]; exact function_ok dst core

def platform : SuiteCatalog :=
  catalog platformFamily #[declaration] #[helperName] (by decide +kernel)
    (by intro d; apply Bool.eq_iff_iff.mpr; change (d == declaration) = true ↔ _; simp)
    (by intro n; apply Bool.eq_iff_iff.mpr; change (n == helperName) = true ↔ _; simp) (by decide +kernel)

def withPlatform : SuiteCatalog :=
  SuiteCatalog.join SuiteCatalog.withFloat platform (by decide +kernel)

end PlatformCoverage

namespace DirectCalls

/-- A straight-line source fragment for which the runtime-operation and
closure size obligations can be discharged without evaluating the linker.
Arguments may be variables or erased. -/
inductive Code : LCNF.Code .impure → Prop where
  | ret (x) : Code (.return x)
  | call {decl : LCNF.LetDecl .impure} {name args rest}
      (isCall : decl.value = .fap name args)
      (nonempty : args.isEmpty = false)
      (named : applyArity? name = none)
      (next : Code rest) : Code (.let decl rest)

private def Direct (body : List Instruction) : Prop :=
  ∀ i ∈ body, NoRuntimeOpInstr i ∧ i.applyCount = 0

private theorem Direct.append {xs ys} (x : Direct xs) (y : Direct ys) : Direct (xs ++ ys) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (x i) (y i)

private theorem arg (ctx : Fir.Wasm.Context) (a : LCNF.Arg .impure)
    {out : List Instruction × AbiKind} (h : compileArg ctx a = .ok out) : Direct out.1 := by
  cases a with
  | erased =>
    cases h
    intro i hi; simp at hi; subst i; exact ⟨by simp [NoRuntimeOpInstr], rfl⟩
  | fvar v =>
    cases he : findLocalKind? ctx.localKinds v <;> simp [compileArg, he] at h
    subst out; intro i hi; simp at hi; subst i; exact ⟨by simp [NoRuntimeOpInstr], rfl⟩
  | type _ bad => exact nomatch bad

private theorem decl_arg (ctx : Fir.Wasm.Context) (p : LCNF.Param .impure) (a : LCNF.Arg .impure)
    {out : List Instruction × AbiKind} (h : compileDeclarationArgument ctx p a = .ok out) :
    Direct out.1 := by
  cases hc : compileArg ctx a with
  | error => simp [compileDeclarationArgument, hc, Bind.bind, Except.bind] at h
  | ok r =>
    cases he : checkedAbiKind? p.type with
    | error => simp [compileDeclarationArgument, hc, he, Bind.bind, Except.bind] at h
    | ok k =>
      cases k <;> simp [compileDeclarationArgument, hc, he, Bind.bind, Except.bind, pure, Except.pure] at h
      · subst out; intro i hi; simp at hi; subst i; exact ⟨by simp [NoRuntimeOpInstr], rfl⟩
      · subst out; exact arg ctx a hc

private theorem preserve {α β ε : Type} (inv : β → Prop) (step : β → α → Except ε β)
    (ok : ∀ b a c, inv b → step b a = .ok c → inv c)
    (xs : List α) (init out : β) (h : inv init) (done : xs.foldlM step init = .ok out) :
    inv out := by
  induction xs generalizing init with
  | nil => cases done; exact h
  | cons a xs ih =>
    cases he : step init a with
    | error => simp [he, Bind.bind, Except.bind] at done
    | ok b =>
      simp only [List.foldlM_cons, he, Bind.bind, Except.bind] at done
      exact ih b (ok init a b h he) done

private theorem decl_args (ctx : Fir.Wasm.Context) (target : LCNF.Decl .impure)
    (args : Array (LCNF.Arg .impure)) {out : List Instruction × Array AbiKind}
    (h : compileDeclarationArguments ctx target args = .ok out) :
    Direct out.1 := by
  unfold compileDeclarationArguments at h
  split at h
  · contradiction
  · rw [← Array.foldlM_toList] at h
    refine preserve (fun s : List Instruction × Array AbiKind => Direct s.1) _ ?_ _ _
      out (by intro i hi; cases hi) h
    intro b a c prev step
    cases he : checkedDeclarationParamKind ctx.program target a.1 with
    | error => simp [he, Bind.bind, Except.bind] at step
    | ok expected =>
      cases hc : compileDeclarationArgument ctx a.1 a.2 with
      | error => simp [he, hc, Bind.bind, Except.bind] at step
      | ok r =>
        cases hk : r.2.leanCompatible expected <;>
          simp [he, hc, hk, Bind.bind, Except.bind, pure, Except.pure] at step
        subst c; exact prev.append (decl_arg ctx _ _ hc)

private theorem let_value (ctx : Fir.Wasm.Context) {decl : LCNF.LetDecl .impure}
    {name args body} (isCall : decl.value = .fap name args)
    (nonempty : args.isEmpty = false) (named : applyArity? name = none)
    (h : compileLetValue ctx decl = .ok body) : Direct body := by
  cases hk : letValueKind decl with
  | error => simp [compileLetValue, hk, Bind.bind, Except.bind] at h
  | ok kind =>
    cases ht : ctx.program.findDecl? name with
    | none => simp [compileLetValue, hk, isCall, ht, Bind.bind, Except.bind] at h
    | some target =>
      cases ha : compileDeclarationArguments ctx target args with
      | error => simp [compileLetValue, hk, isCall, ht, nonempty, ha, Bind.bind, Except.bind] at h
      | ok r =>
        simp [compileLetValue, hk, isCall, ht, nonempty, ha, Bind.bind, Except.bind, pure, Except.pure] at h
        subst body
        apply (decl_args ctx target args ha).append
        intro i hi; simp at hi; subst i
        exact ⟨by simp [NoRuntimeOpInstr], by simp [Instruction.applyCount, named]⟩

private theorem let_parts {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {rest body} (h : compileCode ctx (.let decl rest) = .ok body) :
    ∃ xs ys, compileLetValue ctx decl = .ok xs ∧ compileCode ctx rest = .ok ys ∧
      body = xs ++ [.localSet decl.fvarId] ++ ys := by
  have hc := finishCompileResult_eq_ok_iff.mp h
  rw [compileCodeCore.eq_def] at hc
  dsimp only at hc
  cases hx : compileLetValue ctx decl with
  | error err =>
    rw [hx] at hc
    change some (.error err : Except CompileError _) = some (.ok body) at hc
    cases Option.some.inj hc
  | ok xs =>
    rw [hx] at hc
    cases hy : compileCodeCore ctx rest with
    | none => rw [hy] at hc; contradiction
    | some result =>
      rw [hy] at hc
      cases result with
      | error err =>
        change some (.error err : Except CompileError _) = some (.ok body) at hc
        cases Option.some.inj hc
      | ok ys =>
        refine ⟨xs, ys, rfl, finishCompileResult_eq_ok_iff.mpr hy, ?_⟩
        exact (Except.ok.inj (h.symm.trans (compileCode_let hx (finishCompileResult_eq_ok_iff.mpr hy))))

private theorem direct (ctx : Fir.Wasm.Context) {code body} (src : Code code)
    (h : compileCode ctx code = .ok body) : Direct body := by
  induction src generalizing body with
  | ret x =>
    obtain ⟨_, _, rfl⟩ := Coverage.compileCode_return_success_fields h
    intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> exact ⟨by simp [NoRuntimeOpInstr], rfl⟩
  | call call nonempty named _ ih =>
    obtain ⟨xs, ys, hx, hy, rfl⟩ := let_parts h
    refine ((let_value ctx call nonempty named hx).append ?_).append (ih hy)
    intro i hi; simp at hi; subst i
    exact ⟨by simp [NoRuntimeOpInstr], rfl⟩

private theorem no_apply (body : List Instruction) (h : Direct body) :
    Instruction.applyCountCode body = 0 := by
  induction body with
  | nil => rfl
  | cons i xs ih =>
    rw [Instruction.applyCountCode, (h i (by simp)).2,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rfl

/-- No runtime or apply functions are generated by straight-line calls.
This derives the core-linking premise directly from syntax, independently
of which resident families implement the named calls. -/
theorem core {p : ImpureProgram} (src : ∀ d ∈ p.decls, ∀ code, d.value = .code code → Code code)
    (raw : Fir.Wasm.Module) (low : Fir.Wasm.lower p = .ok raw) : CoreLinkableModule raw := by
  rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff] at low
  obtain ⟨declared, _, rows, _, _, _, eq⟩ := low
  have good (f : Function) (hf : f ∈ declared.toList) : Direct f.body := by
    obtain ⟨d, hd, h⟩ := Coverage.filterMapM_source_of_mem rows (Array.mem_toList_iff.mp hf)
    obtain ⟨_, code, hc⟩ := Coverage.lowerDecl_success_name h
    obtain ⟨_, _, _, _, _, _, _, _, comp, _, _, _, _, _, body⟩ := Coverage.lowerDecl_code_success_fields hc h
    rw [body]; exact direct _ (src d hd code hc) comp
  have applied : applyFunctions p p.decls declared = #[] := by
    have zero (fs : List Function) (h : ∀ f ∈ fs, Direct f.body) :
        fs.foldl (fun n f => max n (Instruction.applyCountCode f.body)) 0 = 0 := by
      induction fs with
      | nil => rfl
      | cons f fs ih =>
        rw [List.foldl_cons, no_apply _ (h f (by simp))]
        exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    unfold applyFunctions
    rw [← Array.foldl_toList, zero _ good]; simp [Array.range]
  have empty := collectRuntimeOps_empty_of_noRuntimeOp declared
    (fun f hf i hi => (good f hf i hi).1)
  rw [eq]
  dsimp only [Option.map, Option.getD]
  rw [Fir.Wasm.loweredModule, applied, Array.append_empty, empty]
  dsimp only
  let ops := Fir.Wasm.addDeclaredCacheOps (cachedDeclarationNames p) declared #[]
  have hCacheOnly : ∀ op ∈ ops, ∃ n k, op = .cacheSet n k := by
    intro op hop
    rcases Fir.Wasm.mem_addDeclaredCacheOps_iff.mp hop with hEmpty | ⟨n, _, _, k, _, _, _, rfl⟩
    · simp at hEmpty
    · exact ⟨n, k, rfl⟩
  have hDispEmpty : collectClosureDispatch ops = #[] := by
    unfold collectClosureDispatch
    rw [← Array.foldl_toList]
    have go : ∀ xs : List RuntimeOp, (∀ op ∈ xs, ∃ n k, op = .cacheSet n k) →
        xs.foldl (fun targets operation => match operation.closureTarget? with | none => targets | some target => if targets.contains target then targets else targets.push target) #[] = #[] := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons op tl ih =>
        intro h
        obtain ⟨n, k, rfl⟩ := h op List.mem_cons_self
        rw [List.foldl_cons]
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact go ops.toList (fun op hop => hCacheOnly op (Array.mem_toList_iff.mp hop))
  have hDescEmpty : collectClosureDescriptors ops = #[] := by
    unfold collectClosureDescriptors
    rw [← Array.foldl_toList]
    have go : ∀ xs : List RuntimeOp, (∀ op ∈ xs, ∃ n k, op = .cacheSet n k) →
        xs.foldl (fun descriptors operation => match operation.closureDescriptor? with | none => descriptors | some descriptor => if descriptors.contains descriptor then descriptors else descriptors.push descriptor) #[] = #[] := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons op tl ih =>
        intro h
        obtain ⟨n, k, rfl⟩ := h op List.mem_cons_self
        rw [List.foldl_cons]
        exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact go ops.toList (fun op hop => hCacheOnly op (Array.mem_toList_iff.mp hop))
  refine ⟨fun op hop => ?_, ?_, ?_, ?_⟩
  · obtain ⟨n, k, rfl⟩ := hCacheOnly op hop; trivial
  · change (collectClosureDispatch ops).size < UInt32.size; rw [hDispEmpty]; decide +kernel
  · change (collectClosureDescriptors ops).size < UInt32.size; rw [hDescEmpty]; decide +kernel
  · intro d hd; change d ∈ collectClosureDescriptors ops at hd; rw [hDescEmpty] at hd; simp at hd

end DirectCalls

/-- Binary coverage for direct calls to any combination of the catalogued
declarations. The backend supplies the import signatures and entry facts.
The source shape supplies the remaining core-linking premise. -/
theorem compileBinaryArtifact_ok_of_direct_calls
    (catalog : SuiteCatalog) {Export Abi : Type}
    {lookupExport : ByteArray → Name → Option (Export × Abi)}
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : (binaryBackend lookupExport).Supported m.program entries)
    (hExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      d.name ∈ catalog.declarations)
    (hCode : ∀ d ∈ m.program.decls, ∀ code, d.value = .code code → DirectCalls.Code code) :
    (∃ artifact,
      compileBinaryArtifact m.program entries = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries, binaryName e ∈ artifact.linked.exports)) ∨
    ∃ n, compileBinaryArtifact m.program entries = .error (binaryTooLargeError n) :=
  compileBinaryArtifact_ok_of_general_ext_accepted catalog.suite hAcc hSup.1 hSup.1.2.1 hSup.2
    (fun d hd attr h => (catalog.coversDecl _).mp (hExt d hd attr h)) (DirectCalls.core hCode)

namespace PlatformCoverage

/-! A mixed example stores the platform bit count as an array element. -/

private def setBangDecl : LCNF.Decl .impure := {
  name := `Array.set!
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`ty⟩, binderName := `ty, type := LCNF.ImpureType.erased, borrow := false },
              { fvarId := ⟨`arr⟩, binderName := `arr, type := LCNF.ImpureType.object, borrow := false },
              { fvarId := ⟨`idx⟩, binderName := `idx, type := LCNF.ImpureType.tobject, borrow := true },
              { fvarId := ⟨`val⟩, binderName := `val, type := LCNF.ImpureType.tobject, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def platformDecl : LCNF.Decl .impure := {
  name := `System.Platform.getNumBits
  levelParams := []
  type := LCNF.ImpureType.tobject
  params := #[{ fvarId := ⟨`unit⟩, binderName := `unit, type := LCNF.ImpureType.tagged, borrow := false }]
  value := .extern { entries := [.opaque] }
  inlineAttr? := none }

private def mixedWitnessMainCode : LCNF.Code .impure :=
  .let { fvarId := ⟨`v⟩, binderName := `v, type := LCNF.ImpureType.tobject,
         value := .fap `System.Platform.getNumBits #[.fvar ⟨`u⟩] }
    (.let { fvarId := ⟨`res⟩, binderName := `res, type := LCNF.ImpureType.object,
            value := .fap `Array.set! #[.erased, .fvar ⟨`a⟩, .fvar ⟨`i⟩, .fvar ⟨`v⟩] }
      (.return ⟨`res⟩))

private def mixedWitnessMainDecl : LCNF.Decl .impure := {
  name := `main
  levelParams := []
  type := LCNF.ImpureType.object
  params := #[{ fvarId := ⟨`a⟩, binderName := `a, type := LCNF.ImpureType.object, borrow := false },
              { fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.tagged, borrow := false },
              { fvarId := ⟨`i⟩, binderName := `i, type := LCNF.ImpureType.object, borrow := true }]
  value := .code mixedWitnessMainCode
  inlineAttr? := none }

private def mixedWitnessProgram : ImpureProgram :=
  { decls := #[setBangDecl, platformDecl, mixedWitnessMainDecl] }

private def mixedWitnessModule : Spec.Module :=
  Spec.Module.ofProgram mixedWitnessProgram (metadata := fun _ => {})

private theorem mixedWitness_bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

private theorem mixedWitness_bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

/-- Both external slots are live in the same Accepted and Supported source,
and the direct-call theorem closes the binary coverage obligation. -/
theorem mixedWitness_compiles {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted mixedWitnessModule `main ∧
    (binaryBackend lookupExport).Supported mixedWitnessModule.program #[`main] ∧
    ((∃ artifact,
      compileBinaryArtifact mixedWitnessModule.program #[`main] = .ok artifact ∧
      Fir.Wasm.validateModule artifact.linked = .ok () ∧
      artifact.linked.imports = #[] ∧
      artifact.linked.runtimeOperations = #[] ∧
      artifact.linked.memory.isSome = true ∧
      artifact.bytes.size ≤ maxBinaryBytes ∧
      binaryName `main ∈ artifact.linked.exports) ∨
    ∃ n, compileBinaryArtifact mixedWitnessModule.program #[`main] = .error (binaryTooLargeError n)) := by
  have hHygAll : ∀ d ∈ mixedWitnessProgram.decls, ImpureHygiene.declHygienic d = true := by
    intro d hd
    simp only [mixedWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;>
      simp [ImpureHygiene.declHygienic, setBangDecl, platformDecl, mixedWitnessMainDecl, mixedWitnessMainCode, ImpureHygiene.paramIds,
        ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, mixedWitness_bindersUnique_go_cons,
        mixedWitness_bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
        ImpureHygiene.argsScoped, ImpureHygiene.argScoped,
        LCNF.ImpureType.object, LCNF.ImpureType.tobject, LCNF.ImpureType.erased] <;> decide +kernel
  have hU : erasedOnlyParameter mixedWitnessProgram mixedWitnessMainDecl
      { fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.tagged, borrow := false } = false := by
    have used : fvarUsesOnlyAtErasedParameters mixedWitnessProgram ⟨`u⟩ mixedWitnessMainCode = false := by
      unfold mixedWitnessMainCode
      apply directExternalUseBlocksUniversalErasure (name := `System.Platform.getNumBits)
        (args := #[.fvar ⟨`u⟩]) (target := platformDecl)
        (param := { fvarId := ⟨`unit⟩, binderName := `unit, type := LCNF.ImpureType.tagged, borrow := false })
        rfl rfl ⟨_, rfl⟩ _ rfl
      simp [platformDecl]
    simp only [erasedOnlyParameter, mixedWitnessMainDecl, used, Bool.false_and, Bool.and_false]
  have hParams : addSupportedDeclarationParams? mixedWitnessProgram mixedWitnessMainDecl =
      some [(⟨`i⟩, .object), (⟨`u⟩, .tagged), (⟨`a⟩, .object)] := by
    have hu : declarationParamKind? mixedWitnessProgram mixedWitnessMainDecl
        { fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.tagged, borrow := false } = some .tagged := by
      simp only [declarationParamKind?, hU, Bool.false_eq_true, ↓reduceIte]
      rfl
    unfold addSupportedDeclarationParams?
    rw [← Array.foldlM_toList]
    simp only [mixedWitnessMainDecl] at hu ⊢
    simp only [List.foldlM_cons, List.foldlM_nil, hu]
    rfl
  have hUnref : Unrefined.unrefined mixedWitnessModule `main = true := by
    apply Unrefined.unrefined_of_program
    intro d hd p hp
    simp only [mixedWitnessModule, Spec.Module.ofProgram, mixedWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp only [setBangDecl, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl
    · simp only [platformDecl, List.mem_toArray, List.mem_singleton] at hp; subst p; rfl
    · simp only [mixedWitnessMainDecl, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rfl
      · exact hU
      · rfl
  have hMod : Spec.checkModule .bits32 mixedWitnessModule = true := by
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC mixedWitnessProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']; exact hHygAll
      · rw [Array.all_eq_true']; intro d hd
        simp only [mixedWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> decide +kernel
    simp only [Spec.checkModule, mixedWitnessModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']; intro d hd
    simp only [mixedWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel
  have hAcc : Accepted mixedWitnessModule `main := by
    refine ⟨?_, hUnref⟩
    unfold Spec.checkTier1Wide
    cases h1 : Spec.checkTier1Closures .bits32 mixedWitnessModule `main with
    | ok _ => rfl
    | error _ =>
        simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hCert : (Spec.RC.certifyClosures true .bits32 mixedWitnessModule `main).isOk = true := by
          decide +kernel
        cases hC1 : Spec.RC.certifyClosures true .bits32 mixedWitnessModule `main with
        | ok _ => rfl
        | error _ => simp [hC1, Except.isOk, Except.toBool] at hCert
  have hWasmSup : Fir.Wasm.WasmSupported mixedWitnessProgram := by
    unfold Fir.Wasm.WasmSupported Fir.Wasm.supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    have hH := hHygAll d hd
    simp only [mixedWitnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
      <;> simp only [Fir.Wasm.supportedDecl, hH, hParams] <;> decide +kernel
  have hSupEntries : SupportedEntries mixedWitnessModule.program #[`main] := by
    refine ⟨hWasmSup, by decide +kernel, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_singleton] at he; subst he
    exact ⟨mixedWitnessMainDecl, by simp [mixedWitnessModule, Spec.Module.ofProgram, mixedWitnessProgram], rfl, _, rfl⟩
  have hResExt : ∀ d ∈ mixedWitnessModule.program.decls, ∀ attr,
      d.value = .extern attr → Fir.Compiler.Contract.residentExtern d = true := by
    intro d hd attr hV
    simp only [mixedWitnessModule, Spec.Module.ofProgram, mixedWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · cases hV
  have hExt : ∀ d ∈ mixedWitnessModule.program.decls, ∀ attr, d.value = .extern attr →
      d.name ∈ withPlatform.declarations := by
    intro d hd attr hV
    simp only [mixedWitnessModule, Spec.Module.ofProgram, mixedWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · cases hV
  have hCode : ∀ d ∈ mixedWitnessModule.program.decls, ∀ code, d.value = .code code →
      DirectCalls.Code code := by
    intro d hd code hV
    simp only [mixedWitnessModule, Spec.Module.ofProgram, mixedWitnessProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · cases hV
    · cases hV
    · change LCNF.DeclValue.code mixedWitnessMainCode = LCNF.DeclValue.code code at hV
      cases hV
      exact .call rfl rfl rfl (.call rfl rfl rfl (.ret _))
  have hSup : (binaryBackend lookupExport).Supported mixedWitnessModule.program #[`main] :=
    ⟨validatedEntries_of_supported hSupEntries, hResExt⟩
  refine ⟨hAcc, hSup, ?_⟩
  rcases compileBinaryArtifact_ok_of_direct_calls withPlatform hAcc hSup hExt hCode with
    ⟨art, ok, valid, imp, rt, mem, size, exports⟩ | tooLarge
  · exact .inl ⟨art, ok, valid, imp, rt, mem, size, exports _ (by simp)⟩
  · exact .inr tooLarge

end PlatformCoverage
end Fir.Compiler.LinkCoverageGeneral

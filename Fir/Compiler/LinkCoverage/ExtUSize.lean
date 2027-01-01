import Fir.Compiler.LinkCoverage.ExtNumericFamily
import Fir.Compiler.LinkCoverage.ExtHashName

/-!
# Coverage of USize primitives

The two conversion sites use the refined local kinds and keep their checked
cold calls. All fourteen providers need only core numeric signatures.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.LinkCoverage Internal

namespace USizeCoverage

open ExtNames (plainExtName)
open ResidentUSize (externalDeclarations functions expectedSignature?)

def table : InlineFamily.Table where
  step := .usizeAvailable
  declarations := externalDeclarations
  helpers := externalDeclarations.map plainExtName
  expected := expectedSignature?
  added := InlineFamily.Table.selectFunctions functions

theorem checks : table.Checked := by
  unfold InlineFamily.Table.Checked
  decide +kernel

theorem providers : ∀ ds, ds.toList.Sublist table.declarations.toList → table.Providers ds := by
  apply InlineFamily.Table.independent table functions rfl _ rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have names : functions.map Function.name =
      externalDeclarations.map ResidentNumeric.externalName := by
    apply Array.ext'
    rw [Array.toList_map, Array.toList_map]
    rfl
  exact names.trans (checks.names (ds := externalDeclarations) (List.Subset.refl _))

theorem install (m : Fir.Wasm.Module) (ds : Array Name) (callers : Array Function)
    (h : table.Inputs m ds)
    (run : ResidentCallSite.rewriteModuleFunctions (SiteTable.selected table.step ds) m = .ok callers) :
    rlApplyStep false table.step m =
      .ok (table.output m ds (callers.map (InlineFamily.replace ds plainExtName))) := by
  have required : ∀ n ∈ [ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName],
      m.functions.any (·.name == n) = true := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> exact h.big _ (by decide +kernel)
  have make := h.numeric ResidentNumeric.makeNaturalName (by decide +kernel)
  have mem := h.memory
  have memEq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true :=
    by decide
  have names : ds.map ResidentUSize.externalName = ds.map plainExtName :=
    checks.names h.sub.subset
  have replace : InlineFamily.replace ds ResidentUSize.externalName =
      InlineFamily.replace ds plainExtName := checks.caller h.sub.subset
  have installed : ResidentUSize.internalizeAvailable m false =
      .ok (table.output m ds (callers.map (InlineFamily.replace ds plainExtName))) := by
    unfold ResidentUSize.internalizeAvailable
    have active : externalDeclarations.filter
        (fun d => m.imports.any (·.declaration? == some d)) = ds := h.present.symm
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
      mem, memEq, active, make]
    rw [forIn_array_unit_ok #[ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.naturalLowName, ResidentBigNumeric.naturalHighName] _ (fun n hn => by
        have hn' := required n hn
        simp only [hn', ↓reduceIte]; rfl)]
    simp only [ite_self]
    rw [forIn_array_unit_ok ds _ (fun d hd => by
      obtain ⟨i, hi, hs⟩ := h.imports d hd
      change expectedSignature? d = _ at hs
      have nm : ResidentUSize.externalName d = plainExtName d := checks.extName (h.sub.subset hd)
      have owned := (checks.facts (h.sub.subset hd)).2.2.2.2.2.1.1
      obtain ⟨a, b, c⟩ := h.free _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp owned))
      simp only [hi, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
        beq_self_eq_true, ↓reduceIte, hs, signature_beq_refl, getElem!_pos #[i] 0 (by simp),
        List.getElem_toArray, List.getElem_cons_zero, nm, a, b, c, Bool.false_or,
        Bool.false_eq_true]; rfl)]
    dsimp only [Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    erw [run]
    rw [names, ← replace]
    exact congrArg Except.ok (module_eq_of_imports_mem m rfl mem.symm)
  change rlApplyStep false .usizeAvailable m = _
  unfold rlApplyStep rlTransform
  dsimp only
  erw [installed]
  rfl

theorem verified : table.Verified where
  checks := checks
  providers := providers
  run := fun m ds callers h run _ _ => install m ds callers h run

def usize : SuiteCatalog :=
  InlineFamily.Table.catalog verified (by decide +kernel)

def withUSize : SuiteCatalog :=
  SuiteCatalog.join HashNameCoverage.withName usize (by decide +kernel)

end USizeCoverage
end Fir.Compiler.LinkCoverageGeneral

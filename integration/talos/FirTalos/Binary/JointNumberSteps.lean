module

public import FirTalos.Binary.DecideTail
public import Fir.LeanIR.CoreBodiesStrings
public import FirTalos.Binary.JointHelpers
public import FirTalos.Binary.LinkerNatArith
public import FirTalos.Binary.NatDecisionContract
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentFallback
import all Fir.Wasm.Emit.ResidentFixedWidth
import all Fir.Wasm.Emit.ResidentFloat
import all Fir.Wasm.Emit.ResidentHash
import all Fir.Wasm.Emit.ResidentName
import all Fir.Wasm.Emit.ResidentNatArithmetic
import all Fir.Wasm.Emit.ResidentNatMod
import all Fir.Wasm.Emit.ResidentNatShift
import all Fir.Wasm.Emit.ResidentPlatform
import all Fir.Wasm.Emit.ResidentRuntime
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentUSize
import all Fir.Wasm.Emit.ResidentBigNumeric
import all Fir.Wasm.Emit.ResidentByteArray
import all Fir.Wasm.Emit.ResidentNumeric
import all Fir.Wasm.Emit.ResidentString
import all FirTalos.Binary.LinkerStringRead
import all FirTalos.Binary.NatDecisionContract

/-!
# The linker part of the number helpers

Fourteen primitives on naturals and integers take two steps of the linker.
`.numericAvailable` replaces the call by a call of a provisional helper, which is
not final code. The next step, `.bigNumeric`, replaces that by the final code:

* naturals: `add`, `sub`, `decEq`, `decLt`, `decLe`,
* integers: `ofNat`, `natAbs`, `neg`, `negSucc`, `add`, `sub`, `decEq`, `decLt`, `decLe`.

So `HelperInstalled.of_steps` does not apply, and `NumberCode.installed` fills the
field `installed` of an entry.

## How to add a family

`JointNatDecision.lean` is the example. Choose three things:

* `Own n`: the names of your family.
* `code n`: the final code of a call of `n`.
* `helper n f`: `f` is the function that this code calls.

Then prove `NumberCode Own code helper`. It has three fields:

1. `numeric`: each name is one of the fourteen. `decide +kernel` does it for a
   concrete name.
2. `final`: `code n` is what the linker puts there. `final_int` says that this is one
   call of `ResidentBigNumeric.externalName n` for an integer primitive. For the
   naturals it is inline code: `final_natAdd`, `final_natSub`, and `Decision.code`.
3. `has`: the helper of each name, that the code calls nothing else, and that the
   helper is `Rooted` after `.bigNumeric`. That is, it is in the module, all functions
   that it reaches are there, and its name is a helper name.
   `bigNumeric_step_installs_all` in `LinkerNatArith.lean` says that all functions of
   the family are there. For the calls, see `decisionHelpers_group`.

The order of the two steps, all other steps and the import check are done here.
Inline code has scratch locals, so an entry with inline code also has to fill
`scratch` and `reserved`. `Decision.reserved` shows how.

This file is about the linker only. For the arguments, `Decision.canonical` says that
every related natural or integer passes the validators, so no entry needs a premise
about them.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.Number

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.HelperExports (Post)
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps isTailCallStep)
open private CodeSlots.refl CodeSlots.trans CodeSlots.append CodeSlots.of_track CodeSlots.of_map
  from FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.NatDecisionContract (CodeSlots)
open FirTalos.Binary.NatDecisionContract (HasExtImport)

section Keeps
open Fir.Wasm.Emit.ResidentString (internalizeSelected)
open private checkedCalls from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected trustedCalls)
open private getTag_slots_id isShared_slots_id getObjTagNat_slots_id readProj_slots_id
  closureProj_slots_id closureMatch_slots_id allocator_slots_id constructors_slots_id
  literals_slots_id partialApps_slots_id setters_slots_id tagSetters_slots_id
  inc_slots_id releases_slots_id scalarBox_slots_id bigNumeric_slots_id natArith_slots_id fixedWidth_slots_id
  hash_slots_id name_slots_id fallbacks_slots_id fallbacksAvailable_slots_id
  floatStrict_slots_id floatAvailable_slots_id arraysStrict_slots_id arraysTrustedStrict_slots_id
  arraysAvailable_slots_id arraysTrustedAvailable_slots_id natModStrict_slots_id
  natModAvailable_slots_id natShift_slots_id platform_slots_id usize_slots_id
  string_selected_slots byteArray_selected_slots not_contains_filter not_contains_of_not_mem
  from FirTalos.Binary.LinkerStringRead

/-- A step other than the two of the numbers may replace the call. -/
def otherFamilies (n : Name) : Bool :=
  n == ResidentNatMod.declaration ||
  n == ResidentPlatform.declaration ||
  n == ResidentName.declaration ||
  n == ResidentNatShift.declaration ||
  n == ResidentNatShift.log2Declaration ||
  ResidentScalarBox.externalDeclarations.contains n ||
  ResidentNatArithmetic.externalDeclarations.contains n ||
  ResidentFixedWidth.externalDeclarations.contains n ||
  ResidentHash.externalDeclarations.contains n ||
  ResidentFallback.externalDeclarations.contains n ||
  ResidentFloat.externalDeclarations.contains n ||
  ResidentArray.externalDeclarations.contains n ||
  ResidentArray.availableExternalDeclarations.contains n ||
  ResidentUSize.externalDeclarations.contains n ||
  ResidentString.externalDeclarations.contains n ||
  ResidentString.availableExternalDeclarations.contains n ||
  ResidentByteArray.externalDeclarations.contains n ||
  (ResidentRuntime.callSiteRewrites.any fun x => x.target == .declaration n) ||
  (ResidentNatArithmetic.callSiteRewrites.any fun x => x.target == .declaration n) ||
  (ResidentArray.trustedCallSiteRewrites.any fun x => x.target == .declaration n) ||
  (ResidentNatShift.callSiteRewrites.any fun x => x.target == .declaration n) ||
  (ResidentUSize.callSiteRewrites.any fun x => x.target == .declaration n)

/-- Every step but the two of the numbers leaves the calls alone. -/
theorem step_keeps {n : Name} (flat : ∀ s, n ≠ .str .anonymous s) (out : otherFamilies n = false)
    {s : ResidentLinker.Step} (nc : s ≠ .cacheSets) (light : isTailCallStep s = false)
    (strict : s ≠ .numericStrict) (available : s ≠ .numericAvailable) (m : FwModule) :
    Post (fun y => Slots n n m.functions y.functions) (applyStep false s m) := by
  simp only [otherFamilies, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at out
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mod, plat⟩, name_⟩, shiftR⟩, log2⟩, box⟩, arith⟩, fixed⟩, hash⟩, fall⟩, float⟩, arr⟩, arrAv⟩, usize⟩, str⟩, strAv⟩, bytes⟩, rtC⟩, arithC⟩, arrC⟩, shiftC⟩, usizeC⟩ := out
  have notIn {a : Array Name} (h : a.contains n = false) : n ∉ a.toList := fun mem => by
    rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp mem)] at h; cases h
  have away {a : Array ResidentCallSite.Rewrite} (h : (a.any fun x => x.target == .declaration n) = false) :
      ∀ x ∈ a.toList, x.target ≠ .declaration n := fun x mem eq => by
    have hit : (a.any fun x => x.target == .declaration n) = true :=
      Array.any_eq_true'.mpr ⟨x, Array.mem_toList_iff.mp mem, beq_iff_eq.mpr eq⟩
    rw [h] at hit; cases hit
  have box := notIn box
  have arith := notIn arith
  have fixed := notIn fixed
  have hash := notIn hash
  have fall := notIn fall
  have float := notIn float
  have arr := notIn arr
  have arrAv := notIn arrAv
  have usize := notIn usize
  have str := notIn str
  have strAv := notIn strAv
  have bytes := notIn bytes
  have rtC := away rtC
  have arithC := away arithC
  have arrC := away arrC
  have shiftC := away shiftC
  have usizeC := away usizeC
  cases s with
  | cacheSets => exact absurd rfl nc
  | directSelfTailCallsRequired => simp [isTailCallStep] at light
  | directSelfTailCallsAvailable => simp [isTailCallStep] at light
  | numericStrict => exact absurd rfl strict
  | numericAvailable => exact absurd rfl available
  | getTag => unfold applyStep; dsimp only; exact HelperExports.transform_post (getTag_slots_id rtC m)
  | isShared => unfold applyStep; dsimp only; exact HelperExports.transform_post (isShared_slots_id m)
  | getObjTagNatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (getObjTagNat_slots_id m)
  | readProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (readProj_slots_id m)
  | closureProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureProj_slots_id m)
  | closureMatches => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureMatch_slots_id m)
  | allocator => unfold applyStep; dsimp only; exact HelperExports.transform_post (allocator_slots_id m)
  | constructors => unfold applyStep; dsimp only; exact HelperExports.transform_post (constructors_slots_id m)
  | immediateNaturals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
  | stringLiterals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
  | partialApplications => unfold applyStep; dsimp only; exact HelperExports.transform_post (partialApps_slots_id m)
  | setters => unfold applyStep; dsimp only; exact HelperExports.transform_post (setters_slots_id m)
  | tagSetters => unfold applyStep; dsimp only; exact HelperExports.transform_post (tagSetters_slots_id m)
  | increments => unfold applyStep; dsimp only; exact HelperExports.transform_post (inc_slots_id m)
  | releases => unfold applyStep; dsimp only; exact HelperExports.transform_post (releases_slots_id m)
  | scalarBoxesAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (scalarBox_slots_id box m _)
  | bigNumeric => unfold applyStep; dsimp only; exact HelperExports.transform_post (bigNumeric_slots_id flat m)
  | natArithmeticAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natArith_slots_id arith arithC m)
  | fixedWidthAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id fixed m)
  | hashAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id hash m)
  | nameAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id name_ m)
  | fallbacks => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id fall m)
  | fallbacksAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id fall m)
  | floatStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id float m)
  | floatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id float m)
  | arraysStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysStrict_slots_id arr arrC m)
  | arraysTrustedStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedStrict_slots_id arr arrC m)
  | arraysAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysAvailable_slots_id arrAv arrC m)
  | arraysTrustedAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedAvailable_slots_id arrAv arrC m)
  | natModStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModStrict_slots_id mod m)
  | natModAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModAvailable_slots_id mod m)
  | natShiftAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natShift_slots_id shiftR log2 shiftC m)
  | platformAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id plat m)
  | usizeAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id usize usizeC m)
  | byteArraysAvailable =>
    intro y hy
    unfold applyStep at hy; dsimp only at hy
    have hy := CompiledAbi.mapError_ok hy
    unfold ResidentByteArray.internalizeAvailable at hy; dsimp only at hy
    split at hy
    · cases hy; exact .refl _ _
    · have ⟨mid, first, sel⟩ : ∃ mid, Slots n n m.functions mid.functions ∧ internalizeSelected mid
          (ResidentByteArray.externalDeclarations.filter fun d => m.imports.any (·.declaration? == some d)) checkedCalls false = .ok y := by
        split at hy
        · obtain ⟨mid, eq, sel⟩ := Linker.bind_ok hy; cases eq; exact ⟨m, .refl _ _, sel⟩
        · obtain ⟨mid, eq, sel⟩ := Linker.bind_ok hy
          exact ⟨mid, scalarBox_slots_id box m #[.unbox .uint8] mid (CompiledAbi.mapError_ok eq), sel⟩
      have rows := byteArray_selected_slots (n := n) mid _ checkedCalls y sel
      rw [not_contains_filter bytes] at rows
      exact first.trans rows
  | byteArraysTrustedAvailable =>
    intro y hy
    unfold applyStep at hy; dsimp only at hy
    have hy := CompiledAbi.mapError_ok hy
    unfold ResidentByteArray.internalizeAvailableTrusted at hy; dsimp only at hy
    split at hy
    · cases hy; exact .refl _ _
    · have ⟨mid, first, sel⟩ : ∃ mid, Slots n n m.functions mid.functions ∧ internalizeSelected mid
          (ResidentByteArray.externalDeclarations.filter fun d => m.imports.any (·.declaration? == some d)) trustedCalls false = .ok y := by
        split at hy
        · obtain ⟨mid, eq, sel⟩ := Linker.bind_ok hy; cases eq; exact ⟨m, .refl _ _, sel⟩
        · obtain ⟨mid, eq, sel⟩ := Linker.bind_ok hy
          exact ⟨mid, scalarBox_slots_id box m #[.unbox .uint8] mid (CompiledAbi.mapError_ok eq), sel⟩
      have rows := byteArray_selected_slots (n := n) mid _ trustedCalls y sel
      rw [not_contains_filter bytes] at rows
      exact first.trans rows
  | stringOperations =>
    intro y hy
    unfold applyStep at hy; dsimp only at hy
    have rows := string_selected_slots (n := n) box m ResidentString.externalDeclarations y (CompiledAbi.mapError_ok hy)
    rwa [not_contains_of_not_mem str] at rows
  | stringOperationsAvailable =>
    intro y hy
    unfold applyStep at hy; dsimp only at hy
    have hy := CompiledAbi.mapError_ok hy
    unfold ResidentString.internalizeAvailable at hy; dsimp only at hy
    split at hy
    · cases hy; exact .refl _ _
    · have rows := string_selected_slots (n := n) box m _ y hy
      rwa [not_contains_filter strAv] at rows

end Keeps

open private rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentNumeric in
/-- Without an import of the name, `.numericAvailable` leaves the call alone too. -/
theorem numeric_keeps {n : Name} {m : FwModule} (absent : ¬ HasExtImport m n) :
    Post (fun y => CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions y.functions)
      (applyStep false .numericAvailable m) := by
  have no : (ResidentNumeric.externalDeclarations.filter fun d => m.imports.any (·.declaration? == some d)).contains n = false := by
    rw [Bool.eq_false_iff]
    intro mem
    exact absent (Array.mem_filter.mp (Array.contains_iff_mem.mp mem)).2
  unfold applyStep
  refine HelperExports.transform_post ?_
  unfold ResidentNumeric.internalizeAvailable rewriteFunction
  simp only [Bool.false_eq_true, ↓reduceIte]
  post
  exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.of_map (srcCode := [.call (.declaration n)])
        (dstCode := [.call (.declaration n)]) (φ := rewriteInstruction _)
        (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
        (fun l => by simp only [rewriteInstruction, Instruction.mapCalls, List.map_cons, List.map_nil]; rw [no]; rfl) m.functions))

/-! ## The order of the two steps -/

/-- `.bigNumeric` directly follows `.numericAvailable`, and the strict step does not occur. -/
def Paired : List ResidentLinker.Step → Prop
  | [] => True
  | s :: ss => s ≠ .numericStrict ∧ (s = .numericAvailable → ss.head? = some .bigNumeric) ∧ Paired ss

theorem Paired.suffix {ss : List ResidentLinker.Step} : ∀ {xs}, Paired (xs ++ ss) → Paired ss
  | [], h => h
  | _ :: xs, h => Paired.suffix (xs := xs) h.2.2

/-- `Paired`, closed, so that the unifier does not unfold a policy. -/
structure Ordered (ss : List ResidentLinker.Step) : Prop where
  paired : Paired ss

theorem ordered_invariant : PlanInvariant (fun ss _ => Ordered ss) where
  probe h := h
  step _ h _ := ⟨h.paired.2.2⟩
  tails _ _ h := ⟨h.paired.2.2⟩
  plan _ h _ := ⟨h.paired.suffix⟩

theorem policy_ordered (art : BinaryArtifact) (entries : Array Name) :
    Ordered (Linker.artifactFrontPolicy art entries).steps.toList := by
  constructor
  simp only [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.availableCommonSteps,
    ResidentLinker.commonSteps, Array.toList_append, Array.toList_filter]
  cases getTag : (prepare art.source).runtimeOperations.contains .getTag <;>
    cases shared : (prepare art.source).runtimeOperations.contains .isShared <;>
      simp_all [List.filter, ResidentLinker.closedApplicationFamilySteps, Paired]

/-! ## What the two steps do -/

section Two
open private natDecisionCallSiteRewriteFor from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (natAddCallSiteRewriteFor natSubCallSiteRewriteFor)
open Fir.Wasm.Emit.ResidentBigNumeric (internalCallSiteRewrites replacementNames)
open private CodeSlots.of_callSite_rewrite numExtName_2 numExtName_intNatAbs
  numExtName_intSub numExtName_intAdd numExtName_natAdd numExtName_natSub numExtName_natDecEq numExtName_natDecLt
  numExtName_natDecLe numExtName_intDecEq numExtName_intDecLt numExtName_intDecLe numExtName_intNegSucc
  numExtName_intNeg from FirTalos.Binary.NatDecisionContract

theorem extName_intOfNat : ResidentNumeric.externalName `Int.ofNat = Name.mkSimple "fir_ext_Int_ofNat" :=
  numExtName_2 "Int" "ofNat" (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The provisional names, in the order of the declarations. -/
theorem extName_all : ResidentNumeric.externalDeclarations.toList.map ResidentNumeric.externalName =
    ["fir_ext_Int_ofNat", "fir_ext_Int_decLt", "fir_ext_Int_natAbs", "fir_ext_Int_sub", "fir_ext_Nat_add",
      "fir_ext_Nat_decEq", "fir_ext_Nat_sub", "fir_ext_Int_add", "fir_ext_Nat_decLt", "fir_ext_Nat_decLe",
      "fir_ext_Int_negSucc", "fir_ext_Int_neg", "fir_ext_Int_decEq", "fir_ext_Int_decLe"].map Name.mkSimple := by
  have all : ResidentNumeric.externalDeclarations.toList =
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub,
       `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := by rfl
  rw [all]
  simp only [List.map_cons, List.map_nil, extName_intOfNat, numExtName_intDecLt, numExtName_intNatAbs,
    numExtName_intSub, numExtName_natAdd, numExtName_natDecEq, numExtName_natSub, numExtName_intAdd,
    numExtName_natDecLt, numExtName_natDecLe, numExtName_intNegSucc, numExtName_intNeg, numExtName_intDecEq,
    numExtName_intDecLe]

theorem extName_nodup : (ResidentNumeric.externalDeclarations.toList.map ResidentNumeric.externalName).Nodup := by
  rw [extName_all]
  exact List.Nodup.map (fun a b same => by injection same) (by decide)

private theorem get_fold (key val : Name → Name) {n : Name} : ∀ (l : List Name) (init : Std.HashMap Name Name),
    (l.map key).Nodup → n ∈ l ∨ (init.get? (key n) = some (val n) ∧ key n ∉ l.map key) →
      (l.foldl (fun names d => names.insert (key d) (val d)) init).get? (key n) = some (val n)
  | [], _, _, h => (h.resolve_left List.not_mem_nil).1
  | d :: l, init, nodup, h => by
    rw [List.map_cons, List.nodup_cons] at nodup
    rw [List.foldl_cons]
    refine get_fold key val l _ nodup.2 ?_
    rcases h with mem | ⟨old, no⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr ⟨by rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self], nodup.1⟩
      · exact .inl mem
    · rw [List.map_cons, List.mem_cons, not_or] at no
      refine .inr ⟨?_, no.2⟩
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      simpa [Ne.symm no.1] using old

theorem replaced {n : Name} (mem : n ∈ ResidentNumeric.externalDeclarations) :
    replacementNames.get? (ResidentNumeric.externalName n) = some (ResidentBigNumeric.externalName n) := by
  unfold replacementNames
  rw [← Array.foldl_toList]
  exact get_fold _ _ _ _ extName_nodup (.inl (Array.mem_toList_iff.mpr mem))

/-- The code that `.bigNumeric` puts in place of the provisional call. -/
def FinalCode (n : Name) (p : List Ins) : Prop :=
  match internalCallSiteRewrites.find? (·.target == .declaration (ResidentNumeric.externalName n)) with
  | some r => r.body = p
  | none => p = [.call (.declaration (ResidentBigNumeric.externalName n))]

/-- The integer primitives have no inline code. -/
theorem final_int {n : Name} (mem : n ∈ ResidentNumeric.externalDeclarations) (int : n.getPrefix = `Int) :
    FinalCode n [.call (.declaration (ResidentBigNumeric.externalName n))] := by
  have all : ResidentNumeric.externalDeclarations.toList =
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub,
       `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := by rfl
  rw [← Array.mem_toList_iff, all] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd int (by rw [Fir.LeanIR.CoreBodies.getPrefix_str]; decide_names)
    | simp [FinalCode, internalCallSiteRewrites, natDecisionCallSiteRewriteFor, natAddCallSiteRewriteFor,
        natSubCallSiteRewriteFor, extName_intOfNat, numExtName_intDecLt, numExtName_intNatAbs, numExtName_intSub,
        numExtName_natAdd, numExtName_natDecEq, numExtName_natSub, numExtName_intAdd, numExtName_natDecLt,
        numExtName_natDecLe, numExtName_intNegSucc, numExtName_intNeg, numExtName_intDecEq, numExtName_intDecLe]

theorem final_natAdd :
    FinalCode `Nat.add (natAddCallSiteRewriteFor `Nat.add (ResidentBigNumeric.externalName `Nat.add)).body := by
  simp [FinalCode, internalCallSiteRewrites, natAddCallSiteRewriteFor]

theorem final_natSub :
    FinalCode `Nat.sub (natSubCallSiteRewriteFor `Nat.sub (ResidentBigNumeric.externalName `Nat.sub)).body := by
  simp [FinalCode, internalCallSiteRewrites, natAddCallSiteRewriteFor, natSubCallSiteRewriteFor,
    numExtName_natAdd, numExtName_natSub]

open private rewriteInstruction rewriteFunction from Fir.Wasm.Emit.ResidentNumeric in
/-- The first step, for an imported name. -/
theorem numeric_first {n : Name} (mem : n ∈ ResidentNumeric.externalDeclarations) {m out : FwModule}
    (imported : HasExtImport m n) (ok : applyStep false .numericAvailable m = .ok out) :
    CodeSlots [.call (.declaration n)] [.call (.declaration (ResidentNumeric.externalName n))]
      m.functions out.functions := by
  have yes : (ResidentNumeric.externalDeclarations.filter fun d => m.imports.any (·.declaration? == some d)).contains n = true :=
    Array.contains_iff_mem.mpr (Array.mem_filter.mpr ⟨mem, imported⟩)
  have post_ : Post (fun out => CodeSlots [.call (.declaration n)]
      [.call (.declaration (ResidentNumeric.externalName n))] m.functions out.functions)
      (ResidentNumeric.internalizeAvailable m false) := by
    unfold ResidentNumeric.internalizeAvailable rewriteFunction
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.of_map (srcCode := [.call (.declaration n)])
          (dstCode := [.call (.declaration (ResidentNumeric.externalName n))]) (φ := rewriteInstruction _)
          (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
          (fun l => by simp only [rewriteInstruction, Instruction.mapCalls, List.map_cons, List.map_nil]; rw [yes]; rfl) m.functions))
  unfold applyStep at ok
  exact post_ out (CompiledAbi.transform_ok ok)

open private rewriteInstruction from Fir.Wasm.Emit.ResidentBigNumeric in
open Fir.Wasm.Emit.ResidentBigNumeric (rewriteFunction) in
/-- The second step. -/
theorem numeric_second {n : Name} (mem : n ∈ ResidentNumeric.externalDeclarations) {p : List Ins}
    (final : FinalCode n p) (calls : Calls (fun k => isHelper k = true) p) {m out : FwModule}
    (ok : applyStep false .bigNumeric m = .ok out) :
    CodeSlots [.call (.declaration (ResidentNumeric.externalName n))] p m.functions out.functions := by
  have post_ : Post (fun out => CodeSlots [.call (.declaration (ResidentNumeric.externalName n))] p
      m.functions out.functions) (ResidentBigNumeric.internalize m false) := by
    unfold ResidentBigNumeric.internalize
    simp only [Bool.false_eq_true, ↓reduceIte]
    post
    · have site := CompiledAbi.mapError_ok (by assumption : Except.mapError _
        (ResidentCallSite.rewriteModuleFunctions internalCallSiteRewrites m) = .ok _)
      unfold FinalCode at final
      split at final
      · next r found =>
        exact CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans
          (CodeSlots.of_callSite_rewrite (by rw [found]; exact final) site)
          (CodeSlots.of_track calls (Track.map (W := fun _ => False) big_rewrites))))
      · next found =>
        subst final
        refine CodeSlots.append _ (CodeSlots.append _ (CodeSlots.trans
          (CodeSlots.of_callSite_rewrite (dstCode := [.call (.declaration (ResidentNumeric.externalName n))])
            (by rw [found]) site) ?_))
        have got := replaced mem
        rw [Std.HashMap.get?_eq_getElem?] at got
        unfold rewriteFunction
        exact CodeSlots.of_map (φ := rewriteInstruction replacementNames)
          (fun l b => ⟨_, by rw [rewriteInstruction, Instruction.mapCalls]⟩)
          (fun l => by simp [rewriteInstruction, Instruction.mapCalls, got]) _
  unfold applyStep at ok
  exact post_ out (CompiledAbi.transform_ok ok)

end Two

theorem numeric_flat {n : Name} (mem : n ∈ ResidentNumeric.externalDeclarations) (s : String) : n ≠ .str .anonymous s := by
  rintro rfl
  have all : ResidentNumeric.externalDeclarations.toList =
      [`Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq, `Nat.sub,
       `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg, `Int.decEq, `Int.decLe] := by rfl
  rw [← Array.mem_toList_iff, all] at mem
  simp at mem

private theorem target_beq_eq (t : CallTarget) (n : Name) :
    (t == .declaration n) = DecideNames.sameTarget t (.declaration n) := by
  cases t with
  | declaration a => exact (show _ = (a == n) by rfl).trans (DecideNames.name_beq_eq a n)
  | runtime op => rfl

theorem numeric_others {n : Name} (mem : n ∈ ResidentNumeric.externalDeclarations) : otherFamilies n = false := by
  have all : ResidentNumeric.externalDeclarations.toList.all (fun n => !otherFamilies n) = true := by
    simp only [otherFamilies, ← Array.any_toList, target_beq_eq]; decide_names
  simpa using List.all_eq_true.mp all _ (Array.mem_toList_iff.mpr mem)

/-! ## The facts of one family -/

/-- What a family of number helpers has to prove for the linker. -/
structure NumberCode (Own : Name → Prop) (code : Name → List Ins) (helper : Name → FwFunction → Prop) : Prop where
  numeric : ∀ {n}, Own n → n ∈ ResidentNumeric.externalDeclarations
  final : ∀ {n}, Own n → FinalCode n (code n)
  has : ∀ {n}, Own n → ∃ f, helper n f ∧ Calls (fun k => k = f.name) (code n) ∧
    ∀ {m out}, applyStep false .bigNumeric m = .ok out → Rooted out.functions f

variable {Own : Name → Prop} {code : Name → List Ins} {helper : Name → FwFunction → Prop}

/-- What a batch does to one name: nothing, or the final code. -/
theorem NumberCode.batch (facts : NumberCode Own code helper) {n : Name} (own : Own n) {ss : List ResidentLinker.Step}
    (closed : ∀ s ∈ ss.head?, s = .cacheSets ∨ isTailCallStep s = true) :
    ∀ (xs : List ResidentLinker.Step), (∀ s ∈ xs, s ≠ .cacheSets ∧ isTailCallStep s = false) → Paired (xs ++ ss) →
      ∀ {m out}, applySteps false xs m = .ok out →
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∨
        CodeSlots [.call (.declaration n)] (code n) m.functions out.functions ∧
          ∃ f, helper n f ∧ Rooted out.functions f ∧ Calls (fun k => k = f.name) (code n)
  | [], _, _, m, out, ok => by
    rw [applySteps] at ok; cases ok
    exact .inl (CodeSlots.refl _ _)
  | s :: xs, all, pair, m, out, ok => by
    have run : (applyStep false s m >>= applySteps false xs) = .ok out := ok
    obtain ⟨a, first, after⟩ := Linker.bind_ok run
    clear run ok
    obtain ⟨nc, light⟩ := all s (by simp)
    have rest : ∀ t ∈ xs, t ≠ .cacheSets ∧ isTailCallStep t = false := fun t mem => all t (List.mem_cons_of_mem _ mem)
    -- the call survives this step
    have go (keep : CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions a.functions) :
        CodeSlots [.call (.declaration n)] [.call (.declaration n)] m.functions out.functions ∨
        CodeSlots [.call (.declaration n)] (code n) m.functions out.functions ∧
          ∃ f, helper n f ∧ Rooted out.functions f ∧ Calls (fun k => k = f.name) (code n) := by
      rcases NumberCode.batch facts own closed xs rest pair.2.2 after with h | ⟨h, more⟩
      · exact .inl (CodeSlots.trans keep h)
      · exact .inr ⟨CodeSlots.trans keep h, more⟩
    by_cases av : s = .numericAvailable
    · subst av
      by_cases imported : HasExtImport m n
      · -- the next step is in the same batch
        have next := pair.2.1 rfl
        cases xs with
        | nil => exact absurd (closed _ next) (by simp [isTailCallStep])
        | cons t ys =>
          obtain rfl : t = .bigNumeric := by simpa using next
          have ok : (applyStep false .bigNumeric a >>= applySteps false ys) = .ok out := after
          obtain ⟨b, second, ok⟩ := Linker.bind_ok ok
          obtain ⟨f, made, calls, root⟩ := facts.has own
          have track := steps_track (W := fun _ => False) ys
            (fun t mem => ⟨(rest t (List.mem_cons_of_mem _ mem)).2, fun _ h => h.elim⟩) b out ok
          have root := root second
          refine .inr ⟨CodeSlots.trans (CodeSlots.trans (numeric_first (facts.numeric own) imported first)
              (numeric_second (facts.numeric own) (facts.final own)
                (calls.imp (fun _ eq => by rw [eq]; exact root.helper) _) second))
            (CodeSlots.of_track (calls.imp (fun _ eq => by rw [eq]; exact root.helper) _) track),
            f, made, root.next track.stay track.names, calls⟩
      · exact go (numeric_keeps imported a first)
    · exact go (step_keeps (numeric_flat (facts.numeric own)) (numeric_others (facts.numeric own)) nc light pair.1 av m a first)

/-- **The linker part of a number family.** -/
def NumberCode.installed (facts : NumberCode Own code helper) :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ Own n)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ Own n ∧ helper n f ∧ p = code n ∧ fs = [f]) where
  Names _ ss _ := Ordered ss
  Real _ _ _ := True
  names _ := ordered_invariant
  real _ := .any
  start {_ entries art _ _ _} _ _ _ := ⟨policy_ordered art entries, trivial⟩
  batch := by
    rintro _ _ ⟨n, rfl, own⟩ xs ss m out whole pair ok
    rcases facts.batch own whole.closed xs whole.light pair.paired ok with keep | ⟨put, f, made, root, calls⟩
    · refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
      obtain ⟨g, there, slot⟩ := keep i f at_
      exact ⟨g, there, (slot cells).2⟩
    · refine ⟨_, .inr ⟨[f], ⟨n, f, rfl, own, made, rfl, rfl⟩, by simpa using root, by simpa using calls⟩, fun i f at_ cells => ?_⟩
      obtain ⟨g, there, slot⟩ := put i f at_
      exact ⟨g, there, (slot cells).2⟩
  finish := by
    rintro _ _ _ _ x _ ⟨n, f, _, _, _, _, rfl⟩ _ there
    exact there f rfl

end FirTalos.Linking.Joint.Number

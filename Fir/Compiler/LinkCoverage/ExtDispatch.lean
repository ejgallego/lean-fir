import Fir.Compiler.LinkCoverage.ExternalFamilyBase

/-!
# Shared import checks and early helper selection

The scalar box and numeric stages run before the ordinary family slots.
A declaration's route fixes the helper name, imported signature and
inline replacement used by both the probe and the final batch.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage Internal

theorem forIn_array_unit_ok {α ε : Type} (xs : Array α)
    (f : α → Except ε (ForInStep PUnit))
    (hf : ∀ x ∈ xs.toList, f x = pure (ForInStep.yield PUnit.unit)) :
    ForIn.forIn (m := Except ε) xs PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
  rw [← Array.forIn_toList]
  have go : ∀ (ls : List α), (∀ x ∈ ls, f x = pure (ForInStep.yield PUnit.unit)) →
      ForIn.forIn (m := Except ε) ls PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro hL; rw [List.forIn_cons, hL hd List.mem_cons_self]
        exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
  exact go xs.toList hf

theorem foldl_addUnique_nodup (xs : Array Name) (init : Array Name)
    (hInit : init.toList.Nodup) :
    (xs.foldl Fir.Wasm.addUnique init).toList.Nodup := by
  rw [← Array.foldl_toList]
  have go : ∀ (ls : List Name) (acc : Array Name), acc.toList.Nodup →
      (ls.foldl Fir.Wasm.addUnique acc).toList.Nodup := by
    intro ls; induction ls with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
        intro acc h; rw [List.foldl_cons]; apply ih
        unfold Fir.Wasm.addUnique
        cases hC : acc.contains hd with
        | true => simpa [hC] using h
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.nodup_append,
              List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
              List.mem_singleton, forall_eq]
            refine ⟨h, trivial, fun x hx hEq => ?_⟩
            subst hEq
            have hT : acc.contains x = true := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hx)
            rw [hT] at hC; cases hC
  exact go xs.toList init hInit

theorem foldl_addUnique_sub (xs : Array Name) (init : Array Name) :
    ∀ e ∈ init.toList, e ∈ (xs.foldl Fir.Wasm.addUnique init).toList := by
  rw [← Array.foldl_toList]
  have go : ∀ (ls : List Name) (acc : Array Name),
      ∀ e ∈ acc.toList, e ∈ (ls.foldl Fir.Wasm.addUnique acc).toList := by
    intro ls; induction ls with
    | nil => intro acc e he; exact he
    | cons hd tl ih =>
        intro acc e he; rw [List.foldl_cons]; apply ih
        unfold Fir.Wasm.addUnique
        cases hC : acc.contains hd with
        | true => simpa [hC] using he
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append]
            exact Or.inl he
  exact go xs.toList init

theorem foldl_addUnique_mem (xs : Array Name) (init : Array Name) :
    ∀ e ∈ (xs.foldl Fir.Wasm.addUnique init).toList, e ∈ init.toList ∨ e ∈ xs.toList := by
  rw [← Array.foldl_toList]
  have go : ∀ (ls : List Name) (acc : Array Name),
      ∀ e ∈ (ls.foldl Fir.Wasm.addUnique acc).toList, e ∈ acc.toList ∨ e ∈ ls := by
    intro ls; induction ls with
    | nil => intro acc e he; exact Or.inl he
    | cons hd tl ih =>
        intro acc e he; rw [List.foldl_cons] at he
        rcases ih (Fir.Wasm.addUnique acc hd) e he with hA | hTl
        · unfold Fir.Wasm.addUnique at hA
          cases hC : acc.contains hd with
          | true => simp only [hC, ↓reduceIte] at hA; exact Or.inl hA
          | false =>
              simp only [hC, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append,
                List.mem_singleton] at hA
              rcases hA with hIn | rfl
              · exact Or.inl hIn
              · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hTl)
  exact go xs.toList init

theorem simpleName_toString_facts {nm : Name}
    (hS : (match nm with
      | .str .anonymous s => (s != "") && isIdFirst s.front && s.toList.all isIdRest && (s.toList.take 4 == ['f', 'i', 'r', '_'])
      | _ => false) = true) :
    nm.toString.startsWith "fir_" = true ∧ nm.toString ≠ "memory" ∧ isFirSimpleName nm = true := by
  cases nm with
  | anonymous => cases hS
  | num _ _ => cases hS
  | str p s =>
      cases p with
      | str _ _ => cases hS
      | num _ _ => cases hS
      | anonymous =>
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hS
          have hTS := ExtNames.name_toString_simple hS.1.1.1 hS.1.1.2 hS.1.2
          have hSW := ExtNames.startsWith_fir_of_take4 hS.2
          have hFir : isFirSimpleName (.str .anonymous s) = true := by
            change "fir_".toList.isPrefixOf s.toList = true
            have hT4 := hS.2
            cases hL : s.toList with
            | nil => rw [hL] at hT4; cases hT4
            | cons c1 l1 =>
              cases l1 with
              | nil => rw [hL] at hT4; cases hT4
              | cons c2 l2 =>
                cases l2 with
                | nil => rw [hL] at hT4; cases hT4
                | cons c3 l3 =>
                  cases l3 with
                  | nil => rw [hL] at hT4; cases hT4
                  | cons c4 l4 =>
                    rw [hL] at hT4
                    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hT4
                    rcases hT4 with ⟨rfl, rfl, rfl, rfl⟩
                    rfl
          rw [hTS]
          exact ⟨hSW, (fun hEq => by rw [hEq] at hS; cases hS.2), hFir⟩

theorem module_eq_of_imports_mem (m : Fir.Wasm.Module) {i1 i2 : Array Fir.Wasm.Import}
    {fns : Array Function} {exps : Array Name} {rt : Array RuntimeOp} {mem1 mem2 : Option MemoryDecl}
    (hi : i1 = i2) (hm : mem1 = mem2) :
    ({ m with imports := i1, functions := fns, exports := exps, runtimeOperations := rt, memory := mem1 } : Fir.Wasm.Module) =
    { m with imports := i2, functions := fns, exports := exps, runtimeOperations := rt, memory := mem2 } := by
  rw [hi, hm]

theorem fallback_helperNames_eq : ResidentFallback.helperNames = #[`fir_ext_panicCore] := by
  apply Array.ext'
  simp only [ResidentFallback.helperNames, ResidentFallback.externalDeclarations,
    ResidentFallback.externalName, Array.toList_map, List.map_cons, List.map_nil]
  congr 1
  unfold ResidentNumeric.externalName
  rw [ExtNames.name_toString_simple (by decide +kernel) (by decide +kernel) (by decide +kernel),
    ExtNames.string_replace_dot_underscore]
  rfl

private theorem array_boundsFunctions_names (report? : Option Name) :
    ((ResidentArray.boundsFunctions report?).map (·.name)).toList =
      [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
       `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
  have hRaw : ((ResidentArray.boundsFunctions report?).map (·.name)).toList =
      [ResidentNumeric.externalName `Array.get!InternalBorrowed,
       ResidentNumeric.externalName `Array.get!Internal,
       ResidentNumeric.externalName `Array.set!,
       ResidentNumeric.externalName `Array.get!InternalBorrowed,
       ResidentNumeric.externalName `Array.get!Internal,
       ResidentNumeric.externalName `Array.set!] := by
    simp only [ResidentArray.boundsFunctions, Array.toList_map, Array.toList_flatMap,
      List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.append_nil, List.cons_append]
    rfl
  rw [hRaw]
  simp only [ResidentNumeric.externalName]
  rw [ExtNames.externalName_eq_plain (d := `Array.get!InternalBorrowed) (by decide +kernel),
    ExtNames.externalName_eq_plain (d := `Array.get!Internal) (by decide +kernel),
    ExtNames.externalName_eq_plain (d := `Array.set!) (by decide +kernel)]
  decide +kernel

theorem not_any_boundsFunctions_of_ne (report? : Option Name) (nm : Name)
    (h1 : nm ≠ `fir_ext_Array_get!InternalBorrowed) (h2 : nm ≠ `fir_ext_Array_get!Internal) (h3 : nm ≠ `fir_ext_Array_set!) :
    (!(ResidentArray.boundsFunctions report?).any (·.name == nm)) = true := by
  rw [Bool.not_eq_true', Array.any_eq_false]; intro i hi hEq
  have hMem : (ResidentArray.boundsFunctions report?)[i].name ∈
      ((ResidentArray.boundsFunctions report?).map (·.name)).toList := by
    rw [Array.toList_map]; exact List.mem_map.mpr ⟨_, Array.getElem_mem_toList hi, rfl⟩
  rw [array_boundsFunctions_names report?] at hMem
  have hNm := beq_iff_eq.mp hEq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with hE | hE | hE | hE | hE | hE <;> rw [hE] at hNm <;>
    first | exact h1 hNm.symm | exact h2 hNm.symm | exact h3 hNm.symm

namespace Early

abbrev numeric (d : Name) : Bool := ResidentNumeric.externalDeclarations.contains d

def box (d : Name) : Option Name :=
  if d == `UInt32.decEq then some ResidentScalarBox.uint32DecEqName else none

def lookup (d : Name) : Option Name :=
  if numeric d then some (ResidentBigNumeric.externalName d) else box d

def afterBox (xs : Array Fir.Wasm.Import) :=
  xs.filter (·.declaration? != some `UInt32.decEq)

def afterNumeric (xs : Array Fir.Wasm.Import) :=
  xs.filter (fun i => match i.declaration? with
    | some d => !numeric d
    | none => true)

theorem box_flat : SiteTable.flat (· == `UInt32.decEq) = true := by decide +kernel

theorem box_lookup : SiteTable.lookup `UInt32.decEq = none :=
  SiteTable.flat_lookup box_flat (by decide)

theorem before_box (s : ResidentLinker.Step) (decls : Array Name) :
    SiteTable.Before s decls box := by
  intro t ht r hr act
  have h := SiteTable.group_sub ht hr
  obtain ⟨d, eq⟩ := SiteTable.all_decl r h
  have hit := ((SiteTable.enabled_iff eq).mp act).2
  have off := SiteTable.flat_not box_flat (d := d) (List.mem_map.mpr ⟨r, h, eq⟩)
  simp [box, beq_eq_false_iff_ne.mp off] at hit

theorem box_empty (decls : Array Name) : plan2ProbeLocals decls box = #[] := by
  apply Array.ext'
  rw [plan2ProbeLocals, List.toList_toArray, List.flatMap_eq_nil_iff]
  intro s hs
  rw [SiteTable.portion_nil (before_box s decls) hs (Nat.le_refl _)]

theorem covers : SiteTable.covers .bigNumeric numeric = true := by decide +kernel

theorem before_later {s : ResidentLinker.Step} (decls : Array Name)
    (lt : SiteTable.rank .bigNumeric < SiteTable.rank s) :
    SiteTable.Before s decls lookup := by
  apply (before_box _ _).forward lt numeric ResidentBigNumeric.externalName
  intro t ht r hr d eq on
  exact beq_iff_eq.mp ((SiteTable.covers_eq covers ht hr eq).symm.trans on)

/-- Normal form for checking the big-number auxiliary name in the kernel. -/
def big (d : Name) : Name :=
  match d with
  | .str (.str .anonymous a) b => Name.mkSimple ("fir_big_ext_" ++ a ++ "_" ++ b)
  | _ => d

theorem big_eq {d : Name} (hd : numeric d = true) :
    ResidentBigNumeric.externalName d = big d := by
  have mem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd)
  rw [ResidentNumeric.externalDeclarations, Array.toList_append] at mem
  simp only [ResidentNumeric.requiredExternalDeclarations, ResidentNumeric.additionalExternalDeclarations,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  obtain ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o⟩ := lcRbnExtEval
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [a,b,c,e,f,g,h,i,j,k,l,m,n,o] <;> rfl

private def info (d : Name) : Bool :=
  decide (coreFamilyOfName d = 0) && d != rlRewriteProbeName && d != ResidentRuntime.getObjTagNatDeclaration &&
    d != `UInt32.decEq && d != `panicCore && d != ResidentPanicReport.appendName &&
    d != ResidentPanicReport.appendBoundsName && d != ResidentPanicReport.resetName &&
    !isFirSimpleName d && ExtNames.isTwoPartIdent d &&
    decide (coreFamilyOfName (ExtNames.plainExtName d) = 16) &&
    decide (coreFamilyOfName (big d) = 17) && isFirSimpleName (big d) &&
    (rbnReplLookup (ExtNames.plainExtName d) == big d) &&
    (ResidentLinker.residentSignature? d == ResidentNumeric.expectedSignature? d) &&
    ((ResidentNumeric.expectedSignature? d).any fun sig => !sig.params.isEmpty &&
      (rbnExtFnsLit.any fun f => f.name == big d && f.signature == sig))

structure Facts (d : Name) : Prop where
  safe : SafePlan1ExtName d
  noBox : d ≠ `UInt32.decEq
  noPanic : d ≠ `panicCore
  noWriters : d ≠ ResidentPanicReport.appendName ∧ d ≠ ResidentPanicReport.appendBoundsName ∧
    d ≠ ResidentPanicReport.resetName
  plain : isFirSimpleName d = false
  small : ResidentNumeric.externalName d = ExtNames.plainExtName d
  old : coreFamilyOfName (ResidentNumeric.externalName d) = 16
  final : coreFamilyOfName (ResidentBigNumeric.externalName d) = 17
  fir : isFirSimpleName (ResidentBigNumeric.externalName d) = true
  map : rbnReplLookup (ResidentNumeric.externalName d) = ResidentBigNumeric.externalName d
  agrees : ResidentLinker.residentSignature? d = ResidentNumeric.expectedSignature? d
  provider : ∀ sig, ResidentNumeric.expectedSignature? d = some sig → sig.params ≠ #[] ∧
    ∃ f ∈ plan2BigHelpers.toList, f.name = ResidentBigNumeric.externalName d ∧ f.signature = sig

theorem facts {d : Name} (hd : numeric d = true) : Facts d := by
  have packet : ResidentNumeric.externalDeclarations.toList.all info = true := by decide +kernel
  have h := List.all_eq_true.mp packet d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hd))
  simp only [info, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, and_assoc] at h
  obtain ⟨z, probe, tag, box, panic, append, bounds, reset, ext, two, old, final, fir, lookup, sig, imp⟩ := h
  have small : ResidentNumeric.externalName d = ExtNames.plainExtName d := ExtNames.externalName_eq_plain two
  have eq := big_eq hd
  refine ⟨⟨z, probe, tag⟩, box, panic, ⟨append, bounds, reset⟩, ext, small, small.symm ▸ old,
    eq.symm ▸ final, eq.symm ▸ fir, ?_, optSig_eq_of_beq _ _ sig, ?_⟩
  · rw [small, eq]; exact beq_iff_eq.mp lookup
  intro sg hs
  rw [hs] at imp
  have got : (!sg.params.isEmpty && (rbnExtFnsLit.any fun f => f.name == big d && f.signature == sg)) =
      true := imp
  rw [Bool.and_eq_true, Bool.not_eq_true'] at got
  obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp got.2
  rw [Bool.and_eq_true] at he
  refine ⟨fun h => by simp [h] at got, rbnExtFnsLit[i], ?_, (beq_iff_eq.mp he.1).trans eq.symm,
    sig_eq_of_beq _ _ he.2⟩
  rw [plan2BigHelpers, Array.toList_append]
  exact List.mem_append_right _ (Array.getElem_mem_toList hi)

theorem fir (d nm : Name) (h : lookup d = some nm) : isFirSimpleName nm = true := by
  unfold lookup at h; split at h
  · rename_i ho; cases h; exact (facts ho).fir
  unfold box at h; split at h
  · cases h; rfl
  · cases h

end Early

namespace ExtFamilySuite

/-- External declarations handled during the second planner batch.
The optional scalar helper has to be disjoint from the chosen families. -/
def planned (suite : ExtFamilySuite) (d : Name) : Prop :=
  suite.ownsDecl d = true ∨ Early.numeric d = true ∨
    d = `UInt32.decEq ∧ suite.ownsHelper ResidentScalarBox.uint32DecEqName = false

def dispatch (suite : ExtFamilySuite) (d : Name) : Option Name :=
  match suite.helperNameOf? d with
  | some n => some n
  | none => Early.lookup d

def reserved (suite : ExtFamilySuite) (n : Name) : Bool :=
  suite.ownsHelper n || n == ResidentScalarBox.uint32DecEqName

def Late (suite : ExtFamilySuite) (d : Name) (sig : Signature) : Prop :=
  ∃ s ∈ plan2AllExtSteps, ∃ fam, suite.familyFor s = some fam ∧
    fam.ownsDecl d = true ∧ fam.expectedSig d = some sig ∧ ResidentLinker.implements d sig = true

def Routed (suite : ExtFamilySuite) (d : Name) (sig : Signature) : Prop :=
  suite.Late d sig ∨
    (Early.numeric d = true ∧ ResidentNumeric.expectedSignature? d = some sig) ∨
    (d = `UInt32.decEq ∧ suite.ownsHelper ResidentScalarBox.uint32DecEqName = false ∧
      ResidentScalarBox.uint32DecEqSignature = sig)

variable {suite : ExtFamilySuite} {d : Name} {sig : Signature}

theorem planned.route (p : suite.planned d) (res : ResidentLinker.implements d sig = true) :
    suite.Routed d sig := by
  rcases p with slot | num | ⟨rfl, free⟩
  · obtain ⟨s, hs, f, hf, ho⟩ := (suite.ownsDecl_iff d).mp slot
    exact .inl ⟨s, hs, f, hf, ho, f.sigAgrees d sig ho res, res⟩
  · exact .inr (.inl ⟨num, (Early.facts num).agrees.symm.trans (optSig_eq_of_beq _ _ res)⟩)
  · have eq : ResidentLinker.residentSignature? `UInt32.decEq = some ResidentScalarBox.uint32DecEqSignature :=
      optSig_eq_of_beq _ _ (by decide +kernel)
    exact .inr (.inr ⟨rfl, free, Option.some.inj (eq.symm.trans (optSig_eq_of_beq _ _ res))⟩)

theorem reservedDisjoint (suite : ExtFamilySuite) {nm : Name} (h : suite.reserved nm = true) :
    coreFamilyOfName nm = 0 ∧ nm ≠ rlRewriteProbeName ∧ nm.toString ≠ "memory" ∧
    nm ∉ ResidentFallback.helperNames.toList ∧ nm ≠ ResidentPanicReport.appendName ∧
    nm ≠ ResidentPanicReport.appendBoundsName ∧ nm ≠ ResidentPanicReport.resetName ∧
    (∀ n, nm ≠ binaryName n) ∧ isFirSimpleName nm = true := by
  rw [reserved, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with own | rfl
  · exact suite.helperDisjoint own
  obtain ⟨pre, mem, fir⟩ := simpleName_toString_facts
    (nm := ResidentScalarBox.uint32DecEqName) (by decide +kernel)
  rw [fallback_helperNames_eq]
  refine ⟨by decide +kernel, by decide +kernel, mem, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, fir⟩
  intro n eq
  rw [eq, (Symbol.binaryName_separate n).2] at pre; cases pre

theorem unreserved (suite : ExtFamilySuite) {n : Name} (h : suite.reserved n = false) :
    suite.ownsHelper n = false ∧ n ≠ ResidentScalarBox.uint32DecEqName := by
  simpa [reserved] using h

theorem Routed.safe (p : suite.Routed d sig) : SafePlan1ExtName d := by
  rcases p with ⟨_, _, f, _, own, _⟩ | ⟨num, _⟩ | ⟨rfl, _, _⟩
  · exact f.declSafe d own
  · exact (Early.facts num).safe
  · unfold SafePlan1ExtName; decide +kernel

theorem Routed.free (p : suite.Routed d sig) : d ≠ ResidentScalarBox.uint32DecEqName := by
  intro eq
  subst d
  rcases p with ⟨_, _, _, _, _, _, res⟩ | ⟨num, _⟩ | ⟨he, _⟩
  · have no : ResidentLinker.residentSignature? ResidentScalarBox.uint32DecEqName = none :=
      optSig_eq_of_beq _ _ (by decide +kernel)
    cases no.symm.trans (optSig_eq_of_beq _ _ res)
  · cases ((show Early.numeric ResidentScalarBox.uint32DecEqName = false by
      decide +kernel).symm.trans num)
  · exact (by decide +kernel : ResidentScalarBox.uint32DecEqName ≠ `UInt32.decEq) he

theorem Routed.clean (p : suite.Routed d sig) :
    d ≠ `panicCore ∧ d ≠ ResidentPanicReport.appendName ∧
      d ≠ ResidentPanicReport.appendBoundsName ∧ d ≠ ResidentPanicReport.resetName := by
  rcases p with ⟨s, hs, f, hf, own, _⟩ | ⟨num, _⟩ | ⟨rfl, _, _⟩
  · obtain ⟨_, a,b,c,e,_⟩ := suite.declClean s f hs hf d own
    exact ⟨a,b,c,e⟩
  · exact ⟨(Early.facts num).noPanic, (Early.facts num).noWriters⟩
  · decide +kernel

theorem Routed.params (p : suite.Routed d sig) : sig.params ≠ #[] := by
  rcases p with ⟨_, _, f, _, own, eq, _⟩ | ⟨num, eq⟩ | ⟨_, _, rfl⟩
  · exact f.paramsNonEmpty d sig own eq
  · exact ((Early.facts num).provider sig eq).1
  · decide +kernel

theorem Routed.scalar (p : suite.Routed d sig) (eq : d = `UInt32.decEq) :
    suite.ownsHelper ResidentScalarBox.uint32DecEqName = false ∧
    ResidentScalarBox.uint32DecEqSignature = sig := by
  rcases p with ⟨s, hs, f, hf, own, _⟩ | ⟨num, _⟩ | ⟨_, h⟩
  · exact False.elim ((suite.declClean s f hs hf d own).1 eq)
  · exact False.elim ((Early.facts num).noBox eq)
  · exact h

theorem Routed.numeric (p : suite.Routed d sig) (num : Early.numeric d = true) :
    ResidentNumeric.expectedSignature? d = some sig := by
  rcases p with ⟨s, hs, f, hf, own, _⟩ | ⟨_, eq⟩ | ⟨eq, _⟩
  · exact False.elim ((suite.declClean s f hs hf d own).2.2.2.2.2.1
      (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp num)))
  · exact eq
  · exact False.elim ((Early.facts num).noBox eq)

theorem Routed.late (p : suite.Routed d sig) (noBox : d ≠ `UInt32.decEq)
    (noNum : Early.numeric d = false) : suite.Late d sig := by
  rcases p with late | ⟨num, _⟩ | ⟨eq, _⟩
  · exact late
  · rw [noNum] at num; cases num
  · exact False.elim (noBox eq)

theorem late_off {s f} (hs : s ∈ plan2AllExtSteps) (hf : suite.familyFor s = some f)
    (own : f.ownsDecl d = true) :
    d ≠ `UInt32.decEq ∧ Early.numeric d = false ∧ Early.lookup d = none := by
  have clean := suite.declClean s f hs hf d own
  have off : Early.numeric d = false := by
    simpa [Early.numeric] using clean.2.2.2.2.2.1
  exact ⟨clean.1, off, by simp only [Early.lookup, off, Bool.false_eq_true, ↓reduceIte,
    Early.box, beq_eq_false_iff_ne.mpr clean.1]⟩

theorem dispatch_late {s f} (hs : s ∈ plan2AllExtSteps) (hf : suite.familyFor s = some f)
    (own : f.ownsDecl d = true) : suite.dispatch d = some (f.helperNameOf d) := by
  rw [dispatch, suite.helperNameOf?_eq_some hs hf own]

theorem dispatch_early (suite : ExtFamilySuite) {nm : Name} (eq : Early.lookup d = some nm) :
    suite.dispatch d = some nm := by
  unfold dispatch
  cases h : suite.helperNameOf? d with
  | none => exact eq
  | some n =>
    have own : suite.ownsDecl d = true := by
      unfold helperNameOf? at h
      unfold ownsDecl
      generalize plan2AllExtSteps = steps at h ⊢
      induction steps with
      | nil => cases h
      | cons s xs ih =>
        rw [List.any_cons, Bool.or_eq_true]
        rw [List.findSome?_cons] at h
        cases e : suite.familyFor s with
        | none => right; simpa [e] using ih (by simpa [e] using h)
        | some f =>
          cases ho : f.ownsDecl d with
          | true => left; simp [ho]
          | false => right; exact ih (by simp only [e, ho, Bool.false_eq_true, ↓reduceIte] at h; exact h)
    obtain ⟨s, hs, f, hf, ho⟩ := (suite.ownsDecl_iff d).mp own
    rw [(late_off hs hf ho).2.2] at eq; cases eq

theorem dispatch_numeric (suite : ExtFamilySuite) (num : Early.numeric d = true) :
    suite.dispatch d = some (ResidentBigNumeric.externalName d) :=
  suite.dispatch_early (by simp only [Early.lookup, num, ↓reduceIte])

theorem dispatch_box (suite : ExtFamilySuite) :
    suite.dispatch `UInt32.decEq = some ResidentScalarBox.uint32DecEqName := by
  apply suite.dispatch_early
  have off : Early.numeric `UInt32.decEq = false := by decide +kernel
  rw [Early.lookup, off]; simp [Early.box]

theorem Routed.changed (p : suite.Routed d sig) : ∃ n, suite.dispatch d = some n ∧ n ≠ d := by
  rcases p with ⟨s, hs, f, hf, own, _⟩ | ⟨num, _⟩ | ⟨rfl, _, _⟩
  · exact ⟨_, dispatch_late hs hf own, (f.helperOfOwned _ own).2⟩
  · refine ⟨_, suite.dispatch_numeric num, ?_⟩
    intro he
    have old := (Early.facts num).final
    rw [he, (Early.facts num).safe.1] at old; cases old
  · exact ⟨_, suite.dispatch_box, by decide +kernel⟩

theorem Routed.inline (p : suite.Routed d sig) (st : ResidentLinker.Step) (hst : st ∈ plan2Batch.toList)
    (r : ResidentCallSite.Rewrite) (hr : r ∈ (rlCallSiteRewritesForStep st).toList)
    (ht : r.target = .declaration d) :
    suite.dispatch d = some (InlineProof.fallbackName d) ∧ sig = r.signature := by
  have all : r ∈ SiteTable.all.toList := by
    rw [SiteTable.all, Array.toList_flatMap]; exact List.mem_flatMap.mpr ⟨st, hst, hr⟩
  rcases p with ⟨s, hs, f, hf, own, eq, _⟩ | ⟨num, eq⟩ | ⟨rfl, _, _⟩
  · obtain ⟨_, hn, he⟩ := (suite.declClean s f hs hf d own).2.2.2.2.2.2.2.2.2 st hst r hr ht
    exact ⟨(dispatch_late hs hf own).trans (congrArg some hn), Option.some.inj (eq.symm.trans he)⟩
  · refine ⟨?_, ?_⟩
    · simp only [InlineProof.fallbackName, suite.dispatch_numeric num,
        show ResidentNumeric.externalDeclarations.contains d = true from num, ↓reduceIte]
    have check : SiteTable.all.toList.all (fun r => match r.target with
        | .declaration d => !Early.numeric d || (ResidentNumeric.expectedSignature? d == some r.signature)
        | _ => false) = true := by decide +kernel
    have valid := List.all_eq_true.mp check _ all
    rw [ht] at valid
    simp only [num, Bool.not_true, Bool.false_or] at valid
    exact Option.some.inj (eq.symm.trans (optSig_eq_of_beq _ _ valid))
  · have off := SiteTable.flat_not Early.box_flat (d := `UInt32.decEq) (List.mem_map.mpr ⟨r, all, ht⟩)
    cases off

/-- Imports presented to the first batch. In addition to the imports
handled by Plan 2, the runtime can install the object-tag function. -/
def BeforePlan (suite : ExtFamilySuite) (d : Name) (sig : Signature) : Prop :=
  suite.Routed d sig ∨ (d = TagCoverage.name ∧ sig = ResidentRuntime.getObjTagNatSignature)

theorem BeforePlan.routed (p : suite.BeforePlan d sig) (ne : d ≠ TagCoverage.name) :
    suite.Routed d sig := p.resolve_right (fun h => ne h.1)

theorem BeforePlan.admissible (p : suite.BeforePlan d sig)
    {m : Fir.Wasm.Module} (mem : m.memory = some ResidentRuntime.residentMemory) : TagCoverage.Admissible m d sig := by
  rcases p with route | ⟨rfl,rfl⟩
  · obtain ⟨z,np,ne⟩ := route.safe
    exact ⟨z,np,fun eq => False.elim (ne eq)⟩
  · exact ⟨TagCoverage.zero,TagCoverage.safe,fun _ => ⟨rfl,mem⟩⟩

theorem BeforePlan.zero (p : suite.BeforePlan d sig) : coreFamilyOfName d = 0 := by
  rcases p with route | ⟨rfl,_⟩
  · exact route.safe.1
  · exact TagCoverage.zero

theorem BeforePlan.clean (p : suite.BeforePlan d sig) :
    d ≠ `panicCore ∧ d ≠ ResidentPanicReport.appendName ∧
      d ≠ ResidentPanicReport.appendBoundsName ∧ d ≠ ResidentPanicReport.resetName := by
  rcases p with route | ⟨rfl,_⟩
  · exact route.clean
  · decide +kernel

theorem BeforePlan.params (p : suite.BeforePlan d sig) : sig.params ≠ #[] := by
  rcases p with route | ⟨_,rfl⟩
  · exact route.params
  · decide +kernel

theorem tag_free (suite : ExtFamilySuite) : suite.reserved TagCoverage.name = false := by
  rw [← Bool.not_eq_true]
  intro eq
  have fir := (suite.reservedDisjoint eq).2.2.2.2.2.2.2.2
  exact (by decide +kernel : isFirSimpleName TagCoverage.name ≠ true) fir

theorem tag_flat : SiteTable.flat (· == TagCoverage.name) = true := by decide +kernel

/-- At the input of the report installer, one import may still target
the report handler. The subsequent planner never sees that import. -/
def Report (suite : ExtFamilySuite) (d : Name) (sig : Signature) : Prop :=
  suite.BeforePlan d sig ∨ (d = `panicCore ∧ sig = ResidentPanicReport.panicFunction.signature)

theorem report_of_resident (h : suite.planned d ∨ d = TagCoverage.name ∨ d = `panicCore)
    (res : ResidentLinker.implements d sig = true) : suite.Report d sig := by
  rcases h with slot | rfl | rfl
  · exact .inl (.inl (slot.route res))
  · have eq : ResidentLinker.residentSignature? TagCoverage.name =
        some ResidentRuntime.getObjTagNatSignature := optSig_eq_of_beq _ _ (by decide +kernel)
    exact .inl (.inr ⟨rfl, Option.some.inj ((optSig_eq_of_beq _ _ res).symm.trans eq)⟩)
  · have eq : ResidentLinker.residentSignature? `panicCore =
        some ResidentPanicReport.panicFunction.signature := optSig_eq_of_beq _ _ (by decide +kernel)
    exact .inr ⟨rfl,Option.some.inj ((optSig_eq_of_beq _ _ res).symm.trans eq)⟩

theorem Report.params (p : suite.Report d sig) : sig.params ≠ #[] := by
  rcases p with route | ⟨_,rfl⟩
  · exact route.params
  · decide +kernel

theorem Report.clean (p : suite.Report d sig) :
    d ≠ ResidentPanicReport.appendName ∧ d ≠ ResidentPanicReport.appendBoundsName ∧
    d ≠ ResidentPanicReport.resetName := by
  rcases p with route | ⟨rfl,_⟩
  · exact route.clean.2
  · decide +kernel

theorem Report.panic (p : suite.Report `panicCore sig) :
    sig = ResidentPanicReport.panicFunction.signature := by
  rcases p with route | ⟨_,eq⟩
  · exact False.elim (route.clean.1 rfl)
  · exact eq

theorem Report.route (p : suite.Report d sig) (ne : d ≠ `panicCore) : suite.BeforePlan d sig :=
  p.resolve_right (fun h => ne h.1)

theorem panic_free (suite : ExtFamilySuite) : suite.reserved `panicCore = false := by
  rw [← Bool.not_eq_true]
  intro eq
  have fir := (suite.reservedDisjoint eq).2.2.2.2.2.2.2.2
  exact (by decide +kernel : isFirSimpleName `panicCore ≠ true) fir

end ExtFamilySuite

end Fir.Compiler.LinkCoverageGeneral

module

public import FirTalos.Binary.JointNumberSteps
public import FirTalos.Binary.JointNatDecision
public import FirTalos.Binary.LinkerNatArith
import all Fir.Wasm.Emit.ResidentBigNumeric
import all Fir.Wasm.Emit.ResidentLinker
import all FirTalos.Binary.LinkerNatArith

/-!
# Linker `NumberCode`, `installed`, `scratch`/`reserved`, and `free`/`falls` for `Nat` and `Int` arithmetic

Completes the linker side (`Number.NumberCode`, `NumberCode.installed`, inline
scratch reservation, and helper metadata) for the eight arithmetic/conversion
two-step number helpers (complementing the six decision helpers already closed
in `JointNatDecision.lean`):

* `Nat` arithmetic (`NatArith`): `Nat.add`, `Nat.sub` (with inline fast-path
  call-site rewrites and scratch-local reservation);
* `Int` arithmetic & conversions (`IntArith`): `Int.add`, `Int.sub`, `Int.neg`,
  `Int.natAbs`, `Int.ofNat`, `Int.negSucc` (direct calls to
  `ResidentBigNumeric.externalName n`, empty scratch locals);
* Combined (`AllArith`): all eight together.

Every helper is proved `Rooted` directly after `.bigNumeric` (using
`bigNumeric_step_installs_all` for `ResidentBigNumeric` internal helpers and
the `ResidentNumeric.helperNames` prerequisite check inside
`ResidentBigNumeric.internalize` for `naturalSum`, `makeNatural`, and
`makeInteger`), ready to snap straight into `HelperEntry` once allocating
`Served` lands.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.NumberArith

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Linking.Joint
open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (applyStep callSiteRewritesForStep)
open private natAddCallSiteBody natSubCallSiteBody inlineAddLeftLocal inlineAddRightLocal
  inlineAddPayloadLocal inlineAddResultLocal inlineSubLeftLocal inlineSubRightLocal
  inlineSubResultLocal boxImmediatePayload
  from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (natAddCallSiteRewriteFor natSubCallSiteRewriteFor)
open private residentBigNumeric_extName_eq isHelper_of_simple free_of_simple
  declCalls hasRuntimeCall calls_of_declCalls
  from FirTalos.Binary.LinkerNatArith
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

/-! ## Exact `ResidentBigNumeric.externalName` values for all 8 helpers -/

theorem bigExt_natAdd :
    ResidentBigNumeric.externalName `Nat.add = .mkSimple "fir_big_ext_Nat_add" :=
  residentBigNumeric_extName_eq "Nat" "add" "Nat_add"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bigExt_natSub :
    ResidentBigNumeric.externalName `Nat.sub = .mkSimple "fir_big_ext_Nat_sub" :=
  residentBigNumeric_extName_eq "Nat" "sub" "Nat_sub"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bigExt_intAdd :
    ResidentBigNumeric.externalName `Int.add = .mkSimple "fir_big_ext_Int_add" :=
  residentBigNumeric_extName_eq "Int" "add" "Int_add"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bigExt_intSub :
    ResidentBigNumeric.externalName `Int.sub = .mkSimple "fir_big_ext_Int_sub" :=
  residentBigNumeric_extName_eq "Int" "sub" "Int_sub"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bigExt_intNeg :
    ResidentBigNumeric.externalName `Int.neg = .mkSimple "fir_big_ext_Int_neg" :=
  residentBigNumeric_extName_eq "Int" "neg" "Int_neg"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bigExt_intNatAbs :
    ResidentBigNumeric.externalName `Int.natAbs = .mkSimple "fir_big_ext_Int_natAbs" :=
  residentBigNumeric_extName_eq "Int" "natAbs" "Int_natAbs"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bigExt_intOfNat :
    ResidentBigNumeric.externalName `Int.ofNat = .mkSimple "fir_big_ext_Int_ofNat" :=
  residentBigNumeric_extName_eq "Int" "ofNat" "Int_ofNat"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bigExt_intNegSucc :
    ResidentBigNumeric.externalName `Int.negSucc = .mkSimple "fir_big_ext_Int_negSucc" :=
  residentBigNumeric_extName_eq "Int" "negSucc" "Int_negSucc"
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Prerequisite helpers and `Rooted` after `.bigNumeric` -/

/-- Helper: if a `forIn` check loop over a list succeeds with `.ok ()`, then the
checked predicate holds for every element of the list. -/
private theorem forIn_list_check_ok {α ε : Type} (p : α → Bool) (err : α → ε) :
    ∀ (xs : List α),
      (forIn (m := Except ε) xs () (fun x _ =>
        if p x = true then pure (.yield ()) else throw (err x))) = .ok () →
      ∀ x ∈ xs, p x = true
  | [], _, _, hMem => nomatch hMem
  | a :: xs, hOk, x, hMem => by
    simp only [List.forIn_cons] at hOk
    cases hPa : p a with
    | false =>
      simp [hPa, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
    | true =>
      simp only [hPa, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hOk
      rcases List.mem_cons.mp hMem with rfl | hIn
      · exact hPa
      · exact forIn_list_check_ok p err xs hOk x hIn

/-- Every `ResidentNumeric.helperNames` entry (including `naturalSum`, `makeNatural`,
and `makeInteger`) is checked by `ResidentBigNumeric.internalize` and therefore
remains present by name in `out.functions` after `applyStep false .bigNumeric m = .ok out`. -/
theorem bigNumeric_step_has_numericHelper {m out : FwModule}
    (ok : applyStep false .bigNumeric m = .ok out)
    {name : Name} (hMem : name ∈ ResidentNumeric.helperNames) :
    ∃ g ∈ out.functions, g.name = name := by
  have ok' : ResidentBigNumeric.internalize m false = .ok out := by
    unfold applyStep at ok; dsimp only at ok
    exact CompiledAbi.mapError_ok ok
  have hInM : m.functions.any (·.name == name) = true := by
    unfold ResidentBigNumeric.internalize at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    cases hA : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
        m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
    | false => simp [hA, Bind.bind, Except.bind] at ok'
    | true =>
      cases hM : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hA, hM, Bind.bind, Except.bind] at ok'
      | true =>
        simp only [hA, hM, ↓reduceIte, Bind.bind, Except.bind] at ok'
        obtain ⟨u, hLoop, _⟩ := Linker.bind_ok ok'
        cases u
        rw [← Array.forIn_toList] at hLoop
        have hLoop' :
            (forIn (m := Except ResidentBigNumeric.LinkError) ResidentNumeric.helperNames.toList ()
              (fun x _ =>
                if (m.functions.any (·.name == x)) = true then pure (.yield ())
                else throw (.missingNumericHelper x))) = .ok () := by
          convert hLoop using 2
        exact forIn_list_check_ok (fun x => m.functions.any (·.name == x))
          ResidentBigNumeric.LinkError.missingNumericHelper
          ResidentNumeric.helperNames.toList hLoop' name (Array.mem_toList_iff.mpr hMem)
  obtain ⟨f, hFMem, hFEq⟩ := Array.any_eq_true'.mp hInM
  have hName : f.name = name := beq_iff_eq.mp hFEq
  have hTrack := step_track (W := fun _ => False) (by rfl)
    (fun _ h => h.elim) m out ok
  obtain ⟨g, hGMem, hGName⟩ := hTrack.names f hFMem
  exact ⟨g, hGMem, hGName.trans hName⟩

/-- The step also checks the decrement helper, so that helper stays present. -/
theorem bigNumeric_step_has_decrement {m out : FwModule}
    (ok : applyStep false .bigNumeric m = .ok out) :
    ∃ g ∈ out.functions, g.name = ResidentRelease.decrementOnceName := by
  have ok' : ResidentBigNumeric.internalize m false = .ok out := by
    unfold applyStep at ok; dsimp only at ok
    exact CompiledAbi.mapError_ok ok
  have present : m.functions.any (·.name == ResidentRelease.decrementOnceName) = true := by
    unfold ResidentBigNumeric.internalize at ok'
    simp only [Bool.false_eq_true, ite_false] at ok'
    cases hA : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
        m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
    | false => simp [hA, Bind.bind, Except.bind] at ok'
    | true =>
      cases hM : (m.memory == some ResidentRuntime.residentMemory) with
      | false => simp [hA, hM, Bind.bind, Except.bind] at ok'
      | true =>
        simp only [hA, hM, ↓reduceIte, Bind.bind, Except.bind] at ok'
        obtain ⟨_, _, rest⟩ := Linker.bind_ok ok'
        cases has : m.functions.any (·.name == ResidentRelease.decrementOnceName) with
        | false => simp [has, throw, throwThe, MonadExceptOf.throw] at rest
        | true => rfl
  obtain ⟨f, mem, eq⟩ := Array.any_eq_true'.mp present
  obtain ⟨g, there, name⟩ := (step_track (W := fun _ => False) (by rfl) (fun _ h => h.elim) m out ok).names f mem
  exact ⟨g, there, name.trans (beq_iff_eq.mp eq)⟩

/-- Names of all `ResidentBigNumeric.internalFunctions`, the three `ResidentNumeric` helpers that the external
arithmetic functions call directly (`naturalSum`, `makeNatural`, `makeInteger`), and the decrement helper. -/
def bigArithDirectCallees : List Name :=
  ResidentBigNumeric.internalFunctions.toList.map (·.name) ++
    [ResidentNumeric.naturalSumName, ResidentNumeric.makeNaturalName, ResidentNumeric.makeIntegerName,
      ResidentRelease.decrementOnceName]

theorem bigArithDirectCallees_isHelper :
    ∀ n ∈ bigArithDirectCallees, isHelper n = true := by
  intro n hMem
  have hEq : bigArithDirectCallees = [
      `fir_big_numeric_validate_common,
      `fir_big_numeric_natural_count,
      `fir_big_numeric_natural_low,
      `fir_big_numeric_natural_high,
      `fir_big_numeric_validate_natural,
      `fir_big_numeric_integer_count,
      `fir_big_numeric_integer_sign,
      `fir_big_numeric_integer_low,
      `fir_big_numeric_integer_high,
      `fir_big_numeric_validate_integer,
      `fir_big_numeric_magnitude_count,
      `fir_big_numeric_magnitude_low,
      `fir_big_numeric_magnitude_high,
      `fir_big_numeric_allocate,
      `fir_big_numeric_compare_at,
      `fir_big_numeric_compare,
      `fir_big_numeric_copy_from,
      `fir_big_numeric_sum_carry_from,
      `fir_big_numeric_write_sum_from,
      `fir_big_numeric_difference_scan_from,
      `fir_big_numeric_write_difference_from,
      `fir_big_numeric_difference_low,
      `fir_big_numeric_difference_high,
      `fir_big_numeric_integer_combine,
      `fir_numeric_natural_sum,
      `fir_numeric_make_natural,
      `fir_numeric_make_integer,
      `fir_dec_once] := by
    rfl
  rw [hEq] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact isHelper_of_simple _ (by decide_names) (by decide_names)

theorem bigNumeric_step_has_directCallee {m out : FwModule}
    (ok : applyStep false .bigNumeric m = .ok out)
    {n : Name} (hMem : n ∈ bigArithDirectCallees) :
    ∃ g ∈ out.functions, g.name = n := by
  unfold bigArithDirectCallees at hMem
  rcases List.mem_append.mp hMem with hInt | hNum
  · obtain ⟨f, hFMem, rfl⟩ := List.mem_map.mp hInt
    exact ⟨f, (LinkerNatArith.bigNumeric_step_installs_all ok).1 f (Array.mem_toList_iff.mp hFMem), rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNum
    rcases hNum with rfl | rfl | rfl | rfl
    · exact bigNumeric_step_has_numericHelper ok (by
        simp [ResidentNumeric.helperNames, ResidentNumeric.internalHelperNames])
    · exact bigNumeric_step_has_numericHelper ok (by
        simp [ResidentNumeric.helperNames, ResidentNumeric.internalHelperNames])
    · exact bigNumeric_step_has_numericHelper ok (by
        simp [ResidentNumeric.helperNames, ResidentNumeric.internalHelperNames])
    · exact bigNumeric_step_has_decrement ok

mutual
private theorem noSelfTail_of_callsNe {f : FwFunction} :
    ∀ p : List Ins, Calls (fun n => n ≠ f.name) p →
      containsDirectSelfTailCall f p = false
  | p, h => by
    rw [containsDirectSelfTailCall.eq_def]
    split
    · next callee =>
      rw [Calls, CallsOne] at h
      exact beq_false_of_ne h.1
    · next callee _ _ =>
      rw [Calls, CallsOne] at h
      simp [beq_false_of_ne h.1]
    · next i rest _ _ =>
      rw [Calls] at h
      rw [noSelfTailOne_of_callsNe i h.1, noSelfTail_of_callsNe rest h.2]
      rfl
    · rfl
termination_by p => sizeOf p

private theorem noSelfTailOne_of_callsNe {f : FwFunction} :
    ∀ i : Ins, CallsOne (fun n => n ≠ f.name) i →
      instructionContainsDirectSelfTailCall f i = false
  | i, h => by
    cases i
    case block l b => rw [CallsOne] at h; exact noSelfTail_of_callsNe b h
    case loop l b => rw [CallsOne] at h; exact noSelfTail_of_callsNe b h
    case ifElse a b =>
      rw [CallsOne] at h
      simp only [instructionContainsDirectSelfTailCall]
      rw [noSelfTail_of_callsNe a h.1, noSelfTail_of_callsNe b h.2]; rfl
    all_goals simp only [instructionContainsDirectSelfTailCall]
termination_by i => sizeOf i
end

private theorem mem_of_check {l k : List Name} (ok : l.all (fun n => k.any (DecideNames.nameEq n)) = true) :
    ∀ n ∈ l, n ∈ k := fun n mem => by
  obtain ⟨m, there, same⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok n mem)
  exact DecideNames.nameEq_iff.mp same ▸ there

private theorem apart_of_check {l : List Name} {a : Name} (ok : l.all (fun n => !DecideNames.nameEq n a) = true) :
    ∀ n ∈ l, n ≠ a := by
  rintro n mem rfl
  simpa using List.all_eq_true.mp ok n mem

/-- Build `Rooted out.functions f` and `Linker.Free f.name` uniformly for any
`f ∈ ResidentBigNumeric.externalFunctions` whose name is a simple `"fir_big_ext_..."`
name and whose direct callees all lie in `bigArithDirectCallees`. -/
private theorem mk_bigArith_rooted_and_free (f : FwFunction) (s : String)
    (hName : f.name = Name.mkSimple s)
    (hInExt : f ∈ ResidentBigNumeric.externalFunctions)
    (hPre : "fir_".toList.isPrefixOf s.toList = true)
    (hNotNum : !([`fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name).contains (Name.mkSimple s) = true)
    (hRew : Name.mkSimple s ≠ ResidentAllocator.rewindName)
    (hBnd : Name.mkSimple s ≠ ResidentPanicReport.appendBoundsName)
    (hNotArr : s.toList[8]? ≠ some 'A')
    (hNoRt : hasRuntimeCall f.body = false)
    (hCalls : ∀ n ∈ declCalls f.body, n ∈ bigArithDirectCallees)
    (hNoSelf : ∀ n ∈ declCalls f.body, n ≠ Name.mkSimple s)
    (hNonEmpty : f.body ≠ []) :
    Linker.Free f.name ∧
    (∀ {m out : FwModule}, applyStep false .bigNumeric m = .ok out → Rooted out.functions f) := by
  have hHelper : isHelper f.name = true := by
    rw [hName]; exact isHelper_of_simple s hPre hNotNum
  have hFree : Linker.Free f.name := by
    rw [hName]; exact free_of_simple s hRew hBnd hNotArr
  have hCallsDirect : Calls (fun n => n ∈ bigArithDirectCallees) f.body :=
    calls_of_declCalls f.body hNoRt hCalls
  have hCallsNe : Calls (fun n => n ≠ f.name) f.body :=
    calls_of_declCalls f.body hNoRt (fun n hn => by rw [hName]; exact hNoSelf n hn)
  have hSettled : Settled f := {
    name := hFree.1
    calls := hCallsDirect.imp (fun n hn => bigArithDirectCallees_isHelper n hn) _
    tail := noSelfTail_of_callsNe f.body hCallsNe }
  refine ⟨hFree, fun {m out} ok => ?_⟩
  exact {
    here := ⟨f, (LinkerNatArith.bigNumeric_step_installs_all ok).2 f hInExt, .refl f⟩
    settled := hSettled
    calls := hCallsDirect.imp (fun n hn => bigNumeric_step_has_directCallee ok hn) _
    helper := hHelper
    real := hNonEmpty }

/-! ## Helper facts for all 8 arithmetic / conversion helpers -/

theorem natAdd_free_and_rooted :
    Linker.Free ResidentBigNumeric.natAddFunction.name ∧
    (∀ {m out : FwModule}, applyStep false .bigNumeric m = .ok out →
      Rooted out.functions ResidentBigNumeric.natAddFunction) :=
  mk_bigArith_rooted_and_free ResidentBigNumeric.natAddFunction "fir_big_ext_Nat_add"
    bigExt_natAdd (by simp [ResidentBigNumeric.externalFunctions])
    (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
    (mem_of_check (by decide +kernel)) (apart_of_check (by decide +kernel)) (by decide)

theorem natSub_free_and_rooted :
    Linker.Free ResidentBigNumeric.natSubFunction.name ∧
    (∀ {m out : FwModule}, applyStep false .bigNumeric m = .ok out →
      Rooted out.functions ResidentBigNumeric.natSubFunction) :=
  mk_bigArith_rooted_and_free ResidentBigNumeric.natSubFunction "fir_big_ext_Nat_sub"
    bigExt_natSub (by simp [ResidentBigNumeric.externalFunctions])
    (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
    (mem_of_check (by decide +kernel)) (apart_of_check (by decide +kernel)) (by decide)

theorem intAdd_free_and_rooted :
    Linker.Free ResidentBigNumeric.intAddFunction.name ∧
    (∀ {m out : FwModule}, applyStep false .bigNumeric m = .ok out →
      Rooted out.functions ResidentBigNumeric.intAddFunction) :=
  mk_bigArith_rooted_and_free ResidentBigNumeric.intAddFunction "fir_big_ext_Int_add"
    bigExt_intAdd (by simp [ResidentBigNumeric.externalFunctions])
    (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
    (mem_of_check (by decide +kernel)) (apart_of_check (by decide +kernel)) (by decide)

theorem intSub_free_and_rooted :
    Linker.Free ResidentBigNumeric.intSubFunction.name ∧
    (∀ {m out : FwModule}, applyStep false .bigNumeric m = .ok out →
      Rooted out.functions ResidentBigNumeric.intSubFunction) :=
  mk_bigArith_rooted_and_free ResidentBigNumeric.intSubFunction "fir_big_ext_Int_sub"
    bigExt_intSub (by simp [ResidentBigNumeric.externalFunctions])
    (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
    (mem_of_check (by decide +kernel)) (apart_of_check (by decide +kernel)) (by decide)

theorem intNeg_free_and_rooted :
    Linker.Free ResidentBigNumeric.intNegFunction.name ∧
    (∀ {m out : FwModule}, applyStep false .bigNumeric m = .ok out →
      Rooted out.functions ResidentBigNumeric.intNegFunction) :=
  mk_bigArith_rooted_and_free ResidentBigNumeric.intNegFunction "fir_big_ext_Int_neg"
    bigExt_intNeg (by simp [ResidentBigNumeric.externalFunctions])
    (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
    (mem_of_check (by decide +kernel)) (apart_of_check (by decide +kernel)) (by decide)

theorem intNatAbs_free_and_rooted :
    Linker.Free ResidentBigNumeric.intNatAbsFunction.name ∧
    (∀ {m out : FwModule}, applyStep false .bigNumeric m = .ok out →
      Rooted out.functions ResidentBigNumeric.intNatAbsFunction) :=
  mk_bigArith_rooted_and_free ResidentBigNumeric.intNatAbsFunction "fir_big_ext_Int_natAbs"
    bigExt_intNatAbs (by simp [ResidentBigNumeric.externalFunctions])
    (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
    (mem_of_check (by decide +kernel)) (apart_of_check (by decide +kernel)) (by decide)

theorem intOfNat_free_and_rooted :
    Linker.Free ResidentBigNumeric.intOfNatFunction.name ∧
    (∀ {m out : FwModule}, applyStep false .bigNumeric m = .ok out →
      Rooted out.functions ResidentBigNumeric.intOfNatFunction) :=
  mk_bigArith_rooted_and_free ResidentBigNumeric.intOfNatFunction "fir_big_ext_Int_ofNat"
    bigExt_intOfNat (by simp [ResidentBigNumeric.externalFunctions])
    (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
    (mem_of_check (by decide +kernel)) (apart_of_check (by decide +kernel)) (by decide)

theorem intNegSucc_free_and_rooted :
    Linker.Free ResidentBigNumeric.intNegSuccFunction.name ∧
    (∀ {m out : FwModule}, applyStep false .bigNumeric m = .ok out →
      Rooted out.functions ResidentBigNumeric.intNegSuccFunction) :=
  mk_bigArith_rooted_and_free ResidentBigNumeric.intNegSuccFunction "fir_big_ext_Int_negSucc"
    bigExt_intNegSucc (by simp [ResidentBigNumeric.externalFunctions])
    (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
    (mem_of_check (by decide +kernel)) (apart_of_check (by decide +kernel)) (by decide)

/-! ## Family 1: `Nat.add` and `Nat.sub` (`NatArith`) -/

/-- The two `Nat` arithmetic primitives handled by `.numericAvailable` + `.bigNumeric`. -/
def IsNatArithDecl (n : Name) : Prop :=
  n = `Nat.add ∨ n = `Nat.sub

/-- Final code installed for `Nat.add` / `Nat.sub` after `.bigNumeric`. -/
def natArithTargetCode (n : Name) : List Ins :=
  if n = `Nat.add then
    (natAddCallSiteRewriteFor `Nat.add (ResidentBigNumeric.externalName `Nat.add)).body
  else
    (natSubCallSiteRewriteFor `Nat.sub (ResidentBigNumeric.externalName `Nat.sub)).body

/-- Fallback helper function called by `natArithTargetCode n`. -/
def NatArithHelper (n : Name) (f : FwFunction) : Prop :=
  (n = `Nat.add ∧ f = ResidentBigNumeric.natAddFunction) ∨
  (n = `Nat.sub ∧ f = ResidentBigNumeric.natSubFunction)

/-- Complete `Number.NumberCode` for `{Nat.add, Nat.sub}`. -/
theorem natArithCode :
    Number.NumberCode IsNatArithDecl natArithTargetCode NatArithHelper where
  numeric := by
    rintro n (rfl | rfl) <;> decide_names
  final := by
    rintro n (rfl | rfl)
    · simpa [natArithTargetCode] using Number.final_natAdd
    · simpa [natArithTargetCode] using Number.final_natSub
  has := by
    rintro n (rfl | rfl)
    · refine ⟨ResidentBigNumeric.natAddFunction, .inl ⟨rfl, rfl⟩, ?_, natAdd_free_and_rooted.2⟩
      simp [natArithTargetCode, natAddCallSiteRewriteFor, natAddCallSiteBody,
        boxImmediatePayload, ResidentBigNumeric.immediateNaturalPayload,
        ResidentBigNumeric.natAddFunction, Calls, CallsOne]
    · refine ⟨ResidentBigNumeric.natSubFunction, .inr ⟨rfl, rfl⟩, ?_, natSub_free_and_rooted.2⟩
      simp [natArithTargetCode, natSubCallSiteRewriteFor, natSubCallSiteBody,
        ResidentBigNumeric.natSubFunction, Calls, CallsOne]

/-- Complete `HelperInstalled` for `{Nat.add, Nat.sub}`. -/
def natArithInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ IsNatArithDecl n)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ IsNatArithDecl n ∧
        NatArithHelper n f ∧ p = natArithTargetCode n ∧ fs = [f]) :=
  natArithCode.installed

open private inlineAddLeftLocal inlineAddRightLocal inlineAddPayloadLocal inlineAddResultLocal
  inlineSubLeftLocal inlineSubRightLocal inlineSubResultLocal from Fir.Wasm.Emit.ResidentBigNumeric in
/-- Scratch locals used by the inline call-site rewrites of `Nat.add` and `Nat.sub`. -/
@[no_expose] def natArithScratch : CallTarget → List FVarId
  | .declaration `Nat.add =>
    [inlineAddLeftLocal, inlineAddRightLocal, inlineAddPayloadLocal, inlineAddResultLocal]
  | .declaration `Nat.sub =>
    [inlineSubLeftLocal, inlineSubRightLocal, inlineSubResultLocal]
  | _ => []

theorem natArithScratch_only {t : CallTarget} {v : FVarId} (mem : v ∈ natArithScratch t) :
    t = .declaration `Nat.add ∨ t = .declaration `Nat.sub := by
  unfold natArithScratch at mem
  split at mem
  · exact .inl rfl
  · exact .inr rfl
  · cases mem

theorem natArithReserved {t : CallTarget} {v : FVarId} (mem : v ∈ natArithScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  rcases natArithScratch_only mem with rfl | rfl
  · refine ⟨.bigNumeric, Decision.policy_big art entries,
      natAddCallSiteRewriteFor `Nat.add (ResidentBigNumeric.externalName `Nat.add), ?_, rfl, ?_⟩
    · simp [callSiteRewritesForStep, callSitePolicyForStep, ResidentBigNumeric.callSiteRewrites]
    · simpa [natArithScratch, natAddCallSiteRewriteFor] using mem
  · refine ⟨.bigNumeric, Decision.policy_big art entries,
      natSubCallSiteRewriteFor `Nat.sub (ResidentBigNumeric.externalName `Nat.sub), ?_, rfl, ?_⟩
    · simp [callSiteRewritesForStep, callSitePolicyForStep, ResidentBigNumeric.callSiteRewrites]
    · simpa [natArithScratch, natSubCallSiteRewriteFor] using mem

theorem natArith_names {n : Name} (h : IsNatArithDecl n) : ¬ Binary.ExternalNames.Flat n := by
  rintro ⟨s, eq⟩
  rcases h with rfl | rfl <;> cases eq

theorem natArith_free {n : Name} {f : FwFunction} (h : NatArithHelper n f) : Linker.Free f.name := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact natAdd_free_and_rooted.1
  · exact natSub_free_and_rooted.1

theorem natArith_falls {n : Name} (h : IsNatArithDecl n) :
    Linker.Falls (natArithTargetCode n) ∧ natArithTargetCode n ≠ [] := by
  rcases h with rfl | rfl
  · simp [natArithTargetCode, natAddCallSiteRewriteFor, natAddCallSiteBody,
      boxImmediatePayload, ResidentBigNumeric.immediateNaturalPayload,
      Linker.Falls, Linker.flows, Linker.flowsOne]
  · simp [natArithTargetCode, natSubCallSiteRewriteFor, natSubCallSiteBody,
      Linker.Falls, Linker.flows, Linker.flowsOne]

/-- Source declaration signature for `Nat.add` / `Nat.sub` (ordinary private extern). -/
def NatArithDecl (m : Spec.Module) (n : Name) : Prop :=
  IsNatArithDecl n ∧
  ∀ d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject, some .tobject] ∧
    ImpureType.ofExpr? d.type = some .tobject

theorem natArith_ordinary {m : Spec.Module} {n : Name} {d : Spec.Decl}
    {attr : ExternAttrData} (h : NatArithDecl m n)
    (found : m.program.findDecl? n = some d) (ext : d.value = .extern attr) :
    Spec.isPanicCore n attr = false :=
  (h.2 d found attr ext).1

/-! ## Family 2: `Int.add`, `Int.sub`, `Int.neg`, `Int.natAbs`, `Int.ofNat`, `Int.negSucc` (`IntArith`) -/

/-- The six `Int` arithmetic and conversion primitives handled by `.numericAvailable` + `.bigNumeric`. -/
def IsIntArithDecl (n : Name) : Prop :=
  n = `Int.add ∨ n = `Int.sub ∨ n = `Int.neg ∨
  n = `Int.natAbs ∨ n = `Int.ofNat ∨ n = `Int.negSucc

/-- Final code installed for any `Int` arithmetic/conversion primitive after `.bigNumeric`. -/
def intArithTargetCode (n : Name) : List Ins :=
  [.call (.declaration (ResidentBigNumeric.externalName n))]

/-- Helper function called by `intArithTargetCode n`. -/
def IntArithHelper (n : Name) (f : FwFunction) : Prop :=
  (n = `Int.add ∧ f = ResidentBigNumeric.intAddFunction) ∨
  (n = `Int.sub ∧ f = ResidentBigNumeric.intSubFunction) ∨
  (n = `Int.neg ∧ f = ResidentBigNumeric.intNegFunction) ∨
  (n = `Int.natAbs ∧ f = ResidentBigNumeric.intNatAbsFunction) ∨
  (n = `Int.ofNat ∧ f = ResidentBigNumeric.intOfNatFunction) ∨
  (n = `Int.negSucc ∧ f = ResidentBigNumeric.intNegSuccFunction)

/-- Complete `Number.NumberCode` for `{Int.add, Int.sub, Int.neg, Int.natAbs, Int.ofNat, Int.negSucc}`. -/
theorem intArithCode :
    Number.NumberCode IsIntArithDecl intArithTargetCode IntArithHelper where
  numeric := by
    rintro n (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide_names
  final := by
    rintro n (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact Number.final_int (by decide_names) (Fir.LeanIR.CoreBodies.getPrefix_str _ _)
  has := by
    rintro n (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨ResidentBigNumeric.intAddFunction, .inl ⟨rfl, rfl⟩,
        by simp [intArithTargetCode, ResidentBigNumeric.intAddFunction, Calls, CallsOne],
        intAdd_free_and_rooted.2⟩
    · exact ⟨ResidentBigNumeric.intSubFunction, .inr (.inl ⟨rfl, rfl⟩),
        by simp [intArithTargetCode, ResidentBigNumeric.intSubFunction, Calls, CallsOne],
        intSub_free_and_rooted.2⟩
    · exact ⟨ResidentBigNumeric.intNegFunction, .inr (.inr (.inl ⟨rfl, rfl⟩)),
        by simp [intArithTargetCode, ResidentBigNumeric.intNegFunction, Calls, CallsOne],
        intNeg_free_and_rooted.2⟩
    · exact ⟨ResidentBigNumeric.intNatAbsFunction, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))),
        by simp [intArithTargetCode, ResidentBigNumeric.intNatAbsFunction, Calls, CallsOne],
        intNatAbs_free_and_rooted.2⟩
    · exact ⟨ResidentBigNumeric.intOfNatFunction, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))),
        by simp [intArithTargetCode, ResidentBigNumeric.intOfNatFunction, Calls, CallsOne],
        intOfNat_free_and_rooted.2⟩
    · exact ⟨ResidentBigNumeric.intNegSuccFunction, .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))),
        by simp [intArithTargetCode, ResidentBigNumeric.intNegSuccFunction, Calls, CallsOne],
        intNegSucc_free_and_rooted.2⟩

/-- Complete `HelperInstalled` for `{Int.add, Int.sub, Int.neg, Int.natAbs, Int.ofNat, Int.negSucc}`. -/
def intArithInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ IsIntArithDecl n)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ IsIntArithDecl n ∧
        IntArithHelper n f ∧ p = intArithTargetCode n ∧ fs = [f]) :=
  intArithCode.installed

/-- `Int` arithmetic helpers have no inline code and therefore no scratch locals. -/
def intArithScratch : CallTarget → List FVarId := fun _ => []

theorem intArithReserved {t : CallTarget} {v : FVarId} (mem : v ∈ intArithScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) :=
  (List.not_mem_nil mem).elim

theorem intArith_names {n : Name} (h : IsIntArithDecl n) : ¬ Binary.ExternalNames.Flat n := by
  rintro ⟨s, eq⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases eq

theorem intArith_free {n : Name} {f : FwFunction} (h : IntArithHelper n f) : Linker.Free f.name := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact intAdd_free_and_rooted.1
  · exact intSub_free_and_rooted.1
  · exact intNeg_free_and_rooted.1
  · exact intNatAbs_free_and_rooted.1
  · exact intOfNat_free_and_rooted.1
  · exact intNegSucc_free_and_rooted.1

theorem intArith_falls {n : Name} :
    Linker.Falls (intArithTargetCode n) ∧ intArithTargetCode n ≠ [] := by
  simp [intArithTargetCode, Linker.Falls, Linker.flows, Linker.flowsOne]

/-- Source declaration signature for the 6 `Int` arithmetic/conversion externals. -/
def IntArithDecl (m : Spec.Module) (n : Name) : Prop :=
  IsIntArithDecl n ∧
  ∀ d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    (if n = `Int.add ∨ n = `Int.sub then
      d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject, some .tobject]
     else
      d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject]) ∧
    ImpureType.ofExpr? d.type = some .tobject

theorem intArith_ordinary {m : Spec.Module} {n : Name} {d : Spec.Decl}
    {attr : ExternAttrData} (h : IntArithDecl m n)
    (found : m.program.findDecl? n = some d) (ext : d.value = .extern attr) :
    Spec.isPanicCore n attr = false :=
  (h.2 d found attr ext).1

/-! ## Combined All-8 Number Arithmetic Family (`AllArith`) -/

/-- All eight non-decision two-step number helpers (`Nat.add`, `Nat.sub`,
`Int.add`, `Int.sub`, `Int.neg`, `Int.natAbs`, `Int.ofNat`, `Int.negSucc`). -/
def IsNumberArithDecl (n : Name) : Prop :=
  IsNatArithDecl n ∨ IsIntArithDecl n

/-- Final code installed for any of the eight number arithmetic helpers. -/
def numberArithTargetCode (n : Name) : List Ins :=
  if n = `Nat.add ∨ n = `Nat.sub then natArithTargetCode n else intArithTargetCode n

/-- Helper function called by `numberArithTargetCode n`. -/
def NumberArithHelper (n : Name) (f : FwFunction) : Prop :=
  NatArithHelper n f ∨ IntArithHelper n f

/-- Complete `Number.NumberCode` for all eight number arithmetic helpers. -/
theorem numberArithCode :
    Number.NumberCode IsNumberArithDecl numberArithTargetCode NumberArithHelper where
  numeric := by
    rintro n (h | h)
    · exact natArithCode.numeric h
    · exact intArithCode.numeric h
  final := by
    rintro n (h | h)
    · have hNat : n = `Nat.add ∨ n = `Nat.sub := h
      simpa [numberArithTargetCode, hNat] using natArithCode.final h
    · have hNotNat : ¬ (n = `Nat.add ∨ n = `Nat.sub) := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
      simpa [numberArithTargetCode, hNotNat] using intArithCode.final h
  has := by
    rintro n (h | h)
    · have hNat : n = `Nat.add ∨ n = `Nat.sub := h
      obtain ⟨f, hf, hCalls, hRoot⟩ := natArithCode.has h
      exact ⟨f, .inl hf, by simpa [numberArithTargetCode, hNat] using hCalls, hRoot⟩
    · have hNotNat : ¬ (n = `Nat.add ∨ n = `Nat.sub) := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
      obtain ⟨f, hf, hCalls, hRoot⟩ := intArithCode.has h
      exact ⟨f, .inr hf, by simpa [numberArithTargetCode, hNotNat] using hCalls, hRoot⟩

/-- Complete `HelperInstalled` for all eight number arithmetic helpers. -/
def numberArithInstalled :
    HelperInstalled (fun t => ∃ n, t = .declaration n ∧ IsNumberArithDecl n)
      (fun _ t p fs => ∃ n f, t = .declaration n ∧ IsNumberArithDecl n ∧
        NumberArithHelper n f ∧ p = numberArithTargetCode n ∧ fs = [f]) :=
  numberArithCode.installed

/-- Scratch locals for the combined 8-op family (coincides with `natArithScratch`). -/
def numberArithScratch : CallTarget → List FVarId := natArithScratch

theorem numberArithReserved {t : CallTarget} {v : FVarId} (mem : v ∈ numberArithScratch t)
    (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) :=
  natArithReserved mem art entries

theorem numberArith_names {n : Name} (h : IsNumberArithDecl n) : ¬ Binary.ExternalNames.Flat n :=
  h.elim natArith_names intArith_names

theorem numberArith_free {n : Name} {f : FwFunction} (h : NumberArithHelper n f) :
    Linker.Free f.name :=
  h.elim natArith_free intArith_free

theorem numberArith_falls {n : Name} (h : IsNumberArithDecl n) :
    Linker.Falls (numberArithTargetCode n) ∧ numberArithTargetCode n ≠ [] := by
  rcases h with h | h
  · have hNat : n = `Nat.add ∨ n = `Nat.sub := h
    simpa [numberArithTargetCode, hNat] using natArith_falls h
  · have hNotNat : ¬ (n = `Nat.add ∨ n = `Nat.sub) := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
    simpa [numberArithTargetCode, hNotNat] using (intArith_falls (n := n))

def NumberArithDecl (m : Spec.Module) (n : Name) : Prop :=
  NatArithDecl m n ∨ IntArithDecl m n

theorem numberArith_ordinary {m : Spec.Module} {n : Name} {d : Spec.Decl}
    {attr : ExternAttrData} (h : NumberArithDecl m n)
    (found : m.program.findDecl? n = some d) (ext : d.value = .extern attr) :
    Spec.isPanicCore n attr = false :=
  h.elim (fun h1 => natArith_ordinary h1 found ext) (fun h2 => intArith_ordinary h2 found ext)

end FirTalos.Linking.Joint.NumberArith

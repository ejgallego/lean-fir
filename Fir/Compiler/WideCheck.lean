import Fir.Compiler.Simulation.Paths

/-!
# What the general proof uses of the wide ownership check

The simulation reads a few facts from the check of an entry: how the run
starts, that no field is open when the entry returns, which imports a run can
call, and how the bound values fit their declared types. They are stated here
for every entry that `checkTier1Wide` accepts. The proofs use preservation and
do not open the certificate, except for the start.
-/

namespace Fir.Compiler.WideCheck
open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec
variable {a : WordSize} {m : Spec.Module} {entry : Name} {xs : Array (Value a)} {base : List Location}
  {rt : Runtime a} {o : ExternalOracle a} {p : ExclusivityPolicy a}

/-! ### 1. The start -/

private theorem bindSuccess {α β ε : Type} {v : Except ε α} {k : α → Except ε β} {b : β}
    (ok : (v >>= k) = .ok b) : ∃ a, v = .ok a ∧ k a = .ok b := by
  cases v with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

/-- An entry accepted by the wide check has one of the two certificates. -/
theorem wide_cases (checked : checkTier1Wide a m entry = .ok ()) : checkModule a m = true ∧
    ((∃ proof, RC.certify true a m entry = .ok proof) ∨
      ∃ wide proof, RC.certifyClosures wide a m entry = .ok proof) := by
  unfold checkTier1Wide checkTier1Closures checkTier1Ownership checkWith at checked
  cases ok : checkModule a m with
  | false => simp [ok] at checked
  | true =>
    refine ⟨rfl,?_⟩
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte] at checked
    cases own : RC.certify true a m entry with
    | ok q => exact .inl ⟨q,rfl⟩
    | error e =>
      simp only [own] at checked
      cases plain : RC.certifyClosures false a m entry with
      | ok q => exact .inr ⟨_,q,plain⟩
      | error e =>
        simp only [plain] at checked
        cases more : RC.certifyClosures true a m entry with
        | ok q => exact .inr ⟨_,q,more⟩
        | error e => simp [more] at checked

theorem wide_start (checked : checkTier1Wide a m entry = .ok ()) :
    checkModule a m = true ∧ m.initOrder = [] := by
  obtain ⟨ok,⟨q,_⟩ | ⟨_,q,_⟩⟩ := wide_cases checked
  · exact ⟨ok,q.down.init⟩
  · exact ⟨ok,q.down.init⟩

/-- A constant entry has a checked body and a cache class. -/
theorem wide_nullary {d : Decl} (checked : checkTier1Wide a m entry = .ok ())
    (found : m.program.findDecl? entry = some d) (empty : d.params = #[]) :
    m.initOrder = [] ∧ ((m.metaOf entry).initClass = .simpleGround ∨
      (m.metaOf entry).initClass = .closedLazy ∧ (m.metaOf entry).eager = false) ∧
    ∃ body, d.value = .code body := by
  refine ⟨(wide_start checked).2,?_⟩
  have no : d.params.isEmpty = true := by simp [empty]
  obtain ⟨_,⟨q,cert⟩ | ⟨_,q,cert⟩⟩ := wide_cases checked
  all_goals
    first | unfold RC.certify at cert | unfold RC.certifyClosures at cert
    obtain ⟨_,_,cert⟩ := bindSuccess cert
    obtain ⟨⟨d',found'⟩,_,cert⟩ := bindSuccess cert
    cases found.symm.trans found'
    obtain ⟨⟨t,ty⟩,_,cert⟩ := bindSuccess cert
    dsimp only at cert
    simp only [no,↓reduceDIte] at cert
    obtain ⟨kind,_,cert⟩ := bindSuccess cert
    split at cert
    · cases cert
    · rename_i body h
      exact ⟨kind.down,body,h⟩

/-! ### 2. The return to the host -/

/-- When an accepted entry returns to the host or to the frame that stores the
value of a constant entry, no field is open: the result and the shares of the
host pay for the whole heap. -/
theorem wide_return (checked : checkTier1Wide a m entry = .ok ())
    (args : EntryArgs m entry xs base) (init : Owned m (Spec.start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) {n : Nat} {v : Value a} {mode : ResultMode}
    {fr : List (Frame a)} {now : Runtime a}
    (at_ : atTime m p o (Spec.start m entry xs rt) n = .inr ⟨.ret v mode,fr,now⟩) (final : Final fr) :
    Owned m ⟨.ret v mode,fr,now⟩ [] noSlots base := by
  obtain ⟨_,_,_,ok,_⟩ := wide_preservation checked args init adm p
  exact ok.finalReturn at_ final

/-- Before the value of a constant entry is stored, it is already paid for,
without the frame and without the trace. -/
theorem wide_cacheReturn (checked : checkTier1Wide a m entry = .ok ())
    (args : EntryArgs m entry xs base) (init : Owned m (Spec.start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) {n : Nat} {v : Value a} {frame : Frame a}
    {now : Runtime a} (kind : frame = .ground ∨ ∃ f, frame = .cache f)
    (at_ : atTime m p o (Spec.start m entry xs rt) n = .inr ⟨.ret v,[frame],now⟩) :
    Owned m ⟨.ret v,[],{now with trace := #[]}⟩ [] noSlots base := by
  have own := wide_return checked args init adm at_
    (kind.elim (fun h => .inr (.inl (by rw [h]))) fun ⟨f,h⟩ => .inr (.inr ⟨f,by rw [h]⟩))
  refine ⟨rfl,?_⟩
  have heap := own.heap.withTrace (tr := #[])
  rcases kind with rfl | ⟨_,rfl⟩ <;> exact heap

/-! ### 3. The calls of imports -/

/-- A reached call of an import whose arguments bind is one that the host
answers: it has parameters and a value, and is not the panic report. -/
theorem wide_import (checked : checkTier1Wide a m entry = .ok ())
    (args : EntryArgs m entry xs base) (init : Owned m (Spec.start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) {n : Nat} {f : Name} {vs : Array (Value a)}
    {fr : List (Frame a)} {now : Runtime a} {d : Decl} {attr : ExternAttrData} {env : Env a}
    (at_ : atTime m p o (Spec.start m entry xs rt) n = .inr ⟨.call f vs,fr,now⟩)
    (found : m.program.findDecl? f = some d) (kind : d.value = .extern attr)
    (bound : bindParams [] d.params vs = .ok env) :
    isPanicCore f attr = false ∧ d.params.isEmpty = false ∧
      ∀ t, ImpureType.ofExpr? d.type = some t → (t == .erased || t == .void) = false := by
  obtain ⟨_,_,_,ok,_⟩ := wide_preservation checked args init adm p
  exact (ok.boundary n _ at_).importable f vs rfl d attr found kind env bound

/-! ### 4. The binding facts -/

/-- Without closure operations the binding facts are the strict ones. -/
theorem kept_strict {sc : Scope a} {d : LCNF.LetDecl .impure} {lax : Bool}
    (h : RC.KeptProducer m sc d true lax) (noPap : ∀ f args, d.value ≠ .pap f args)
    (noApply : ∀ x args, d.value ≠ .fvar x args) : RC.KeptProducer m sc d false lax := by
  unfold RC.KeptProducer at h ⊢
  cases e : d.value <;> simp only [e] at h ⊢ <;>
    first | exact h | exact (noPap _ _ e).elim | exact (noApply _ _ e).elim

theorem wide_represented (checked : checkTier1Wide a m entry = .ok ())
    (args : EntryArgs m entry xs base) (init : Owned m (Spec.start m entry xs rt) [] noSlots base)
    (adm : ExternalOracle.Admissible m o) {n : Nat} {s : State a}
    (at_ : atTime m p o (Spec.start m entry xs rt) n = .inr s) : RC.Represented m s true := by
  obtain ⟨_,_,_,ok,_⟩ := wide_preservation checked args init adm p
  exact ok.represented n s at_

/-! ### 5. Evidence for the trace simulation -/

/-- `Tier1Evidence` for the wide check: the binding facts allow partial
applications and applications. -/
structure WideEvidence (m : Spec.Module) (entry : Name) (oracle : ExternalOracle .bits32)
    (policy : ExclusivityPolicy .bits32) (args : Array (Spec.Value .bits32)) (base : List Location)
    (rt : Runtime .bits32) where
  invariant : State .bits32 → Cut .bits32 → Prop
  rules : RC.Rules true m invariant base
  cuts : Nat → Cut .bits32
  preserved : Preserved m policy oracle (Spec.start m entry args rt) base cuts (clo := true)
  invariantAt : ∀ n s, atTime m policy oracle (Spec.start m entry args rt) n = .inr s → invariant s (cuts n)

theorem wideEvidence_of_check {m : Spec.Module} {entry : Name} {oracle : ExternalOracle .bits32}
    {policy : ExclusivityPolicy .bits32} {args : Array (Spec.Value .bits32)} {base : List Location}
    {rt : Runtime .bits32} (checked : checkTier1Wide .bits32 m entry = .ok ())
    (entryArgs : EntryArgs m entry args base)
    (initial : Owned m (Spec.start m entry args rt) [] noSlots base)
    (admissible : ExternalOracle.Admissible m oracle) :
    Nonempty (WideEvidence m entry oracle policy args base rt) := by
  obtain ⟨invariant,rules,cuts,preserved,invariantAt⟩ :=
    wide_preservation checked entryArgs initial admissible policy
  exact ⟨⟨invariant,rules,cuts,preserved,invariantAt⟩⟩

/-- Every entry that the present check accepts, the wide check accepts. -/
theorem wide_of_tier1 (checked : checkTier1Ownership a m entry = .ok ()) :
    checkTier1Wide a m entry = .ok () :=
  checkTier1Wide_of_closures (checkTier1Closures_of_ownership checked)

end Fir.Compiler.WideCheck

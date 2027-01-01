module

public import Fir.LeanIR.Spec.Check

/-!
# The structural check decides `Module.WF`
-/

@[expose] public section
namespace Fir.LeanIR.Spec

open Lean Lean.Compiler

/-- What follows a requirement that holds. -/
theorem Check.after_require {β : Type} {c : Bool} {msg : String} {k : Unit → Except String β} {b : β}
    (ok : (requireThat c msg >>= k) = .ok b) : k () = .ok b := by
  cases c with
  | true => exact ok
  | false => cases ok

theorem Check.declaration_sound {a lim p d}
    (ok : (Check.declaration a lim p d).isOk = true) : TypedDecl a lim p d := by
  unfold Check.declaration Check.classify at ok
  cases et : ImpureType.ofExpr? d.type with
  | none => rw [et] at ok; contradiction
  | some t =>
    rw [et] at ok
    cases eg : Check.Context.addParams { arch := a, limits := lim, program := p, result := t }
        d.params with
    | error _ => simp [bind, Except.bind, eg, Except.isOk, Except.toBool] at ok
    | ok g =>
      refine ⟨t, g, et, eg, ?_⟩
      cases eb : d.value with
      | extern attr =>
        simp [bind, Except.bind, eg, eb, Check.requireThat, Except.isOk, Array.isEmpty] at ok ⊢
        split at ok <;> try contradiction
        rename_i h
        exact h.imp_left (fun ne => Nat.pos_of_ne_zero (fun h => by simp_all))
      | code k =>
        simp [bind, Except.bind, eg, eb] at ok ⊢
        cases ek : Check.code g k with
        | ok u => cases u; rfl
        | error _ => rw [ek] at ok; contradiction

theorem checkTypedImpureProgram_sound {arch limits p}
    (ok : checkTypedImpureProgram arch limits p = true) :
    TypedImpureProgram arch p limits := by
  unfold checkTypedImpureProgram at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨hn, hh⟩, hd⟩ := ok
  refine ⟨(by unfold Program.NamesUnique; exact of_decide_eq_true hn), hh, fun d mem => ?_⟩
  exact Check.declaration_sound (Array.all_eq_true_iff_forall_mem.mp hd d mem)

theorem checkModule_sound {a m} (ok : checkModule a m = true) : m.WF a := by
  simp only [checkModule, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨ht, hm⟩, hn⟩, hp⟩ := ok
  exact ⟨checkTypedImpureProgram_sound ht, hm, hn, hp⟩

/-- A checked module without an initialization order has no `@[init]` function of
type `IO Unit`. -/
theorem checkModule_not_initEffect {a m f d} (ok : checkModule a m = true)
    (empty : m.initOrder = []) (found : m.program.findDecl? f = some d) :
    (m.metaOf f).initClass ≠ .initEffect := by
  intro kind
  have name : d.name = f := by simpa using Array.find?_some found
  have valid := (checkModule_sound ok).metadata d (Array.mem_of_find?_eq_some found)
  subst name
  simp [Module.validDecl, kind, empty, Id.run] at valid

end Fir.LeanIR.Spec

import Fir.Compiler.PrimitiveHost
import FirTalos.HostedEntry

/-!
# Arity of successfully handled private calls

Each branch of the scalar table consumes at least one argument. Once a
private call reaches dispatch, success and the checked module metadata
therefore force the regular calling convention for that declaration.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.HostedSteps

private def RejectsEmpty (ops : Option (List Content → Option Content)) : Prop :=
  (ops.bind fun op => op []) = none

private theorem RejectsEmpty.combine {x y : Option (List Content → Option Content)}
    (hx : RejectsEmpty x) (hy : RejectsEmpty y) : RejectsEmpty (x <|> y) := by
  cases x
  · exact hy
  · exact hx

private theorem natNonempty (f : Name) : RejectsEmpty (natTable f) := by
  unfold natTable
  split <;> rfl

private theorem intNonempty (f : Name) : RejectsEmpty (intTable f) := by
  unfold intTable
  split <;> rfl

private theorem byteNonempty (f : Name) : RejectsEmpty (byteTable f) := by
  unfold byteTable
  split <;> rfl

private theorem word32Nonempty (f : Name) : RejectsEmpty (word32Table f) := by
  unfold word32Table
  split <;> rfl

private theorem word64Nonempty (f : Name) : RejectsEmpty (word64Table f) := by
  unfold word64Table
  split <;> rfl

private theorem usizeNonempty (f : Name) : RejectsEmpty (usizeTable f) := by
  unfold usizeTable
  split <;> rfl

private theorem stringNonempty (f : Name) : RejectsEmpty (stringTable f) := by
  unfold stringTable
  split <;> rfl

theorem scalarTable_empty (f : Name) : scalarTable f [] = none := by
  change RejectsEmpty (leafTable f)
  unfold leafTable
  exact .combine (natNonempty f) (.combine (intNonempty f) (.combine (byteNonempty f)
    (.combine (word32Nonempty f) (.combine (word64Nonempty f)
      (.combine (usizeNonempty f) (stringNonempty f))))))

variable {m : Spec.Module} {entry f : Name} {d : Spec.Decl}

private theorem regularCallee (accepted : Accepted m entry)
    (found : m.program.findDecl? f = some d)
    (nonempty : d.params.isEmpty = false) :
    (m.metaOf f).initClass = .regular := by
  obtain ⟨checked, noInit⟩ := accepted_start accepted
  have mem : d ∈ m.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have name : d.name = f := by
    simpa [Program.findDecl?] using Array.find?_some found
  have valid := (Spec.checkModule_sound checked).metadata d mem
  unfold Spec.Module.validDecl at valid
  rw [name] at valid
  cases cls : (m.metaOf f).initClass with
  | regular => rfl
  | ioInit =>
      simp only [Id.run, cls, noInit] at valid
      split_ifs at valid
      cases init : (m.metaOf f).initializer? with
      | none => simp [init] at valid
      | some f => cases initDecl : m.program.findDecl? f <;> simp [init, initDecl] at valid
  | initEffect | moduleInit => simp_all [Id.run]
  | simpleGround | closedLazy =>
    simp only [Id.run, cls, noInit, nonempty, Bool.false_and] at valid
    split_ifs at valid

/-- The checked startup schedule is empty. A successful scalar reply rules
out a nullary declaration, including the lazy and ground cases. -/
theorem regular_of_scalar_dispatch {args : Array (Spec.Value .bits32)}
    {env : Spec.Env .bits32} {attr : ExternAttrData} {result : ImpureType}
    {rt : Spec.Runtime .bits32} (accepted : Accepted m entry)
    (found : m.program.findDecl? f = some d) (value : d.value = .extern attr)
    (bound : Spec.bindParams [] d.params args = .ok env)
    (typeAt : ImpureType.ofExpr? d.type = some result)
    (success : ∀ q, Spec.Dispatched m f args q →
      ∃ v h w r, scalarPrimitives.meaning q rt.heap rt.world = .ok v h w r) :
    (m.metaOf f).initClass = .regular := by
  apply regularCallee accepted found
  cases empty : d.params.isEmpty with
  | false => rfl
  | true =>
    have noParams : d.params = #[] :=
      Array.eq_empty_of_size_eq_zero (Array.isEmpty_iff_size_eq_zero.mp empty)
    let q : Spec.Request .bits32 :=
      ⟨f, d.params, result, #[], (m.metaOf f).publicIO, attr, (m.metaOf f).resultMode⟩
    have sent : Spec.Dispatched m f args q := by
      refine ⟨rfl, d, found, value, rfl, typeAt, rfl, rfl, env, bound, ?_⟩
      change d.params.mapM (fun p => Spec.need (env.lookup p.fvarId)) = .ok #[]
      rw [noParams]
      simp [pure, Except.pure]
    obtain ⟨_, _, _, _, ok⟩ := success q sent
    obtain ⟨_, _, xs, c, read, ran, _⟩ := leafMeaning_ok
      (run := scalarTable q.name) (q := q) (h := rt.heap) (w := rt.world) ok
    have nil : xs = [] := Option.some.inj (read.symm.trans (show contents rt.heap q.args = some [] from rfl))
    rw [nil, scalarTable_empty] at ran
    cases ran

end FirTalos.Linking

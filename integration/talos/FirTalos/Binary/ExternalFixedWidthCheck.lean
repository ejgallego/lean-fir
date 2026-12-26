import FirTalos.Binary.ExternalFixedWidthContract

/-!
# Check the emitted fixed-width signature against each private declaration

Uses the emitter's selected helper for the source name. There is no second
table of ABI types. Code declarations and external declarations are
distinguished at the source definition.
-/
set_option autoImplicit false

namespace FirTalos.Binary.ExternalWords
open Lean (Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary.BinaryModel FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.LinkerFixedWidth

def checkDeclaration (m : Spec.Module) (d : Spec.Decl) : Bool :=
  match d.value with
  | .code _ => true
  | .extern attr =>
    let n := d.name
    let _ : Decidable (SupportedWidth n) := by unfold SupportedWidth; infer_instance
    decide (SupportedWidth n) && !(Spec.isPanicCore n attr) && !(m.metaOf n).publicIO &&
    match emittedHelper n with
    | none => false
    | some f =>
      let _ : Decidable (DeclSignature d f) := by unfold DeclSignature; infer_instance
      decide (DeclSignature d f)

def checkSource (m : Spec.Module) (entry : Name) : Bool :=
  (Spec.checkTier1Ownership .bits32 m entry).isOk &&
  (Fir.Wasm.cachedDeclarationNames m.program).toList.all
    (fun n => decide ((m.metaOf n).initClass ≠ .simpleGround)) &&
  m.program.decls.toList.all (checkDeclaration m)

private theorem extern_ok {m : Spec.Module}
    (decls : ∀ d ∈ m.program.decls, checkDeclaration m d = true)
    {n : Name} {d : Spec.Decl} (find : m.program.findDecl? n = some d)
    {attr : Lean.ExternAttrData} (ext : d.value = .extern attr) :
    (m.metaOf n).publicIO = false ∧ SupportedWidth n ∧ Spec.isPanicCore n attr = false ∧
      ∀ f, emittedHelper n = some f → DeclSignature d f := by
  have eq : d.name = n := by simpa [Program.findDecl?] using Array.find?_some find
  subst n
  have ok := decls d (Array.mem_of_find?_eq_some find)
  simp only [checkDeclaration, ext, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
  refine ⟨ok.1.2, ok.1.1.1, ok.1.1.2, ?_⟩
  intro f made
  have typed := ok.2
  rw [made] at typed
  let _ : Decidable (DeclSignature d f) := by unfold DeclSignature; infer_instance
  exact of_decide_eq_true typed

theorem checkSource_sound {m : Spec.Module} {entry : Name}
    (ok : checkSource m entry = true) :
    Accepted m entry ∧
    (∀ n ∈ Fir.Wasm.cachedDeclarationNames m.program, (m.metaOf n).initClass ≠ .simpleGround) ∧
    PrivateScalarImports m ∧ TypedWords m := by
  simp only [checkSource, Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff,
    decide_eq_true_eq] at ok
  refine ⟨?_, ok.1.2, (fun _ _ find _ ext => (extern_ok ok.2 find ext).1),
    fun _ _ find _ ext => (extern_ok ok.2 find ext).2⟩
  unfold Accepted
  cases run : Spec.checkTier1Ownership .bits32 m entry with
  | ok _ => rfl
  | error e => rw [run] at ok; cases ok.1.1

end FirTalos.Binary.ExternalWords

import FirBlueprint.Targets.SignedInvoke
import FirBlueprint.Targets.NatAddAdmission

/-! Exact coverage of the existing pure-external admission union
on aligned integer-result calls. -/

open private validationExternals from Fir.Validation.LCNF
open Lean.Compiler

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.Signed

variable {rt : RuntimeState} {req : ExternalRequest} {res : ExternalResponse}
  {val : Value} {z : Int} {n : Nat} {payload : UInt64}


variable {ctx : Fir.Wasm.Context} {env : Env} {decl : LCNF.LetDecl .impure}
  {tail : LCNF.Code .impure} {after : RuntimeState} {op : Op} {cost : Nat}

theorem family (op : Op) : PureIntegerExternalName op.name := by
  cases op
  · exact .intOfNat
  · exact .intNeg
  · exact .intAdd
  · exact .intSub

private theorem notScalar {name : Name} {kind : BoxedScalarKind}
    (allowed : PureScalarExternalName name kind) : lookup? name = none := by
  cases allowed <;> rfl

theorem excluded {args : Array (LCNF.Arg .impure)} {impl : ExternalImpl}
    (call : decl.value = .fap op.name args) (tag : val = .object (.tagged payload)) :
    ¬PureExternalSupported ctx impl rt env decl tail after val cost := by
  rintro (integer | natural | scalar)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := integer
    rw [tag] at eq
    cases eq
  · obtain ⟨name, _, _, _, _, _, _, _, eq, allowed, _⟩ := natural
    have same := (LCNF.LetValue.fap.inj (eq.symm.trans call)).1
    have impossible : lookup? name = none := by cases allowed <;> rfl
    rw [lookup_iff.mpr same] at impossible
    contradiction
  · obtain ⟨name, _, _, _, _, _, _, _, eq, allowed, _⟩ := scalar
    have same := (LCNF.LetValue.fap.inj (eq.symm.trans call)).1
    have impossible : lookup? name = none := notScalar allowed
    rw [lookup_iff.mpr same] at impossible
    contradiction

theorem admission (site : ExternalCallShape ctx validationExternals rt env decl after val)
    (name : site.name = op.name) (resultKind : site.resultKind = .tobject)
    (aligned : site.parameterKinds = site.argumentKinds) (tail : LCNF.Code .impure) :
    ∃ z, Inputs rt op site.semanticArgs.toList z ∧ site.response = response rt z ∧
      ((∃ cost, PureExternalSupported ctx validationExternals rt env decl tail after val cost) ↔
        ¬small z) ∧
      (¬small z → PureIntegerExternalSupported ctx validationExternals rt env decl tail
        after val (bytes z)) := by
  have named : site.declaration.name = site.name := by
    have matching := (Array.find?_eq_some_iff_getElem.mp site.declarationFound).1
    simpa [Fir.LeanIR.Program.findDecl?] using matching
  have rn : (declarationExternalRequest site.declaration site.semanticArgs).name = op.name :=
    named.trans name
  obtain ⟨z, input, eq⟩ := (validation_iff rn).mp site.semanticCalled
  have large (big : ¬small z) :
      PureIntegerExternalSupported ctx validationExternals rt env decl tail after val (bytes z) := by
    have resp : site.response = semanticIntegerExternalResponse rt z := by
      rw [← eq, response, none_iff.mpr big]
    exact .intro site.name site.args site.rawArgumentCode site.argumentCode
      site.argumentKinds site.semanticArgs site.declaration z site.valueEq
      (by rw [name]; exact family op) site.nonempty site.declarationFound site.declarationExternal
      (by simpa [resultKind] using site.valueKind)
      site.argumentsCompiled site.declarationArgumentsCompiled site.argumentsEvaluated
      (by simpa [resultKind, aligned] using site.parameterSignature)
      (by simpa [resultKind] using site.resultCompiled)
      (by rw [← resp]; exact site.semanticCalled)
      (by rw [← resp]; exact site.nextRuntimeEq) (by rw [← resp]; exact site.sourceValueEq)
      (by rw [bytes, none_iff.mpr big])
  refine ⟨z, input, eq.symm, ⟨?_, fun big => ⟨_, Or.inl (large big)⟩⟩, large⟩
  rintro ⟨_, supported⟩ little
  cases h : tag? z with
  | none => exact none_iff.mp h little
  | some n =>
    have tag : val = .object (.tagged (UInt64.ofNat n)) := by
      rw [site.sourceValueEq, ← eq, tagged _ h]
    exact excluded (op := op) (args := site.args) (by rw [site.valueEq, name]) tag supported

end FirBlueprint.Targets.Signed

module

public import FirTalos.Binary.BinaryNamesValid
public import FirTalos.ExportRoutingRefinementLookups
import all Fir.Wasm.Validate

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Renaming

/-- Changing only the name of a function preserves its validation when the
module extension preserves every old call signature and module-wide typing
surface. -/
theorem original_valid {m n : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (ext : FirTalos.ExportRoutingRefinement.Extends m n)
    (globals : n.globalKinds = m.globalKinds)
    (memory : n.memory = m.memory)
    (one : validateFunction m f = .ok ())
    (name : Lean.Name) :
    validateFunction n { f with name := name } = .ok () := by
  obtain ⟨locals, labels, flow, checked, noBranches, results⟩ := validateFunction_facts one
  let c := validationContext m.checkIndex m f
  let d := validationContext n.checkIndex n { f with name := name }
  let f' := Renaming.renFun id f
  let d' := validationContext n.checkIndex n { f' with name := name }
  have calls : ∀ t ∈ callees f.body, ∃ k, FirTalos.callIndex? m t = some k := by
    intro t member
    obtain ⟨sig, signature⟩ := Renaming.checked_calls checked t member
    have signature : m.checkIndex.callSignature? t = some sig := by
      simpa [c, validationContext, CheckContext.callSignature?] using signature
    exact Renaming.resolved_of_signature
      ((Renaming.checkIndex_signature m t).symm.trans signature)
  have targetId : ∀ t : CallTarget, Renaming.renTarget id t = t := by
    intro t
    cases t with
    | runtime op =>
        have opId : Renaming.renOp id op = op := by cases op <;> rfl
        simpa [Renaming.renTarget] using congrArg CallTarget.runtime opId
    | declaration n => rfl
  have locSame : ∀ x, d'.localKind? (Fir.Wasm.Symbol.binaryLocalName x) = c.localKind? x :=
    fun x => Renaming.localKind?_validationContext_ren m id f x
  have L1 : Renaming.Alike id (fun t => ∃ k, FirTalos.callIndex? m t = some k) c d' := by
    refine ⟨?_, ?_, ?_, locSame, rfl, rfl⟩
    · intro t hasCall
      obtain ⟨k, found⟩ := hasCall
      have sig := (ext.call t k found).2
      change n.checkIndex.callSignature? (Renaming.renTarget id t) =
        m.checkIndex.callSignature? t
      rw [targetId t, Renaming.checkIndex_signature, Renaming.checkIndex_signature]
      exact sig.symm
    · change n.globalKinds = m.globalKinds
      exact globals
    · exact memory
  have L2 : Renaming.Alike id (fun t => ∃ k, FirTalos.callIndex? m t = some k) d d' := by
    refine ⟨fun t _ => by change n.checkIndex.callSignature? (Renaming.renTarget id t) = n.checkIndex.callSignature? t; rw [targetId t],
      rfl, rfl, locSame, rfl, rfl⟩
  have same1 := Renaming.check_opt L1 (some []) f.body calls
  have same2 := Renaming.check_opt L2 (some []) f.body calls
  have same : (checkInstructions d (some []) f.body).toOption =
      (checkInstructions c (some []) f.body).toOption :=
    same2.symm.trans same1
  have checked' : checkInstructions d (some []) f.body = .ok flow := by
    have optionEq : (checkInstructions d (some []) f.body).toOption = some flow := by
      rw [same, checked]
      rfl
    cases result : checkInstructions d (some []) f.body with
    | error err =>
        rw [result] at optionEq
        change none = some flow at optionEq
        cases optionEq
    | ok output =>
        rw [result] at optionEq
        change some output = some flow at optionEq
        have outputEq : output = flow := Option.some.inj optionEq
        cases outputEq
        rfl
  exact validateFunction_ok_of_nodup n { f with name := name } locals labels flow
    (by simpa [d] using checked') (by simp [noBranches]) (by simpa using results)

end FirTalos.RoutedOps

module

public import FirTalos.ExportRoutingRefinement
public import FirTalos.ExportRoutingRefinementCommute
public import FirTalos.HostedAdapterCoverage
public import FirTalos.ValidateCalls
import all FirTalos.ExportRoutingRefinementTransport
import all Fir.Wasm.Emit.TailCall

/-!
# Validation of the intermediate module

The compiler checks the unmodified source and the final routed output.
The same checks also validate the routed module before tail-call elimination.
Original bodies keep their successful validator flows under routing. A guard
is unchanged by the tail-call pass, so we read its validation from the output.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.ExportRoutingRefinement
open Lean Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open private CheckAgreement CheckAgreement.mk checkInstructions_toOption_transport
  from FirTalos.ExportRoutingRefinementTransport
open FirTalos.ValidateLaws (checkIndex_callSignature_eq)
variable {m r : Fir.Wasm.Module} {p : Plan}

private theorem Image.function_checked (img : Image m r p)
    (valid : validateModule m = .ok ()) {f : Fir.Wasm.Function}
    (mem : f ∈ m.functions.toList) (name : Name) :
    validateFunction r {f with name} = .ok () := by
  have checked := validateFunction_ok_of_validateModule m f valid mem
  obtain ⟨g, adapted⟩ := HostedSteps.function_of_checked checked
  cases tr : FirTalos.instructions m f [] f.body with
  | error e =>
    simp only [FirTalos.function, tr, Bind.bind, Except.bind] at adapted
    contradiction
  | ok code =>
    have agreement : CheckAgreement m (validationContext m.checkIndex m f)
        (validationContext r.checkIndex r {f with name}) := by
      refine CheckAgreement.mk ?_ ?_ (fun _ => rfl) ?_ rfl rfl
      · change m.memory = r.memory
        rw [img.data]
      · exact img.globalKinds valid
      · intro t i index
        change m.checkIndex.callSignature? t = r.checkIndex.callSignature? t
        rw [checkIndex_callSignature_eq, checkIndex_callSignature_eq]
        exact (img.stable.call t i index).2
    obtain ⟨locals, labels, flow, fc, noBranch, result⟩ := validateFunction_facts checked
    have same := checkInstructions_toOption_transport agreement [] f.body tr (some [])
    rw [fc] at same
    have fr : checkInstructions (validationContext r.checkIndex r {f with name})
        (some []) f.body = .ok flow := by
      cases run : checkInstructions (validationContext r.checkIndex r {f with name})
          (some []) f.body with
      | error e => rw [run] at same; cases same
      | ok found =>
        rw [run] at same
        have eq : flow = found := Option.some.inj same
        rw [eq]
    exact validateFunction_ok_of_nodup r {f with name} locals labels flow fr
      (by rw [noBranch]; rfl) result

theorem route_valid_before_tail {exports : Array Name}
    (before : validateModule m = .ok ()) (ok : route m exports = .ok r)
    (after : validateModule (tailModule r) = .ok ()) :
    validateModule r = .ok () := by
  have img := (route_image before ok).1
  apply validateModule_replaceFunctions (tailModule r) r.functions after
    (rewriteFunctions_preservesNames _).symm (collectRuntimeOps_rewriteFunctions _).symm
    (rewriteFunctions_preservesCheckIndex _).symm
    (rewriteFunctions_preservesLazyCacheInitializersValid _).symm
  intro f member
  have mem : f ∈ r.functions := by simpa using member
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
  rw [← atBang hi]
  have row := img.row i hi
  have good := img.valid i hi
  cases eq : (plan m exports).row i with
  | original j =>
    rw [eq] at row good
    have hj : j < m.functions.size := good
    have check := img.function_checked before (f := m.functions[j]!)
      (by rw [atBang hj]; simp) r.functions[i]!.name
    rw [validateFunction_context_eq (left := tailModule r) (right := r) _
      (rewriteFunctions_preservesCheckIndex r) rfl]
    rw [row]; exact check
  | cached s otherName =>
    have same : (rewriteFunction r.functions[i]!).1 = r.functions[i]! := by
      rw [row, eq]
      simp [Row.symbolic, loadBody, rewriteFunction, containsDirectSelfTailCall,
        instructionContainsDirectSelfTailCall]
    apply validateFunction_ok_of_validateModule _ _ after
    have hmem : r.functions[i]! ∈ (tailModule r).functions := Array.mem_map.mpr
      ⟨r.functions[i]!, by rw [atBang hi]; exact Array.getElem_mem _, same⟩
    simpa [tailModule] using hmem

end FirTalos.ExportRoutingRefinement

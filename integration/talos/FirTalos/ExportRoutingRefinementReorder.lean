module

public import FirTalos.ExportRoutingRefinementBehavior
public import FirTalos.ExportRoutingRefinementPrecheck
public import FirTalos.ExportRoutingRefinementFresh
import all FirTalos.HostedBackend

/-!
# Recovering a routed input for tail-call refinement

An actual hosted artifact supplies the lookup, the final adapter success
and both symbolic validations. The decision to route first is confined
to the proof. The generated module and its public ABI stay unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.TailCall
open Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Correctness FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.GenericTargetMachine FirTalos.HostedTrace FirTalos.TailCallRefinement
open private hostedCompile_lower_and_route from FirTalos.HostedBackend

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {name : Name}
  {m n : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
  {art : CompiledArtifact FirTalos.hostedBackend program entries name}

private theorem lowering_parts {output : Fir.Wasm.Module}
    (compiled : lowerWithTailCalls program = .ok output) :
    ∃ raw, Fir.Wasm.lower program = .ok raw ∧ validateModule raw = .ok () ∧
      output = tailModule raw := by
  obtain ⟨raw,lowered,_⟩ := Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables compiled
  unfold lowerWithTailCalls at compiled
  simp only [lowered, Except.mapError, Bind.bind, Except.bind] at compiled
  cases e : eliminateDirectSelfCalls raw true with
  | error _ => rw [e] at compiled; contradiction
  | ok r =>
    rw [e] at compiled
    obtain ⟨valid,_,eq⟩ := eliminateDirectSelfCalls_module_eq e
    exact ⟨raw,lowered,valid,(Except.ok.inj compiled).symm.trans eq⟩

/-- Information at the original definition index, before either pass. -/
structure Reordered (art : CompiledArtifact FirTalos.hostedBackend program entries name)
    (m n : Fir.Wasm.Module) (r : Fir.Wasm.Emit.TailCall.Result) : Prop where
  lowered : Fir.Wasm.lower program = .ok m
  valid : validateModule m = .ok ()
  routed : route m entries = .ok n
  elim : eliminateDirectSelfCalls n true = .ok r
  output : art.artifact.symbolic = r.module
  exported : name ∈ m.exports
  found : m.functions.findIdx? (·.name == name) = some art.exportSymbol.sourceIndex
  index : art.exportSymbol.functionIndex = m.imports.size + art.exportSymbol.sourceIndex
  abi : art.abi = symbolicFunctionAbi m.functions[art.exportSymbol.sourceIndex]!

/-- The public ABI gives exactly the number of arguments needed to apply
the tail simulation to the corresponding routed row. -/
theorem Reordered.arity (h : Reordered art m n res)
    {init : TargetInit} (args : init.args.size = (show HostedAbi from art.abi).params.length)
    (f : Fir.Wasm.Function) (atRow : n.functions[art.exportSymbol.sourceIndex]? = some f) :
    init.args.size = f.params.size := by
  have img := (route_image h.valid h.routed).1
  have bound := (selected h.found).1
  have bound' := Nat.lt_of_lt_of_le bound img.stable.size
  have same := Option.some.inj (atRow.symm.trans (Array.getElem?_eq_some_getElem! _ _ bound'))
  subst f
  rw [img.stable.params _ bound, args, h.abi]
  simp [symbolicFunctionAbi]

theorem reorder_of_stable
    (a : CompiledArtifact FirTalos.hostedBackend program entries name)
    (unchanged : ∀ m, Fir.Wasm.lower program = .ok m → validateModule m = .ok () →
      ∀ f ∈ m.functions, f.name ∈ m.initializers → (rewriteFunction f).1 = f) :
    ∃ m n r, Reordered a m n r := by
  obtain ⟨out,compiled,routed⟩ := hostedCompile_lower_and_route a.compiled
  have valid := Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success compiled
  obtain ⟨m,lowered,checked,rfl⟩ := lowering_parts compiled
  obtain ⟨exported,found,index,abi⟩ := route_lookup (after := a.artifact) valid routed a.exported
  obtain ⟨n,early,finalEq⟩ := route_tailModule_commute routed checked (by
    intro f mem init y kind
    rcases kind with rfl | fresh
    · exact unchanged m lowered checked f mem init
    · exact freshName_noRewrite m f y checked (by simpa using mem) (by simpa using fresh))
  have after : validateModule (tailModule n) = .ok () := by
    rw [finalEq]
    exact adapt_source_valid a.artifact.adaptedFromSource
  obtain ⟨r,elim,_⟩ := eliminateDirectSelfCalls_total n
    (route_valid_before_tail checked early after)
  have output : a.artifact.symbolic = r.module :=
    finalEq.symm.trans (eliminateDirectSelfCalls_module_eq elim).2.2.symm
  rw [tailModule_findIdx] at found
  refine ⟨m,n,r,lowered,checked,early,elim,output,exported,found,index,?_⟩
  have bound := (selected found).1
  have old := Array.getElem?_eq_some_getElem! _ _ bound
  have new := Array.getElem?_eq_some_getElem! (tailModule m).functions _ (by
    rw [tailModule_functionSize]
    exact bound)
  simp only [tailModule, Array.getElem?_map, old, Option.map_some] at new
  rw [abi]
  change symbolicFunctionAbi ((m.functions.map fun f => (rewriteFunction f).1)[_]!) = _
  rw [← Option.some.inj new]
  obtain ⟨_,params,results,_⟩ := rewriteFunction_preservesHeader m.functions[a.exportSymbol.sourceIndex]!
  simp only [symbolicFunctionAbi,params,results]

end FirTalos.ExportRoutingRefinement

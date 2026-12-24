import FirTalos.HostedClosureApplicationSource
import FirTalos.HostedClosureUnaryBehavior

/-!
# Hosted refinement for a fresh unary closure application

A regular unary caller constructs a closure with no captures and applies
it to its parameter. This covers both returning an extended closure over
the parameter and calling a saturated identity. No ownership-checker
acceptance or source-execution premise is required.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open Lean.Compiler.LCNF.ImpureType (tobject)

namespace UnaryClosure
variable {mod : Spec.Module} {entry f : Name} {entryDecl fDecl : Spec.Decl}
    {x k z p0 : FVarId} {arity : Nat} {entries : Array Name}
    {art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry}
    {oracle : Spec.ExternalOracle .bits32}

/-- This application satisfies the full hosted contract, including
ownership at return and a strict cut if either allocation runs out of room. -/
theorem Routed.meetsContract
    (route : Routed art f arity)
    (noInit : mod.initOrder = []) (freshBinder : k ≠ x)
    (entryFound : mod.program.findDecl? entry = some entryDecl)
    (entryRegular : (mod.metaOf entry).initClass = .regular)
    (entryParams : entryDecl.params = #[closureSourceParam x tobject])
    (entryType : entryDecl.type = tobject)
    (entryBody : entryDecl.value = .code (closureApplicationBody f x k z))
    (fFound : mod.program.findDecl? f = some fDecl)
    (fRegular : (mod.metaOf f).initClass = .regular)
    (fMeta : (mod.metaOf f).boxedABI = true)
    (fAbi : Spec.boxedABI fDecl = true)
    (fParams : fDecl.params[0]? = some (closureSourceParam p0 tobject))
    (arityEq : fDecl.params.size = arity)
    (calleeCase : 1 < arity ∨
      (arity = 1 ∧ fDecl.value = .code (.return p0) ∧ fDecl.type = tobject))
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt := by
  obtain ⟨fits,formed⟩ := first_slot fFound fMeta fAbi fParams rfl arityEq
  have pos : 0 < arity := by
    rcases calleeCase with more | ⟨same,_⟩ <;> omega
  apply meetsContract_of_outcome (fun h v => result h f arity v)
    entryFound entryParams rfl services tgt
  · intro src v args typed start caches
    exact ⟨resultOwned entryFound entryParams rfl args start (formed v typed),
      resultGenuine start caches⟩
  · intro v typed rt src
    exact ⟨_,closureApplicationSource_run (rt := rt) src noInit freshBinder
      entryFound entryRegular entryParams entryType entryBody typed.matches
      fFound fRegular fMeta fAbi fParams arityEq calleeCase⟩
  · intro input init v args typed start
    exact route.behavior pos fits args typed services tgt start

end UnaryClosure

end FirTalos.HostedSteps

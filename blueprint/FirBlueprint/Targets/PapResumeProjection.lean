import FirBlueprint.Targets.PapResumeCallee
import FirBlueprint.Targets.PapResumeRead
import FirBlueprint.Targets.PapResumeTest
import FirBlueprint.Targets.ReturnProjectionCallee

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets


/-- Transfer a producer's projection proof directly to a structured
callee path. The exact return postcondition determines the word and
the store, even when the adapter appends a terminal instruction. -/
theorem projection_structured_of_wp
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env} {rt : RuntimeState}
    {site : SaturatedClosureCallSite ctx decl env} (r : SaturatedClosureCallResolution ctx rt site)
    {sm : Fir.Wasm.Module} {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {impl : ExternalImpl} {provider : ConcreteExternalImpl} {consumed : RuntimeState}
    {w : RefinementWitness} {reserve : Nat}
    {post : RuntimeState → Value → Wasm.Store Host → RefinementWitness → Prop}
    {id : FVarId} (body : r.calleeCode = .return id)
    (proved : SaturatedCallee r sm target hosts impl provider consumed w reserve post) :
    StructuredCallee r sm target.wasmModule hosts.env impl provider consumed w reserve post := by
  intro start ix fn args call found state related typed count _
  obtain ⟨callee, sf, tf, next, value, after, w', physical, keep, contexts, run⟩ :=
    proved start ix args call state related typed count
  have same := run.successful.functionFound
  rw [found] at same
  obtain rfl := Option.some.inj same
  have wp := run.successful.body
  rw [body] at wp
  obtain ⟨sameStore, len, j, rest, shape, read⟩ := projection_body_read wp
  subst after
  refine ⟨next, value, start, w', physical, (fn.toLocals args).values, 3,
    keep, contexts.sourceCodeResult run.successful.sourceResult, run.witnessTransport,
    run.successful.runtimeRelated, run.successful.failureClear, run.successful.valueRelated, ?_⟩
  have entry := functionEntry_eq_toLocals fn start args [] len
  rw [List.append_nil] at entry
  rw [entry, shape]
  exact structuredProjection_ret_path rest _ _ _ _ j physical read


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

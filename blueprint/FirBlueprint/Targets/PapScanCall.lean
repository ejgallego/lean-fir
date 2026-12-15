import FirBlueprint.Targets.PapScanChain
import FirBlueprint.Targets.PapScanMinimal
import FirBlueprint.Targets.CallMatcherCriterion
import FirTalos.ConcreteStructuredSimulation

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- At an active closure call, the adapted tape and local alignment supply
the compiler equations. The source prefix supplies the target and arity.
A direct transfer with unchanged frames fixes the split, leaving only
the matcher and the direction of ABI refinement to check. -/
theorem selected_call
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {labels : LabelContext} {rt : RuntimeState} {env : Env} {st : Wasm.Store Host}
    {locals : Wasm.Locals} {tape : Wasm.Program} {w : RefinementWitness}
    {s mid t : MachineState} {physical : StructuredWasmState Host}
    {decl : LCNF.LetDecl .impure} {k body : LCNF.Code .impure}
    {id : FVarId} {args : Array (LCNF.Arg .impure)}
    {impl : ExternalImpl} {entry : Name} {inputs : Array Value} {n : Nat}
    {v : Value} {vs : Array Value}
    (supported : WasmSupported ctx.program)
    (selected : ctx.closureCandidates? = some (candidates ctx.program))
    (host : impl.Implements NoClosureInjection)
    (enough : ∀ d, ctx.program.findDecl? entry = some d → d.params.size ≤ inputs.size)
    (path : ExecSteps impl n (initialState ctx.program entry inputs) s)
    (focus : ConcreteStructuredCodeFocus ctx sym fn labels rt env (.let decl k)
      st locals tape w s physical)
    (aligned : ConcreteResidualLocalAlignment ctx ctx.program (.let decl k))
    (call : decl.value = .fvar id args)
    (stage : coreStep s = .next mid)
    (pending : mid.control = .invokeValue v vs)
    (step : coreStep mid = .next t)
    (entered : t.control = .code body)
    (same : t.frames = mid.frames) :
    ∃ code prefixCode rest index,
      compileLetValue ctx decl = .ok code ∧
      instructions sym fn labels code = .ok prefixCode ∧
      findFVar? (functionBindings fn) decl.fvarId = some index ∧
      tape = prefixCode ++ .localSet index :: rest ∧
      CodeAdaptedWithSuffix ctx sym fn labels k rest ∧
      ReconstructedCall ctx decl code s t body ∧
      ∃ site : SaturatedClosureCallSite ctx decl s.env, ∃ target ks fixed,
        (∀ other : SaturatedClosureCallSite ctx decl s.env, other = site) ∧
        target ∈ candidates ctx.program ∧ target.value = .code body ∧
        declarationParameterKinds? ctx.program target = some ks ∧
        fixed + site.argumentKinds.size = ks.size ∧
        (∀ branch,
          let row : List Instruction × List Instruction :=
            ([.localGet site.closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
              branch)
          let emit := compileClosureCandidatesForTarget ctx.program decl.fvarId site.closureId
            site.resultKind site.argumentCode site.argumentKinds
          row ∈ (candidates ctx.program).toList.flatMap emit ↔
            row ∈ ctx.program.decls.toList.flatMap emit) ∧
        ((∃ r : SaturatedClosureCallResolution ctx s.runtime site, ∀ other, other = r) ↔
          HasCallMatcher site target ks.size fixed ∧
          ¬ CallGap site target (ks.extract fixed ks.size)) := by
  obtain ⟨code, prefixCode, rest, index, compile, adapt, slot, suffix, tapeEq⟩ :=
    focus.adapted.let_eq
  have reached := execSteps_origin host (initial_origin (by intros; contradiction) enough)
    (fun _ => coreStep_origin (programOrigin_of_coverage supported (papCoverage_targets ctx.program)))
    (fun _ _ _ state ok => resume_origin_noInjection state ok) path
  have reconstructed := reconstruct_call (names := some (targets ctx.program))
    supported selected reached focus.sourceControlEq call compile
    (fun kind eq => aligned.letHead (by
      simp [effectiveLetValueKind, letValueKind, call, eq, Bind.bind, Except.bind, Pure.pure,
        Except.pure])) stage pending step entered same
  obtain ⟨site, target, ks, fixed, unique, mem, codeEq, params, count, criterion⟩ :=
    reconstructed_matcher_criterion reconstructed
  rw [selected, Option.getD_some] at mem
  have named := ((mem_filteredDecls_iff ctx.program (targets ctx.program) target).mp mem).2
  refine ⟨code, prefixCode, rest, index, compile, adapt, slot, tapeEq, suffix,
    reconstructed, site, target, ks, fixed, unique, Array.mem_toList_iff.mp mem,
    codeEq, params, count, ?_, criterion⟩
  intro branch
  exact (mem_closureCandidateRows_filtered_iff_all_of_matcher ctx.program decl.fvarId
    site.closureId site.resultKind site.argumentCode site.argumentKinds (targets ctx.program)
    (fn := target.name) (arity := ks.size) (fixed := fixed)
    (row := ([.localGet site.closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
      branch)) rfl).trans (and_iff_right named)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

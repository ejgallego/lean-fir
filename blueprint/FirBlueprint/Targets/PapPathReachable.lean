import FirBlueprint.Targets.PapPathRows
import FirBlueprint.Targets.PapPathCases
import FirBlueprint.Targets.PapPathResolver
import FirBlueprint.Targets.PapPathExecution
import FirBlueprint.Targets.PapPathIngress
import FirBlueprint.Targets.PapPathCandidate
import FirBlueprint.Targets.PapPathSite
import FirBlueprint.Targets.PapPathFocus
import FirBlueprint.Targets.PapPathCompare
import FirBlueprint.Targets.DispatchCapacity
import FirTalos.ConcreteSupportedPipeline

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Compare the two dispatch tapes at a reached let in a common module.
This is a local change to the caller. Relocating the surrounding module
would also require transporting its imports and declaration indices. -/
theorem reachable_dispatch
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {labels : LabelContext} {st : Wasm.Store Host} {locals : Wasm.Locals}
    {tape : Wasm.Program} {w : RefinementWitness} {s mid t : MachineState}
    {physical : StructuredWasmState Host} {decl : LCNF.LetDecl .impure}
    {k : LCNF.Code .impure} {id : FVarId} {args : Array (LCNF.Arg .impure)}
    {v : Value} {vs : Array Value}
    (ordinary : ctx.closureCandidates? = none)
    (focus : ConcreteStructuredCodeFocus ctx sm sf labels s.runtime s.env (.let decl k)
      st locals tape w s physical)
    (aligned : ConcreteResidualLocalAlignment ctx ctx.program (.let decl k))
    (call : decl.value = .fvar id args)
    (stage : coreStep s = .next mid)
    (pending : mid.control = .invokeValue v vs)
    (step : coreStep mid = .next t)
    {impl : ExternalImpl} {entry : Name} {inputs : Array Value} {n : Nat}
    (supported : WasmSupported ctx.program)
    (host : impl.Implements NoClosureInjection)
    (enough : ∀ d, ctx.program.findDecl? entry = some d → d.params.size ≤ inputs.size)
    (path : ExecSteps impl n (initialState ctx.program entry inputs) s)
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt sm = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (dispatch : w.closureDispatch = st.host.closureDispatch)
    (descriptors : w.closureDescriptors = st.host.closureDescriptors)
    (capacity : ∀ loc consumed fn arity (caps : Array Value),
      Fir.LeanIR.Impure.takeClosureApplication s.runtime loc =
        .ok (consumed, fn, arity, caps) →
      v = .object (.heap loc) →
      ∀ l cell, findCell? s.runtime.heap l = some cell → cell.live = true →
        cell.rc + caps.toList.countP (fun a =>
          match a with | .object (.heap x) => x == l | _ => false) < UInt32.size) :
    let names := targets ctx.program
    let filtered := { ctx with closureCandidates? := some (candidates ctx.program) }
    ∃ site : SaturatedClosureCallSite ctx decl s.env, ∃ ci ri addr loc consumed fn arity caps
        source short rest, ∃ cs : List (ClosureCandidateCase sm sf labels target.wasmModule
          hosts.spec st site.closureId ci addr),
      site.sourceClosure = .object (.heap loc) ∧
      Fir.LeanIR.Impure.takeClosureApplication s.runtime loc =
        .ok (consumed, fn, arity, caps) ∧
      names.contains fn = true ∧ caps.size < arity ∧
      (Nonempty (SaturatedClosureCallResolution ctx s.runtime site) ↔
        Nonempty (SaturatedClosureCallResolution filtered s.runtime (selectSite names site))) ∧
      compileLetValue filtered decl = .ok source ∧
      instructions sm sf labels source = .ok short ∧
      CodeAdaptedWithSuffix ctx sm sf labels k rest ∧
      let resume := Wasm.Instruction.localGet ri :: .localSet ri :: rest
      tape = resolvedClosureCandidateChain cs ++ resume ∧
      short ++ .localSet ri :: rest =
        resolvedClosureCandidateChain (cs.filter fun c => names.contains c.function) ++ resume ∧
      DispatchComparison target.wasmModule hosts.env st locals physical.frames
        tape (short ++ .localSet ri :: rest) resume
        (∃ d ∈ ctx.program.decls, ∃ branch,
          ([.localGet site.closureId, .call (.runtime (.closureMatches fn arity caps.size))],
            branch) ∈ compileClosureCandidatesForTarget ctx.program decl.fvarId site.closureId
              site.resultKind site.argumentCode site.argumentKinds d)
        (fun after body => ∃ c, cs.find? (fun c => c.matched != 0) = some c ∧
          c.function = fn ∧ c.arity = arity ∧ c.fixed = caps.size ∧
          c.nextStore = after ∧ c.targetBody = body) := by
  intro names filtered
  obtain ⟨site, code, full, rest, ci, ri, addr, loc, consumed, fn, arity, caps,
    compiled, numeric, tapeEq, suffix, closureFound, resultFound, read, mapped, heap, closure, _, take, _⟩ :=
    dispatch_focus ordinary focus aligned call stage pending step
  have reached := stateOrigin_targets_of_execSteps supported host enough path
  obtain ⟨⟨cell, found, live, obj⟩, kept, strict, _⟩ :=
    takeClosure_of_closureHeap_targets reached.heap take
  have value := closure.symm.trans heap
  have room := saturated_capture_capacity found live (.of_bound (capacity _ _ _ _ caps take value))
  obtain ⟨cs, rows, _, numericEq⟩ :=
    closureDispatch_executableCandidates_of_compiled site
      (saturatedClosureCandidateAdapterResolver_of_pipeline adapted resolved) compiled numeric
      focus.stateRelated.1 dispatch descriptors mapped found live obj room take
      closureFound resultFound
  rw [ordinary, Option.getD_none] at rows
  have small := instructions_compileClosureDispatch_filteredCases (ctx := ctx) cs rfl
    rows.symm (keepRow_matcher names site.closureId)
    (closureCandidateRows_filtered_eq_filter_keepRow _ names _ _ _ _ _) closureFound resultFound
  have criterion := exists_closureCandidate_matched_ne_zero_iff cs rows focus.stateRelated.1
    dispatch descriptors mapped found live obj
  refine ⟨site, ci, ri, addr, loc, consumed, fn, arity, caps, _, _, rest, cs, heap, take,
    kept, strict, resolution_iff_selectSite_of_closureOrigin names site ordinary reached.heap,
    compileLetValue_selectSite names site, small, suffix, ?_⟩
  dsimp only
  rw [tapeEq, numericEq, List.append_assoc, List.append_assoc]
  exact ⟨rfl, rfl, compare_dispatch cs criterion focus.stateRelated.1 dispatch descriptors
    mapped found live obj kept read (resolveHosts_satisfy_of_adapt adapted resolved)
      focus.stateRelated.clearFailure _ _⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

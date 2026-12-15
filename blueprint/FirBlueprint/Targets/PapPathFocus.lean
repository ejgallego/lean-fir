import FirBlueprint.Targets.PapScanCall

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Recover the address, both local indices and the actual dispatch code
from the focused let and two source steps. The invocation need not be
saturated. Its source control after the transfer is unrestricted. -/
theorem dispatch_focus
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
    (step : coreStep mid = .next t) :
    ∃ site : SaturatedClosureCallSite ctx decl s.env, ∃ source code rest ci ri addr loc
        consumed fn arity captures,
      compileLetValue ctx decl = .ok source ∧
      instructions sm sf labels source = .ok code ∧
      tape = code ++ .localSet ri :: rest ∧ CodeAdaptedWithSuffix ctx sm sf labels k rest ∧
      findFVar? (functionBindings sf) site.closureId = some ci ∧
      findFVar? (functionBindings sf) decl.fvarId = some ri ∧
      locals.get ci = some (.i32 (UInt32.ofNat (addr : Word32).value)) ∧
      w.locations.lookup? loc = some addr ∧ site.sourceClosure = .object (.heap loc) ∧
      site.sourceClosure = v ∧ site.semanticArgs = vs ∧
      Fir.LeanIR.Impure.takeClosureApplication s.runtime loc =
        .ok (consumed, fn, arity, captures) ∧
      invokeDecl {mid with runtime := consumed} fn (captures ++ vs) = .next t := by
  obtain ⟨source, code, rest, ri, compiled, adapted, result, suffix, tapeEq⟩ :=
    focus.adapted.let_eq
  obtain ⟨lookup, eval, nonempty, _, midEq⟩ :=
    closure_stage_invert focus.sourceControlEq call stage pending
  obtain ⟨site, closure, values, _, _, _⟩ := closure_compiled_witness (names := none)
    call nonempty compiled lookup eval (fun kind eq => aligned.letHead (by
      simp [effectiveLetValueKind, letValueKind, call, eq, Bind.bind, Except.bind,
        Pure.pure, Except.pure])) ordinary
  obtain ⟨loc, consumed, fn, arity, captures, heap, take, enter⟩ :=
    closure_invoke_invert pending step
  have heapEq := closure.trans heap
  have mapped := site.sourceLookup.trans (congrArg some heapEq)
  obtain ⟨ci, _, word, found, _, read, repr⟩ := focus.stateRelated.2.2 mapped
  obtain ⟨addr, rfl, address⟩ := repr.heapAddress
  refine ⟨site, source, code, rest, ci, ri, addr, loc, consumed, fn, arity, captures,
    compiled, adapted, tapeEq, suffix, found, result, read, address, heapEq, closure, values, ?_, enter⟩
  simpa only [midEq] using take


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

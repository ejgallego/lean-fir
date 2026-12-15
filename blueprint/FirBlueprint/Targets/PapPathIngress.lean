import FirBlueprint.Targets.CallTakeInversion
import FirBlueprint.Targets.OriginReachable
import FirBlueprint.Targets.PapScanChain
import FirBlueprint.Targets.PapScanMinimal

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Any state reached from an empty-heap initial state of a Wasm-supported
program under a non-injecting host preserves the closure-origin invariant
for `targets p`, with no assumptions on control state, saturation, or
declaration name uniqueness. -/
theorem stateOrigin_targets_of_execSteps
    {p : ImpureProgram} {impl : ExternalImpl} {entry : Name} {inputs : Array Value}
    {steps : Nat} {s : MachineState}
    (supported : WasmSupported p)
    (host : impl.Implements NoClosureInjection)
    (enough : ∀ d, p.findDecl? entry = some d → d.params.size ≤ inputs.size)
    (path : ExecSteps impl steps (initialState p entry inputs) s) :
    StateOrigin p (targets p) s :=
  execSteps_origin host (initial_origin (by intros; contradiction) enough)
    (fun _ => coreStep_origin (programOrigin_of_coverage supported (papCoverage_targets p)))
    (fun _ _ _ state ok => resume_origin_noInjection state ok) path

/-- Under the `ClosureOrigin p (targets p)` heap invariant, any successful
`takeClosureApplication` witnesses a live closure cell whose function is in
`targets p`, whose captured arguments are strictly fewer than its arity, and
whose source declaration belongs to `candidates p` with matching arity. -/
theorem takeClosure_of_closureHeap_targets
    {p : ImpureProgram} {rt rt' : RuntimeState} {loc : Location}
    {fn : Name} {arity : Nat} {caps : Array Value}
    (valid : ClosureHeap (ClosureOrigin p (targets p)) rt.heap)
    (take : takeClosureApplication rt loc = .ok (rt', fn, arity, caps)) :
    (∃ cell, findCell? rt.heap loc = some cell ∧
        cell.live = true ∧ cell.object = .closure fn arity caps) ∧
      (targets p).contains fn = true ∧
      caps.size < arity ∧
      (∃ target, p.findDecl? fn = some target ∧
        target ∈ candidates p ∧ target.params.size = arity) := by
  obtain ⟨cell, found, live, obj, _⟩ := takeClosure_invert take
  obtain ⟨inTargets, target, declFound, arityEq, ltArity⟩ :=
    valid loc cell fn arity caps found live obj
  have declMem : target ∈ p.decls := Array.mem_of_find?_eq_some declFound
  have nameEq : target.name = fn := beq_iff_eq.mp
    (Array.find?_some (p := fun d : LCNF.Decl .impure => d.name == fn) declFound)
  have nameMem : target.name ∈ targets p := by
    rw [nameEq]
    exact Array.contains_iff_mem.mp inTargets
  have candMem : target ∈ candidates p :=
    Array.mem_toList_iff.mp ((mem_filteredDecls_iff p (targets p) target).mpr ⟨declMem, nameMem⟩)
  exact ⟨⟨cell, found, live, obj⟩, inTargets, ltArity, ⟨target, declFound, candMem, arityEq.symm⟩⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

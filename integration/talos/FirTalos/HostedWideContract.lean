import FirTalos.HostedSimpleGround

/-!
# The contract of the hosted backend with closures

`hosted_wide_correct` is the theorem on whole runs for every program that the
wide ownership check accepts.

`late_target_fails` shows why it has the premise `ClosuresResolve`. No stage of
the hosted backend compares the length of the closure tables with the 32-bit
fields of a closure. A closure of a function that is too late in the table
cannot be allocated.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement

/-- **The hosted backend is correct for programs with closures.** The theorem differs from
`compiled_meetsContract_hosted` in two places: only the wide check has to accept the program, and the closure tables
of the module resolve. -/
theorem hosted_wide_correct {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entries : Array Name}
    {entry : Name} (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : WideAccepted mod entry) (request : entry ∈ entries)
    (noApply : ∀ d ∈ mod.program.decls, applyArity? d.name = none)
    (known : ClosuresResolve art.artifact.symbolic)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (related : OracleRel mod (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt) :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  refine compiled_meetsContract_hosted art src tgt accepted (.inr ⟨noApply, fun m lowered => ?_⟩) request admissible
    related
  obtain ⟨n, r, order⟩ := reordered_of_compile_eq art lowered
  have routed := (route_image order.valid order.routed).1.data
  have tails := (eliminateDirectSelfCalls_module_eq order.elim).2.2
  have dispatch : r.module.closureDispatch = m.closureDispatch := by rw [tails, routed]
  have descriptors : r.module.closureDescriptors = m.closureDescriptors := by rw [tails, routed]
  have ops : r.module.runtimeOperations = m.runtimeOperations := by rw [tails, routed]
  rw [order.output] at known
  intro f arity fixed ks result used
  have := known f arity fixed ks result (ops ▸ used)
  simpa only [ClosureTables.ofModule, dispatch, descriptors, ops] using this

/-- **The premise `ClosuresResolve` does not follow from a successful compilation.** The position of a function in
the closure table is a natural number, and no stage of the hosted backend bounds it. If a partial application uses
a function whose position does not fit 32 bits, no heap can serve it: the allocation stops with an error that is
not an exhaustion of the memory. The source builds this closure. -/
theorem late_target_fails {m : Fir.Wasm.Module} {f : Name} {arity fixed : Nat} {ks : Array AbiKind} {result : AbiKind}
    (used : RuntimeOp.partialApply f arity fixed ks result ∈ m.runtimeOperations) {i : Nat}
    (position : ClosureDispatchTable.resolve? m.closureDispatch f = some i) (late : UInt32.size ≤ i) :
    ¬ ClosuresResolve m ∧ ∀ state captures, ks.size = captures.size → captures.size < arity →
      allocateClosure state m.closureDispatch m.closureDescriptors f arity ks captures =
        .error (.target (.headerValueOverflow "closure target id" i)) := by
  have none_ : closureTargetId m.closureDispatch f = .error (.target (.headerValueOverflow "closure target id" i)) := by
    simp [closureTargetId, position, uint32Field, Nat.not_lt.mpr late]
  refine ⟨fun all => ?_, fun state captures count less => ?_⟩
  · have yes := all _ _ _ _ _ used
    simp [ClosureTables.resolves, ClosureTables.ofModule, none_, Except.isOk, Except.toBool] at yes
  · simp [allocateClosure, count, less, none_, bind, Except.bind]

end FirTalos.HostedSteps

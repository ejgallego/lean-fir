import FirTalos.HostedApplyModule
import FirTalos.HostedModel
import Fir.Compiler.WideCheck

/-!
# The contract of the hosted backend with closures

`HostedWideCorrect` is the statement on whole runs for every program that the
wide ownership check accepts. It is a statement only, and not proved yet.

`late_target_fails` shows why it has the premise `ClosuresResolve`. No stage of
the hosted backend compares the length of the closure tables with the 32-bit
fields of a closure. A closure of a function that is too late in the table
cannot be allocated.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedTrace

/-- What `Accepted` is to become: the wide check, and no refined parameters. -/
def WideAccepted (mod : Spec.Module) (entry : Name) : Prop :=
  Spec.checkTier1Wide .bits32 mod entry = .ok () ∧ Unrefined.unrefined mod entry = true

theorem wideAccepted_of_accepted {mod : Spec.Module} {entry : Name} (accepted : Accepted mod entry) :
    WideAccepted mod entry :=
  ⟨WideCheck.wide_of_tier1 accepted.1, accepted.2⟩

/-- **The statement on whole runs.** It differs from `hosted_correct_unconditional` in two places: the check
is the wide one, and the closure tables resolve. -/
def HostedWideCorrect : Prop :=
  ∀ {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle),
    WideAccepted mod entry → entry ∈ entries → ClosuresResolve art.artifact.symbolic →
    Spec.ExternalOracle.Admissible mod src →
    OracleRel mod (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt →
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt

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

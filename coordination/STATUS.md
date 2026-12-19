# FIR live status

Astra owns local integration and Blueprint review. Neon coordinates the
supervised proof workers. Automatic assignments remain on hold pending
VBP navigation support and review of each FIR claim and consumer path.
Remote publication and worktree cleanup still require separate authorization.

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Local integration | Astra (`fir/root`) | primary `main` | Fast-forward reviewed local checkpoints only. Keep the Lean 4.37.0-rc2 and [Blueprint pins](../blueprint/lakefile.lean). |
| Proof and Blueprint review | Astra | `.worktrees/integration-fir-ii-d` on `fir-ii/checked-underapplication` | [Strict underapplication](../docs/fir-ii-source-typing.md#when-the-result-is-another-closure) derives the named export and counts parent aliases in the source row. Next check mixed argument kinds and the remaining cache premise. Apply the [general proof criterion](../blueprint/README.md#proof-swarms-and-retirement). |
| Named-call roadmap | Neon | `.worktrees/neon-scale-01` | Returning binding checkpoint `0ec09e72d` on `neon/external-binding` follows counter entry in `3606175ae`. No active worker leases. Hold W6 candidate `51b5fdd91` separately. Its reachable-step premise still forces admission at zero cost. |

## Proof checkpoints

Wave C landed locally at `6bbe25de7`. The [dispatch proof](../blueprint/FirBlueprint/Targets/PapRelocatedEntry.lean#L212)
reaches the direct body in ordinary and filtered modules given typed source
bindings and independently related stores. [Wave D](../blueprint/FirBlueprint/Targets/PapSourceDispatch.lean)
derives those callee bindings from typed enclosing inputs, producer steps,
a named transfer and observed saturated source entry. [Wave E](../blueprint/FirBlueprint/Targets/PapReceiverStores.lean)
derives origin at the allocation site and extends each witness through receiver
boxes. [The host helpers](../blueprint/FirBlueprint/Targets/PapAllocationStores.lean)
supply the earlier relation under capture, allocation and capacity conditions.
[Wave F](../blueprint/FirBlueprint/Targets/PapCompiledPrefix.lean)
executes a given numeric prefix through one UInt64 box and both dispatchers.
[Wave G](../blueprint/FirBlueprint/Targets/PapSnapshotLoads.lean) loads
the captures from the saved application in both modules.
[Wave H](../blueprint/FirBlueprint/Targets/ClosureAllocation.lean)
recovers metadata from the allocation and shares the host return proof.
[Wave I](../blueprint/FirBlueprint/Targets/PapCallbackEntry.lean) joins
the physical rows and enters the actual callback for fresh and erased
operands.
[Wave J](../blueprint/FirBlueprint/Targets/ObjectCompiledRun.lean)
recovers the cold projection from the warm run. [Wave K](../blueprint/FirBlueprint/Targets/PapVoidOperands.lean)
covers variables in void positions when their values are erased.
The [erasure probe](../blueprint/Tests/ErasureProbe.lean) records
hand-built examples outside this boundary.

[Wave L](../blueprint/FirBlueprint/Targets/PapImmediateWrites.lean)
preserves live operands across checked writes around the box.
[Wave M](../blueprint/FirBlueprint/Targets/PapParameterFrame.lean)
relates the actual callback locals and store to the source entry.
[Waves N–P](../docs/fir-ii-source-typing.md) derive the named argument
reads, receiver lookup and closure allocation.
[Waves Q–T](../blueprint/FirBlueprint/Targets/PapProjectionReturn.lean)
follow a returned parameter through the saved receiver binding. Both
lowerings in [PapSource](../blueprint/Tests/PapSource.lean) reach the
exported result and recover the original boxed input. The general theorem
still assumes numeric instruction shapes, a matching source execution,
installed tables and sufficient resources.
[Wave U](../blueprint/FirBlueprint/Targets/PapProjectionValidation.lean)
recovers the binder kind and the compatibility test at a projection.
Object-family results have a broad representation. The [caller proof](../blueprint/FirBlueprint/Targets/PapCallerCode.lean)
now splits the adapted body. Operand types recover the heap precision
in the export test. The [return proof](../blueprint/FirBlueprint/Targets/PapProjectionReturn.lean)
resumes the caller when the receiver returns directly. The
[receiver proof](../blueprint/FirBlueprint/Targets/PapReceiverCode.lean)
recovers the receiver at the actual call index and splits the adapted
dispatch. Arbitrary receiver continuations remain open.

[Both counter proofs](../blueprint/FirBlueprint/Chapters/NamedEntry.lean)
share response evidence. The paid proof derives arity and the entry frame
from the generated declaration. The [returning binding rule](../blueprint/FirBlueprint/Targets/RootedExternalBinding.lean)
now supplies the residual execution and reserve for the second call.
The two-call program is fixed. Keep the direct proof for inputs excluded
by the paid entry frame.
The earlier four-hour campaign ended. Its lease table at `3606175ae`
is historical.

## Proof boundaries

- [General return](../integration/talos/FirTalos/ConcreteRootedTerminal.lean)
  consumes current-step admission. Keep [the draft](../blueprint/FirBlueprint/Targets/Admission.lean)
  for comparison. [Unbox admission](../blueprint/FirBlueprint/Targets/UnboxRoot.lean)
  and [export return](../blueprint/FirBlueprint/Targets/UnboxRefutation.lean)
  have checked counterexamples. A replacement needs the actual operand
  kind and a budget for this invocation. The [uniform resource premise](../blueprint/FirBlueprint/Targets/NatFragmentVacuity.lean)
  is incompatible with a concrete validation entry throughout the canonical Nat fragment.
- [Effectful calls](../blueprint/FirBlueprint/Targets/EffectfulNamedReturn.lean)
  preserve ordered events for the two-call program under a local response
  law. The frame's conditional pure laws admit even the mismatched handler.
  The [roadmap](../blueprint/FirBlueprint/Chapters/Roadmap.lean) separates
  returning executions from readiness at arbitrary prefixes. The next
  question is how to derive the signature, admitted domain and budget
  conditions from a source invariant for more than one program.
- [Padded modules](../blueprint/FirBlueprint/Targets/PapPadAcceptance.lean)
  require unique printed exports in addition to the symbolic name conditions.
  This resolves physical validation for the stated family.
- [Named replay](../blueprint/FirBlueprint/Targets/UnifiedNamedExecution.lean)
  connects charged paths to both machines. [Guarded recovery](../blueprint/FirBlueprint/Targets/UnifiedGuardedPreservation.lean)
  recovers the path on successful source runs under local unbox, increment,
  push and array-read guards. [Captured programs](../blueprint/FirBlueprint/Targets/CapturedRawReturns.lean)
  discharge the guards statically for affine arithmetic, list length and sum.
- [Mixed numeric exports](../blueprint/FirBlueprint/Targets/NumericFaultExport.lean)
  have an exact success and trap boundary. Result laws suffice for paid
  requests. [Table replacement](../blueprint/FirBlueprint/Targets/UnpaidUniversal.lean)
  shows why an exact failure claim needs a separate handler condition
  on unpaid requests. The combined provider proves that condition.
- [Resident linking and decoded execution](../blueprint/FirBlueprint/Chapters/Consolidations.lean)
  cover immediate arithmetic, active data segments, heap objects, bignums,
  recursive lists and bounded Arrays. Cycle 6–7 also identified closure
  dispatch and constructor reuse limitations. The ByteArray and Float
  fixtures still need proofs of the production linker equations.

Root updates this file when ownership, dependencies or decisions change.
Use a direct message when another owner needs to act. The ignored
`.fir-mailbox/` remains offline history.

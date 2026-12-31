import FirTalos.TrustInventory
import FirTalos.Binary.JointCorrect
import FirTalos.ConcreteRegionTransport
import FirTalos.ConcreteRegionEntry
import FirTalos.ConcreteFreshLazyFrame
import FirTalos.ConcreteFreshLazyExternal
import FirTalos.TrustAuditTests
import FirTalos.ConcreteObservationSensitivity
import FirTalos.ConcreteExportContractTests
import FirTalos.ConcreteTerminalCorrectness
import FirTalos.ConcreteTerminalExtraction
import FirTalos.ConcreteTerminalSimulation
import FirTalos.ConcreteRootResult
import FirTalos.ConcreteRootedDispatch
import FirTalos.ConcreteRootedSimulation
import FirTalos.ConcreteRootedTerminal
import FirTalos.ConcreteSupportedPipeline
import FirTalos.ConcreteSourceValidationTests
import FirTalos.ConcreteLazyPublicationTests
import FirTalos.ConcreteArrayExternal
import FirTalos.ConcreteArrayExternalEvidence
import FirTalos.ConcreteArrayExternalCall
import FirTalos.ConcreteLiteralPrefix
import FirTalos.ConcreteBoxPrefix
import FirTalos.ConcreteBodyResources
import FirTalos.ConcreteLazyBodyEntry
import FirTalos.ConcreteGeneratedLocals
import FirTalos.ConcreteValidatedLet
import FirTalos.ConcreteArrayPushCall
import FirTalos.ConcreteArrayPushExternalEvidence
import FirTalos.ConcreteRetainedTransports
import FirTalos.ConcreteRetainedPublication
import FirTalos.ConcretePublicationBind
import FirTalos.ConcretePublicationValidation
import FirTalos.ConcreteResumableWasm
import FirTalos.ConcretePassComposition
import FirTalos.ConcreteCompilerCorrectness
import FirTalos.ConcreteFaultCorrectness
import FirTalos.ConcreteResidentReplacement
import FirTalos.ConcreteResidentBoundaryTests
import FirTalos.ConcreteResidentScalarBox
import FirTalos.Correctness.FunctionExamples

/-!
The default Talos umbrella imports this module, so a changed endpoint dependency
rechecks its exact inventory as part of `make talos-check`. The companion
`check-proof-trust.py` additionally forces batch elaboration and audits source
roots, including integration proofs that the root textual gate does not scan.
-/

open Lean Elab Command in
run_cmd do
  FirTalos.Concrete.ExportContractTests.audit
  for (endpoint, expected) in FirTalos.TrustAudit.endpointInventory do
    FirTalos.TrustAudit.check endpoint expected
    let generated := expected.filter fun name =>
      !FirTalos.TrustAudit.standardAxioms.contains name
    logInfo m!"trust audit: {endpoint}: {expected.size} axioms, {generated.size} recorded generated dependencies"

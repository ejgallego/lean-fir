import FirTalos.TrustInventory
import FirTalos.Binary.JointCorrect
import FirTalos.TrustAuditTests

/-!
The default Talos umbrella imports this module, so `make talos-check` checks the
axioms of the main theorems again whenever a proof they use changes. The script
`check-proof-trust.py` also elaborates this file each time and scans the sources
of the proofs for placeholders and axioms.
-/

open Lean Elab Command in
run_cmd do
  for (endpoint, expected) in FirTalos.TrustAudit.endpointInventory do
    FirTalos.TrustAudit.check endpoint expected
    logInfo m!"trust audit: {endpoint}: {expected.size} axioms"

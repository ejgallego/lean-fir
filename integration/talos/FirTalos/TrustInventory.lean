module

public import FirTalos.TrustAuditCore

/-!
The axioms of the main compiler theorems. The audit also covers every proof they
use. A change here needs a review; there are no wildcard rules.
-/

@[expose] public section

namespace FirTalos.TrustAudit

def endpointInventory : Array (Lean.Name × Array String) := #[
  (`FirTalos.Linking.Joint.tableCorrect, standardAxioms),
  (`FirTalos.Linking.Joint.goal_of_gaps, standardAxioms),
  (`FirTalos.Linking.Joint.goal_of_gaps_covered, standardAxioms)]

end FirTalos.TrustAudit

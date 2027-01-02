module

public import FirTalos.Adapter
public import FirTalos.Binary.DecideNames

/-!
# Finding locals by evaluation

Lean hides the comparison of names, so a module cannot evaluate `findFVar?`.
-/

public section

namespace FirTalos.Binary.DecideNames

/-- Decides the position of a local in a closed list of locals. -/
macro "decide_locals" : tactic => `(tactic| (
  simp only [FirTalos.findFVar?, name_beq_eq, List.cons_append, List.nil_append]
  decide))

end FirTalos.Binary.DecideNames

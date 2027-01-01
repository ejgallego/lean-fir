import FirBlueprint.Status.Current

/-!
Tests of the computed proof status. `make blueprint-targets` builds this module and follows the
axioms of its declarations, so the theorem that the status reads is audited as well.
-/

set_option autoImplicit false
namespace FirBlueprint.Targets.Status
open Lean Meta FirBlueprint.Status

/-- The theorem behind the status, for the axiom audit. -/
theorem goal_of_gaps_covered_audit : type_of% @FirTalos.Linking.Joint.goal_of_gaps_covered :=
  @FirTalos.Linking.Joint.goal_of_gaps_covered

/-! ## Small theorems with known open premises -/

def Good (n : Nat) : Prop := n = n
/-- The goal is big. -/
def Big : Prop := True

structure One (n : Nat) : Prop where
  /-- The first condition. -/
  first : Good n

structure Two (n : Nat) : Prop where
  /-- The first condition. -/
  first : Good n
  second : first = first → n = n + 0

structure Data (n : Nat) where
  size : Nat

theorem one (gaps : ∀ n, 0 < n → One n) (big : Big) : Big := have := gaps; big
theorem two (gaps : ∀ n, 0 < n → Two n) (big : Big) : Big := have := gaps; big
theorem closed (big : Big) : Big := big
theorem data (gaps : ∀ n, Data n) (big : Big) : Big := have := gaps; big
theorem unnamed : Good 1 → Good 1 := id

private def names (thm split : Name) : MetaM (List Name) :=
  return (← openPremises thm split).2.toList.map (·.name)

private def fails {α : Type} (what : String) (x : MetaM α) : MetaM Unit := do
  let failed ← try discard x; pure false catch _ => pure true
  unless failed do throwError "{what} was accepted"

run_meta do
  -- A new field appears and a removed premise disappears, without an edit here.
  unless (← names ``one ``One) == [`gaps.first, `big] do throwError "one field"
  unless (← names ``two ``Two) == [`gaps.first, `gaps.second, `big] do throwError "two fields"
  unless (← names ``closed ``One) == [`big] do throwError "no structure"
  let (goal, premises) ← openPremises ``one ``One [`FirBlueprint.Targets.Status]
  let some first := premises[0]? | throwError "no premise"
  unless goal == "Big" && first.statement == "Good n" && first.given == #["0 < n"] &&
      first.doc? == some "The first condition." && first.field? == some ``One.first do
    throwError "wrong statement: {repr first}"
  unless premises[1]?.bind (·.doc?) == some "The goal is big." do throwError "docstring of a definition"
  fails "a data field" (openPremises ``data ``Data)
  fails "a premise without a name" (openPremises ``unnamed ``One)
  fails "a definition" (openPremises ``Big ``One)
  -- The table of counts must fit the premises exactly.
  let ok (table : List (Name × String)) := (categorize table premises).isOk
  unless ok [(`gaps.first, "a"), (`big, "b")] do throwError "a complete table was refused"
  if ok [(`big, "b")] then throwError "a premise without a count was accepted"
  if ok [(`gaps.first, "a"), (`big, "b"), (`gone, "c")] then throwError "a stale count was accepted"
  if ok [(`gaps.first, "a"), (`big, "b"), (`big, "c")] then throwError "two counts were accepted"

/-! ## The table of helpers -/

#guard current.helpers.size == Fir.Compiler.InventoryProbes.inventory.size
-- Each count that the premises use is one of the strategy counts.
#guard current.premises.all fun p => counts.any (·.1 == p.count)
#guard current.goal == "CompilerV2Goal binaryModel callPrimitives"

-- The checker answers both ways, and a wrong signature is not covered.
run_meta do
  unless (← coverage ``Nat.add) == .covered do throwError "Nat.add"
  unless (← coverage `UInt32.log2Clz) == .noSignature do throwError "a client declaration"
  let some sig ← Compiler.LCNF.getImpureSignature? ``Nat.add | throwError "no signature"
  let wrong := { sig with type := .const `UInt8 [] }
  let mod := Fir.LeanIR.Spec.Module.ofProgram (Fir.Compiler.InventoryProbes.singleCall wrong) fun _ => { publicIO := false }
  if (FirTalos.Linking.Joint.Check.covers? mod ``Nat.add).isSome then throwError "a wrong result type was accepted"

end FirBlueprint.Targets.Status

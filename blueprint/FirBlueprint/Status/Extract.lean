import Lean

/-!
# What is still open, read from Lean

`openPremises` lists the premises of a theorem. A premise that concludes the given structure is
replaced by one entry for each field. Nothing here is written by hand except the strategy count
of each entry, and `categorize` fails if that table misses an entry or has one too many.

This reader is a stopgap for `open_premises` of Verso Blueprint (`docs/blueprint-requirements.md`, R4).
-/

set_option autoImplicit false
namespace FirBlueprint.Status
open Lean Meta

/-- One condition that the theorem leaves open. -/
structure Premise where
  /-- The name of the premise, followed by the field for a premise that was split. -/
  name : Name
  /-- The structure field that states it, if the premise was split. -/
  field? : Option Name := none
  statement : String
  /-- The hypotheses inside the premise. A proof of the condition may use them. -/
  given : Array String
  doc? : Option String := none
deriving Repr, ToJson, ToExpr

/-- A premise with the strategy count that it belongs to. -/
structure Open extends Premise where
  count : String
deriving Repr, ToJson, ToExpr

private def line (opens : List Name) (e : Expr) : MetaM String :=
  withTheReader Core.Context (fun c => { c with openDecls := opens.map (.simple · []) }) do
    return (← ppExpr e).pretty (width := 1000000)

/-- The conclusion and the open conditions of `thm`. Premises that conclude `split` give one
condition for each field. Statements are printed with the namespaces `opens` open. -/
def openPremises (thm split : Name) (opens : List Name := []) : MetaM (String × Array Premise) := do
  let line := line opens
  let info ← getConstInfo thm
  unless info matches .thmInfo _ do throwError "{thm} is not a theorem"
  if (← collectAxioms thm).contains ``sorryAx then throwError "{thm} is not proved"
  forallTelescope info.type fun xs goal => do
    let mut found := #[]
    for x in xs do
      let type ← inferType x
      unless ← isProp type do
        if ← forallTelescope type fun _ concl => return concl.getAppFn.constName? == some split then
          throwError "{split} holds data, so it is not a list of conditions"
        continue
      let name ← x.fvarId!.getUserName
      if name.hasMacroScopes || name.isAnonymous then
        throwError "{thm} has a premise without a name:{indentExpr type}"
      let entries ← forallTelescope type fun ys concl => do
        let mut given := #[]
        for y in ys do
          let h ← inferType y
          if ← isProp h then given := given.push (← line h)
        unless concl.getAppFn.constName? == some split do
          let doc? ← match concl.getAppFn.constName? with
            | some c => findDocString? (← getEnv) c
            | none => pure none
          return #[{ name, statement := ← line concl, given, doc? : Premise }]
        let some struct := getStructureInfo? (← getEnv) split | throwError "{split} is not a structure"
        withLocalDeclD `gaps concl fun gaps => do
          let mut fields := #[]
          for f in struct.fieldNames do
            let proof ← mkProjection gaps f
            let statement ← inferType proof
            let field := split ++ f
            fields := fields.push {
              name := name ++ f, field? := some field, statement := ← line statement, given
              doc? := ← findDocString? (← getEnv) field }
          return fields
      found := found ++ entries
    return (← line goal, found)

/-- Attach the strategy counts. Each premise needs exactly one entry of `table`, and each entry a premise. -/
def categorize (table : List (Name × String)) (premises : Array Premise) : Except String (Array Open) := do
  for (name, _) in table do
    unless premises.any (·.name == name) do
      throw s!"no open premise is called {name}: remove it from the table of counts"
  premises.mapM fun p =>
    match table.filter (·.1 == p.name) with
    | [(_, count)] => return { p with count }
    | [] => throw s!"the open premise {p.name} has no strategy count"
    | _ => throw s!"the open premise {p.name} has several strategy counts"

/-- Whether the joint table covers a runtime helper. -/
inductive Coverage where
  /-- The checker returned a proof that `All.entry` covers it at Lean's signature. -/
  | covered
  /-- The checker found no proof. This does not show that there is none. -/
  | notFound
  /-- A client library declares it, so Lean gives no signature to check. -/
  | noSignature
deriving Repr, BEq, ToJson, ToExpr

structure Helper where
  name : Name
  coverage : Coverage
deriving Repr, ToJson, ToExpr

/-- The state of the proof, as Lean gives it. -/
structure Snapshot where
  theoremName : Name
  goal : String
  premises : Array Open
  /-- Every declaration that `Supported` admits for the binary backend. -/
  helpers : Array Helper
deriving Repr, ToJson, ToExpr

def Snapshot.covered (s : Snapshot) : Array Name :=
  s.helpers.filterMap fun h => if h.coverage == .covered then some h.name else none

def Snapshot.openHelpers (s : Snapshot) : Array Helper :=
  s.helpers.filter (·.coverage != .covered)

/-- The counts of `docs/proof-strategy.md`, in its order. -/
def counts : List (String × String) := [
  ("count-1-steps", "Part 1: open OpenStepObligations fields"),
  ("count-1-hypotheses", "Part 1: simulation hypotheses beyond Correct"),
  ("count-2-passes", "Part 2: passes without a general refinement theorem"),
  ("count-3-helpers", "Part 3: runtime operations without a helper proof"),
  ("count-3-hypotheses", "Part 3: linking theorem hypotheses beyond helpers"),
  ("count-covers", "Covers: the compiler accepts every supported program")]

/-- What is open for one count. Helpers are counted one by one, the others by premise. -/
def Snapshot.openFor (s : Snapshot) (count : String) : Array Name :=
  (s.premises.filter (·.count == count)).map (·.name) ++
    if count == "count-3-helpers" then s.openHelpers.map (·.name) else #[]

/-- The form that `scripts/proof_swarm.py` reads. -/
def Snapshot.export (s : Snapshot) : Json := Json.mkObj [
  ("theorem", toJson s.theoremName), ("goal", toJson s.goal),
  ("premises", toJson s.premises), ("helpers", toJson s.helpers),
  ("counts", Json.arr <| counts.toArray.map fun (tag, description) => Json.mkObj [
    ("tag", toJson tag), ("description", toJson description), ("open", toJson (s.openFor tag))])]

end FirBlueprint.Status

import VersoManual
import FirBlueprint.Status.Current

/-! Blueprint text made from `FirBlueprint.Status.current`. -/

set_option autoImplicit false
namespace FirBlueprint.Status
open Lean Verso Doc Elab Verso.Genre.Manual

private abbrev B := Verso.Doc.Block Verso.Genre.Manual
private abbrev I := Verso.Doc.Inline Verso.Genre.Manual

private def names (ns : Array Name) : Array I :=
  (ns.map fun n => (.code n.toString : I)).toList.intersperse (.text ", ") |>.toArray

private def row (cells : Array (Array I)) : Array (ListItem B) := cells.map fun c => ⟨#[.para c]⟩

/-- One line for each strategy count, with what is open. -/
def Snapshot.scorecard (s : Snapshot) : B :=
  let header := row #[#[.text "Strategy count"], #[.text "Open"], #[.text "What is open"]]
  let rows := counts.toArray.flatMap fun (tag, description) =>
    let left := s.openFor tag
    let what : Array I :=
      if left.isEmpty then #[.text "Nothing"]
      else if tag == "count-3-helpers" then #[.text s!"See the list of helpers: {s.covered.size} of {s.helpers.size} are covered"]
      else names left
    row #[#[.code tag, .text s!" {description}"], #[.text (toString left.size)], what]
  .other (Block.table 3 true none none) #[.ul (header ++ rows)]

/-- The goal and the premises from which it is proved. -/
def Snapshot.conditions (s : Snapshot) : B :=
  .concat #[
    .para #[.code s.theoremName.toString, .text " proves this goal from the premises below:"],
    .code s.goal,
    .ul <| s.premises.map fun p => ⟨#[
      .para <| #[.code p.name.toString] ++
        (match p.doc? with | some d => #[.text s!": {(d.replace "`" "").replace "\n" " "}"] | none => #[]),
      .code <| String.join (p.given.toList.map (s!"given  {·}\n")) ++ s!"prove  {p.statement}"]⟩]

/-- The helpers that the table covers, and the others. -/
def Snapshot.helperList (s : Snapshot) : B :=
  let of (c : Coverage) := (s.helpers.filter (·.coverage == c)).map (·.name)
  let item (title : String) (ns : Array Name) : ListItem B :=
    ⟨#[.para (#[.text s!"{title} ({ns.size}): "] ++ if ns.isEmpty then #[.text "none"] else names ns)]⟩
  .ul #[item "Covered at Lean's signature" (of .covered),
    item "No coverage proof found" (of .notFound),
    item "Declared by client libraries, so there is no signature to check" (of .noSignature)]

@[block_command] def _root_.fir_scorecard : BlockCommandOf Unit := fun _ =>
  ``(Snapshot.scorecard current)
@[block_command] def _root_.fir_open_conditions : BlockCommandOf Unit := fun _ =>
  ``(Snapshot.conditions current)
@[block_command] def _root_.fir_helpers : BlockCommandOf Unit := fun _ =>
  ``(Snapshot.helperList current)

end FirBlueprint.Status

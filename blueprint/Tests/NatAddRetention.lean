import FirBlueprint.Targets.NatAddCapture
import Lean.Elab.Command

/-!
Executable retention regression for the existing checked Nat-add capture.
Run from `blueprint` with `lake env lean Tests/NatAddRetention.lean` and the
repository's worktree-local cache/TMPDIR settings. The fixture copies below
change only selected external parameter types; the actual capture is untouched.
These are executable checks, not proofs of opaque classifier equations.
-/

open Lean Lean.Compiler Lean.Elab.Command
open Fir.Wasm

private def requireRetention (label : String) (accepted : Bool) : CoreM Unit := do
  unless accepted do throwError "NatAddRetention: {label}"

run_cmd do
  let program ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition
    ``FirBlueprint.Targets.natAddProgram
  let some entry := program.findDecl? ``FirBlueprint.Targets.sourceNatAdd
    | throwError "NatAddRetention: retained source entry missing"
  let some external := program.findDecl? ``Nat.add
    | throwError "NatAddRetention: retained external missing"
  let .code code := entry.value
    | throwError "NatAddRetention: source entry has no code"
  let .extern _ := external.value
    | throwError "NatAddRetention: Nat.add is no longer external"
  liftCoreM <| requireRetention "actual parameter arity changed"
    (entry.params.size == 2 && external.params.size == 2)
  liftCoreM <| requireRetention "actual external annotations changed"
    (external.params.all fun param => param.type == LCNF.ImpureType.tobject)
  liftCoreM <| requireRetention "actual external annotations became raw sinks"
    (external.params.all fun param => !erasedParameterSinkType param.type)

  -- Every fixture keeps the retained source body and its two original binders.
  -- The four position masks also detect swapped or conflated parameter indices.
  for (sinkName, sinkType) in #[
      ("void", LCNF.ImpureType.void), ("erased", LCNF.ImpureType.erased)] do
    for (leftSink, rightSink) in #[
        (false, false), (true, false), (false, true), (true, true)] do
      let mask := #[leftSink, rightSink]
      let fixtureParams := external.params.mapIdx fun index param =>
        if mask[index]! then { param with type := sinkType } else param
      let fixtureExternal := { external with params := fixtureParams }
      let fixtureDecls := program.decls.map fun declaration =>
        if declaration.name == external.name then fixtureExternal else declaration
      let fixture := { program with decls := fixtureDecls }
      let label := s!"{sinkName}, left={leftSink}, right={rightSink}"
      liftCoreM <| requireRetention s!"{label}: raw sink positions misclassified"
        (fixtureExternal.params.map (fun param => erasedParameterSinkType param.type) == mask)
      liftCoreM <| requireRetention s!"{label}: universal source-use positions changed"
        (entry.params.map (fun param =>
          fvarUsesOnlyAtErasedParameters fixture param.fvarId code) == mask)
      liftCoreM <| requireRetention s!"{label}: finite source-forwarding positions changed"
        (entry.params.map (fun param =>
          fvarForwardedToErasedParameter fixture param.fvarId code) == mask)
      liftCoreM <| requireRetention s!"{label}: source erasure positions changed"
        (entry.params.map (erasedOnlyParameter fixture entry) == mask)
      -- The external structural erasure flag stays false even for a raw erased/void sink.
      -- It therefore cannot establish that the external annotation is not a sink.
      liftCoreM <| requireRetention s!"{label}: external structural erasure flag changed"
        (fixtureExternal.params.map (erasedOnlyParameter fixture fixtureExternal) ==
          #[false, false])

  -- A repeated operand reaches both an ordinary carrier and a raw sink.
  -- Its universal condition fails despite a forwarding witness; the unused
  -- second formal has the opposite flags. Neither variable is erased-only.
  let .let call continuation := code
    | throwError "NatAddRetention: retained source call missing"
  let .fap callee _ := call.value
    | throwError "NatAddRetention: retained source call is not direct"
  liftCoreM <| requireRetention "retained source calls a different external"
    (callee == external.name)
  let repeated := entry.params[0]!.fvarId
  let repeatedCall := { call with value := .fap callee #[.fvar repeated, .fvar repeated] }
  let repeatedCode := LCNF.Code.let repeatedCall continuation
  let repeatedEntry := { entry with value := .code repeatedCode }
  let mixedParams := external.params.set! 1
    { external.params[1]! with type := LCNF.ImpureType.erased }
  let mixedExternal := { external with params := mixedParams }
  let mixedDecls := program.decls.map fun declaration =>
    if declaration.name == entry.name then repeatedEntry
    else if declaration.name == external.name then mixedExternal else declaration
  let mixed := { program with decls := mixedDecls }
  liftCoreM <| requireRetention "repeated operand: universal and unused flags changed"
    (repeatedEntry.params.map (fun param =>
      fvarUsesOnlyAtErasedParameters mixed param.fvarId repeatedCode) == #[false, true])
  liftCoreM <| requireRetention "repeated operand: forwarding and unused flags changed"
    (repeatedEntry.params.map (fun param =>
      fvarForwardedToErasedParameter mixed param.fvarId repeatedCode) == #[true, false])
  liftCoreM <| requireRetention "repeated operand: conjunction of erasure flags changed"
    (repeatedEntry.params.map (erasedOnlyParameter mixed repeatedEntry) == #[false, false])

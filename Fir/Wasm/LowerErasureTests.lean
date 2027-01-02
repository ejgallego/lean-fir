module

public import Fir.Compiler.LCNF.Reify
public import Fir.Wasm.Examples
public import Lean.Elab.Command
meta import Fir.Compiler.LCNF.Reify
meta import Fir.Compiler.LCNF
meta import Fir.Wasm.Examples
meta import Lean.Elab.Command
import all Lean.Compiler.LCNF.Basic
import all Init.Prelude

@[expose] public section

open Lean Lean.Compiler Elab Command
open Fir.Wasm

namespace Fir.Wasm.LowerErasureTests

-- Compile the same ordinary source body as the Blueprint Nat-add capture.
def sourceNatAdd (left right : Nat) : Nat := left + right

run_cmd do
  let captured ← liftCoreM <| withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry ``sourceNatAdd
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact
    `Fir.Wasm.LowerErasureTests.addProgram captured
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    `Fir.Wasm.LowerErasureTests.addProgram ``sourceNatAdd `Fir.Wasm.LowerErasureTests.addEntry
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    `Fir.Wasm.LowerErasureTests.addProgram ``Nat.add `Fir.Wasm.LowerErasureTests.addExternal

noncomputable def leftParam := addEntry.params[0]!
noncomputable def rightParam := addEntry.params[1]!
noncomputable def leftExtern := addExternal.params[0]!
noncomputable def rightExtern := addExternal.params[1]!
noncomputable def addCall : LCNF.LetDecl .impure :=
  match addEntry.value with
  | .code (.let decl _) => decl
  | _ => default

theorem captureBody : addEntry.value = .code (.let addCall (.return addCall.fvarId)) := rfl

theorem captureCall : addCall.value = .fap ``Nat.add
    #[.fvar leftParam.fvarId, .fvar rightParam.fvarId] := rfl

/-- The production theorem applies to each of the two independently matched
rows of the checked capture. Canonical ABI recognition stays a separate fact. -/
theorem capturedOperandsRetained
    (notSink : erasedParameterSinkType LCNF.ImpureType.tobject = false) :
    erasedOnlyParameter addProgram addEntry leftParam = false ∧
      erasedOnlyParameter addProgram addEntry rightParam = false := by
  have params : addExternal.params = #[leftExtern, rightExtern] := rfl
  have ext : ∃ metadata, addExternal.value = .extern metadata := ⟨_, rfl⟩
  have left := directExternalUseBlocksUniversalErasure
    (continuation := .return addCall.fvarId) (param := leftExtern)
    (tracked := leftParam.fvarId) captureCall addExternal.findDecl ext
    (by rw [params]; simp) notSink
  have right := directExternalUseBlocksUniversalErasure
    (continuation := .return addCall.fvarId) (param := rightExtern)
    (tracked := rightParam.fvarId) captureCall addExternal.findDecl ext
    (by rw [params]; simp) notSink
  simp [erasedOnlyParameter, captureBody, left, right]

private def require (label : String) (ok : Bool) : CoreM Unit :=
  unless ok do throwError "Lower erasure: {label}"

run_cmd do
  let program ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``addProgram
  let some entry := program.findDecl? ``sourceNatAdd | throwError "missing add entry"
  let some external := program.findDecl? ``Nat.add | throwError "missing add external"
  let .code (.let call continuation) := entry.value | throwError "changed add capture"
  let replaceExternal := fun (external : LCNF.Decl .impure) =>
    { program with decls := program.decls.map fun decl =>
        if decl.name == external.name then external else decl }
  for sink in #[LCNF.ImpureType.void, LCNF.ImpureType.erased] do
    for mask in #[#[false, false], #[true, false], #[false, true], #[true, true]] do
      let params := external.params.mapIdx fun i p =>
        if mask[i]! then { p with type := sink } else p
      let external := { external with params }
      let fixture := replaceExternal external
      let use := entry.params.map fun p =>
        fvarUsesOnlyAtErasedParameters fixture p.fvarId (.let call continuation)
      let forwards := entry.params.map fun p =>
        fvarForwardedToErasedParameter fixture p.fvarId (.let call continuation)
      let retained := entry.params.map (erasedOnlyParameter fixture entry)
      liftCoreM <| require s!"raw-sink mask {mask}"
        (use == mask && forwards == mask && retained == mask &&
          external.params.map (erasedOnlyParameter fixture external) == #[false, false])
  let first := entry.params[0]!.fvarId
  let call := { call with value := .fap ``Nat.add #[.fvar first, .fvar first] }
  let entry := { entry with value := .code (.let call continuation) }
  let external := { external with params := external.params.mapIdx fun i p =>
    if i == 1 then { p with type := LCNF.ImpureType.erased } else p }
  let fixture := replaceExternal external
  let .code repeated := entry.value | throwError "expected repeated call code"
  liftCoreM <| require "repeated mixed occurrence and absent second operand"
    (entry.params.map (fun p => fvarUsesOnlyAtErasedParameters fixture p.fvarId repeated) ==
      #[false, true] &&
     entry.params.map (fun p => fvarForwardedToErasedParameter fixture p.fvarId repeated) ==
      #[true, false] && entry.params.map (erasedOnlyParameter fixture entry) == #[false, false])
  for (program, decl, index, erased) in #[
      (explicitVoidClosureDispatchProgram, explicitVoidBoxedDecl, 3, true),
      (observedTaggedProgram, observedTaggedDecl, 0, false),
      (transitiveErasedFacadeProgram, transitiveErasedMiddleDecl, 0, true),
      (transitiveErasedFacadeProgram, transitiveErasedFacadeDecl, 0, true),
      (erasedCycleProgram, erasedCycleDeclA, 0, false),
      (erasedCycleProgram, erasedCycleDeclB, 0, false)] do
    liftCoreM <| require decl.name.toString
      (erasedOnlyParameter program decl decl.params[index]! == erased)
  logInfo "15 production erasure scenarios passed"

#print axioms directExternalUseBlocksUniversalErasure
#print axioms capturedOperandsRetained

end Fir.Wasm.LowerErasureTests

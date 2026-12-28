import NatPrivateWorkspace

/-!
# Retained arithmetic layout regressions

Each program-instance is a retain-control test. Every candidate declaration
exists in each module. Vary only the exported roots, including a shift
that retains power through a call from another resident helper.
-/

set_option autoImplicit false
namespace NatHeadroom.Layout

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.NatBanks
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentNatArithmetic

private def wrappers : Array (Name × Name) :=
  #[(`multiply, ``Nat.mul), (`divide, ``Nat.div), (`remain, ``Nat.mod),
    (`power, ``Nat.pow), (`shift, ``Nat.shiftLeft)]

private def fixture : Except String Fir.Wasm.Module := do
  let decls := wrappers.flatMap fun (entry, op) =>
    let ds := (NatHeadroom.call op (op != ``Nat.pow)).program.decls
    #[{ds[0]! with name := entry}, ds[1]!]
  return BinaryNames.prepare (← lowerWithTailCalls ⟨decls⟩)

private def check (base : Fir.Wasm.Module) (publicNames : Array Name)
    (div mod pow : Bool) (start finish pages : Nat) : Except String Unit := do
  let policy := ResidentLinker.closedApplicationAvailablePolicy base (publicNames.map Symbol.binaryName)
  let p ← Experiment.specialize (← Plan.link policy base)
  let names := p.linked.functions.map (·.name)
  unless names.contains divGenericName == div && names.contains modGenericName == mod &&
      names.contains powFunction.name == pow && p.linked.imports.isEmpty &&
      p.descriptor.start == start && p.descriptor.finish == finish &&
      p.linked.memory.any (·.pagesMin.toNat == pages) do
    throw s!"unexpected retained rows or layout for {publicNames}: {repr p.descriptor}, {p.linked.memory.map (·.pagesMin)}"
  let bytes ← (encode p.linked).mapError reprStr
  if p.area.isNone then
    let (baseline, _) ← (ResidentPanicReport.link { capacity := floorReportBytes }
      policy base).mapError reprStr
    unless bytes == (← (encode baseline).mapError reprStr) do
      throw "inactive planner changed the binary"

private def matrix : Except String Unit := do
  let base ← fixture
  check base #[`multiply] false false false 1024 66568 2
  check base #[`divide] true false false 525320 590864 10
  check base #[`remain] false true false 525320 590864 10
  check base #[`divide, `remain] true true false 525320 590864 10
  check base #[`power] false false true 2098184 2163728 34
  check base #[`divide, `power] true false true 2098184 2163728 34
  check base #[`remain, `power] false true true 2098184 2163728 34
  check base #[`divide, `remain, `power] true true true 2098184 2163728 34
  check base #[`shift] false false true 2098184 2163728 34

#eval IO.ofExcept matrix

end NatHeadroom.Layout

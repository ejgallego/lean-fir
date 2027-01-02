module

public import Fir.Compiler.NatBanks
public import Fir.Wasm.Emit.ResidentPanicReport
import all Init.Prelude
import all Fir.Wasm.Emit.ResidentNatArithmetic

/-!
# Planning the private arithmetic prefix after pruning

An experimental linker for modules with no static data. Real report helpers
contain addresses, so when a workspace is needed the whole report link runs
again with its reserved prefix. Without a workspace we return the first
link unchanged. The marker communicates the extent to the bytes-only loader.

This plans space only. Reusing the same address for several operations also
requires a lifetime argument before enabling the specialized helpers.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Compiler.NatBanks

open Lean Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open ResidentNatArithmetic

inductive Worker where
  | quotient
  | remainder
  | power
  deriving DecidableEq, BEq

def worker? (name : Name) : Option Worker :=
  if name == powFunction.name then some .power
  else if name == divGenericName then some .quotient
  else if name == modGenericName then some .remainder
  else none

def Worker.area : Worker → Area
  | .quotient | .remainder => .division
  | .power => .power

def retained (functions : Array Fir.Wasm.Function) (a : Area) : Bool :=
  functions.any fun f => decide ((worker? f.name).map Worker.area = some a)

/-- Look at the final helper rows. For example, a surviving shift can
retain power indirectly. Dead declarations impose no cost. -/
def choose (functions : Array Fir.Wasm.Function) : Option Area :=
  if retained functions .power then some .power
  else if retained functions .division then some .division
  else none

def extent : Option Area → Nat
  | none => heapBase
  | some a => a.limit

def segments : Option Area → Array DataSegment
  | none => #[]
  | some a => #[a.marker]

/-- The area, marker and report bounds refer to the same retained rows. -/
structure Plan where
  linked : Fir.Wasm.Module
  descriptor : ResidentPanicReport.Descriptor
  area : Option Area
  selected : choose linked.functions = area
  marked : linked.dataSegments = segments area
  start : descriptor.start = extent area
  size : descriptor.byteLength = align8 (ResidentPanicReport.reportHeaderBytes + floorReportBytes)

namespace Plan

theorem power (p : Plan) {f : Fir.Wasm.Function} (row : f ∈ p.linked.functions)
    (name : f.name = powFunction.name) : p.area = some .power := by
  have found : retained p.linked.functions .power = true :=
    Array.any_eq_true'.mpr ⟨f, row, by simp [name, worker?, Worker.area]⟩
  rw [← p.selected, choose, ite_eq_left found]

theorem division (p : Plan) {f : Fir.Wasm.Function} (row : f ∈ p.linked.functions)
    (name : f.name = divGenericName ∨ f.name = modGenericName) :
    ∃ a, p.area = some a ∧ Area.division.limit ≤ a.limit := by
  have found : retained p.linked.functions .division = true :=
    Array.any_eq_true'.mpr ⟨f, row, by rcases name with h | h <;> rw [h] <;> decide⟩
  rw [← p.selected, choose]
  split
  · exact ⟨.power, rfl, by decide⟩
  · exact ⟨.division, rfl, Nat.le_refl _⟩

def finish (linked : Fir.Wasm.Module) (desc : ResidentPanicReport.Descriptor)
    (area : Option Area) (marked : linked.dataSegments = segments area) :
    Except String Plan := do
  if h : choose linked.functions = area ∧ desc.start = extent area ∧
      desc.byteLength = align8 (ResidentPanicReport.reportHeaderBytes + floorReportBytes) then
    return ⟨linked, desc, area, h.1, marked, h.2.1, h.2.2⟩
  else throw "retained arithmetic helpers and report layout disagree"

/-- Replace only retained arithmetic rows, preserving all other functions
(including the reset and append bodies). Validate after adding dependencies. -/
def specialize (p : Plan)
    (replace : Worker → Except String (Fir.Wasm.Function × Array Fir.Wasm.Function))
    (shared : Array Fir.Wasm.Function) : Except String Plan := do
  let mut functions := #[]
  let mut helpers := shared
  for f in p.linked.functions do
    match worker? f.name with
    | none => functions := functions.push f
    | some w =>
      let (g, extra) ← replace w
      unless g.name == f.name do throw "arithmetic specialization changed the row name"
      functions := functions.push g
      helpers := helpers ++ extra
  let out := { p.linked with functions := functions ++ helpers }
  let _ ← (validateModule out).mapError reprStr
  finish out p.descriptor p.area p.marked

def link (policy : ResidentLinker.Policy) (source : Fir.Wasm.Module) :
    Except String Plan := do
  unless source.dataSegments.isEmpty do throw "arithmetic workspace requires empty static data"
  let run := fun low => (ResidentPanicReport.link
    { capacity := floorReportBytes, reservedPrefix := low } policy source).mapError reprStr
  let (base, desc) ← run 0
  match choose base.functions with
  | none =>
    if h : base.dataSegments.size = 0 then
      finish base desc none (Array.eq_empty_of_size_eq_zero h)
    else throw "unexpected static data after linking"
  | some a =>
    let (linked, desc) ← run a.limit
    unless linked.dataSegments.isEmpty && linked.functions.map (·.name) == base.functions.map (·.name)
      do throw "reserving private space changed the retained rows or static data"
    let out := { linked with dataSegments := #[a.marker] }
    let _ ← (validateModule out).mapError reprStr
    finish out desc (some a) rfl

end Plan
end Fir.Compiler.NatBanks

module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Adapter
public import Fir.Wasm.Emit.CachedExport
import all Fir.Wasm.Emit.CachedExport

/-!
# Cache dispatch on a pre-routing module

The input to the protocol is the **original** module and a list of requested
names. A dispatch table contains only names, slot numbers, call indices and
ABI metadata. In particular it has no copy of a translated function body.
An evaluator fetches the original definition. Its calls go through the
same dispatch table as calls in all the other definitions.

Each new guard reserves one evaluator index. If the router recognizes
an existing guard, it leaves that row and its evaluator alone.
We use definition indices for the two tables and absolute Wasm indices
for calls into the import prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

/-- A cache slot and the two calls that implement a miss. -/
structure Slot where
  name : Name
  kind : AbiKind
  slot : Nat
  mark : Nat
  evaluator : Nat

/-- After a successful evaluation, persist the result, publish the value
and only then set the initialized flag. -/
def Slot.publish (s : Slot) : Wasm.Program :=
  [.call s.mark, .globalSet (2 * s.slot + 1), .const 1, .globalSet (2 * s.slot)]

def Slot.read (s : Slot) : Wasm.Program :=
  [.globalGet (2 * s.slot + 1), .ret]

/-- Protocol for a nullary, single-result entry. A hit omits both calls. -/
def Slot.entry (s : Slot) (imports : Nat) : Wasm.Function :=
  { results := [abiKind s.kind]
    body := .globalGet (2 * s.slot) ::
      .iff 0 0 [] (.call (imports + s.evaluator) :: s.publish) :: s.read }

/-- A normal definition in the input module or a cache read. The fresh
name matters for recognizing a guard on a later request. The interpreter
uses the numeric slot and call indices alone. -/
inductive Row where
  | original (index : Nat)
  | cached (info : Slot) (alias : Name)

/-- Symbolic spelling for the guard recognition test. A private evaluator
keeps the original locals and body under its new name. -/
def Row.symbolic (m : Fir.Wasm.Module) (name : Name) : Row → Fir.Wasm.Function
  | .original i => {m.functions[i]! with name}
  | .cached s alias => {name, params := #[], locals := #[], results := #[s.kind],
                         body := loadBody s.name s.slot s.kind alias}

structure Plan where
  names : Array Name
  row : Nat → Row

def Plan.empty (m : Fir.Wasm.Module) : Plan := ⟨m.functions.map (·.name), .original⟩

/-- Reserve the next private number for the previous meaning of the
definition, even if that meaning was itself a cache read. -/
def Plan.install (p : Plan) (index : Nat) (s : Slot) (alias : Name) : Plan where
  names := p.names.push alias
  row j := if j = index then .cached s alias
    else if j = p.names.size then p.row index else p.row j

/-- Dynamic dispatch fetches every ordinary body from the input module.
There is no recursive evaluation of an entire function at a miss. -/
def Plan.lookup (p : Plan) (pre : Wasm.Module) (index : Nat) : Option Wasm.Function :=
  match p.row index with
  | .cached s _ => some (s.entry pre.imports.length)
  | .original i => pre.funcs[i]?

@[simp] theorem Plan.lookup_empty (m : Fir.Wasm.Module) (pre : Wasm.Module) (i : Nat) :
    (Plan.empty m).lookup pre i = pre.funcs[i]? := rfl

open Fir.Wasm.Emit.CachedExport (freshEvaluator)

/-- Only the names of existing definitions and imports participate in
fresh name selection. Use the production allocator on this name supply. -/
def Plan.fresh (m : Fir.Wasm.Module) (p : Plan) (name : Name) : Name :=
  freshEvaluator {m with functions := p.names.map fun n => {(default : Fir.Wasm.Function) with name := n}} name

/-- The full cache guard test includes the initializer's slot and both calls.
A declaration whose name merely resembles an evaluator is insufficient. -/
def hasGuard (name : Name) (slot : Nat) (kind : AbiKind) (body : List Instruction) : Bool :=
  match body with
  | _ :: .ifElse [] (.call (.declaration target) :: _) :: _ =>
      body == loadBody name slot kind target
  | _ => false

/-- Process an export request using only the input module. Absent rows,
imports and recognized guards need no change.
Success of the router and input validation ensure that a new guard has a
single result and an import for its persistence operation. -/
def Plan.request (m : Fir.Wasm.Module) (p : Plan) (name : Name) : Plan := Id.run do
  let some slot := m.initializers.findIdx? (· == name) | return p
  let some index := m.functions.findIdx? (·.name == name) | return p
  let some kind := m.functions[index]!.results[0]? | return p
  if hasGuard name slot kind ((p.row index).symbolic m name).body then return p
  let some mark := callIndex? m (.runtime (.cacheSet name kind)) | return p
  return p.install index ⟨name, kind, slot, mark, p.names.size⟩ (p.fresh m name)

def plan (m : Fir.Wasm.Module) (exports : Array Name) : Plan :=
  exports.toList.foldl (Plan.request m) (.empty m)

end FirTalos.ExportRoutingRefinement

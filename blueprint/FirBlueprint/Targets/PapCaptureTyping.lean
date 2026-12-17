import FirBlueprint.Targets.PapOperandTyping
import FirBlueprint.Targets.CallTakeInversion

/-!
# Allocating and retaining one typed partial application

Only the address returned by this allocation needs a lifetime argument.
No typing condition is imposed here on unrelated heap entries.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Track one observable cell. Its reference count may change. -/
structure LivePap (rt : RuntimeState) (loc : Location) (fn : Name)
    (arity : Nat) (caps : Array Value) : Prop where
  below : loc < rt.nextLocation
  cell : ∃ c, findCell? rt.heap loc = some c ∧ c.live = true ∧
    c.object = .closure fn arity caps

variable {rt after : RuntimeState} {loc : Location} {fn : Name}
  {arity : Nat} {caps : Array Value}

theorem LivePap.prepare {start s : MachineState} {extra : LocalKinds}
    (live : LivePap start.runtime loc fn arity caps)
    (steps : OperandSteps start s extra) : LivePap s.runtime loc fn arity caps := by
  induction steps with
  | nil => exact live
  | @step s _ _ _ _ rt v _ _ producer ok ih =>
    change LivePap rt loc fn arity caps
    rcases (producer.effect ok).2 with rfl | ⟨obj, rfl⟩
    · exact ih
    · obtain ⟨c, hit, alive, payload⟩ := ih.cell
      refine ⟨Nat.lt_succ_of_lt ih.below, c, ?_, alive, payload⟩
      simp [alloc, findCell?, (Nat.ne_of_lt ih.below).symm, hit]

theorem LivePap.retain {amount : Nat}
    (live : LivePap rt loc fn arity caps)
    (inc : incLocation rt loc amount = .ok after) :
    LivePap after loc fn arity caps := by
  obtain ⟨c, found, alive, payload⟩ := live.cell
  cases p : c.persistent with
  | true =>
    simp [incLocation, getLiveCell, found, alive, p, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at inc
    exact inc ▸ live
  | false =>
    obtain ⟨mid, ok, hit, _, _, next, _⟩ :=
      setCell_spec_of_find rt loc c { c with rc := c.rc + amount } found
    simp [incLocation, getLiveCell, found, alive, p, Bind.bind, Except.bind] at inc
    simp [p, alive] at ok
    rw [← Except.ok.inj (ok.symm.trans inc)]
    exact ⟨by rw [next]; exact live.below, _, hit, alive, payload⟩

/-- Invert the pre-take cell. Last-owner release may already have killed
the cell by the time the callee runs. -/
theorem LivePap.take {name : Name} {count : Nat} {fixed : Array Value}
    (live : LivePap rt loc fn arity caps)
    (ok : takeClosureApplication rt loc = .ok (after, name, count, fixed)) :
    name = fn ∧ count = arity ∧ fixed = caps := by
  obtain ⟨c, hit, _, payload⟩ := live.cell
  obtain ⟨cell, found, _, obj, _⟩ := takeClosure_cases ok
  cases Option.some.inj (found.symm.trans hit)
  exact HeapObject.closure.inj (obj.symm.trans payload)

/-- The only initial argument typing is for the enclosing function.
The declaration and parameter row come from the same source program. -/
structure SourceEntry (start : MachineState) where
  name : Name
  owner : LCNF.Decl .impure
  body : LCNF.Code .impure
  kinds : Array AbiKind
  inputs : Array Value
  found : start.program.findDecl? name = some owner
  internal : owner.value = .code body
  control : start.control = .code body
  params : declarationParameterKinds? start.program owner = some kinds
  bind : bindParams owner.params inputs = .ok start.env
  typed : SemanticValuesAtAbi kinds.toList inputs.toList

def SourceEntry.locals {start : MachineState} (e : SourceEntry start) : LocalKinds :=
  semanticParameterLocalKinds e.owner.params.toList e.kinds.toList

theorem SourceEntry.caller {start : MachineState} (e : SourceEntry start) :
    SemanticEnvAtLocalKinds e.locals start.env :=
  e.typed.semanticEnv_of_bindParams
    (by rw [Array.length_toList, declarationParameterKinds?_size_of_some e.params]) e.bind

/-- Source facts at the allocating let. Classification uses the actual
declaration's effective parameters, including erased positions. -/
structure Capture (s : MachineState) (fn : Name) (d : LCNF.Decl .impure)
    (ks : Array AbiKind) (caps : Array Value) where
  start : MachineState
  extra : LocalKinds
  entry : SourceEntry start
  actual : Array AbiKind
  decl : LCNF.LetDecl .impure
  args : Array (LCNF.Arg .impure)
  cont : LCNF.Code .impure
  preparation : OperandSteps start s extra
  control : s.control = .code (.let decl cont)
  pap : decl.value = .pap fn args
  found : s.program.findDecl? fn = some d
  params : declarationParameterKinds? s.program d = some ks
  classified : args.mapM (supportedArgKind? (extra ++ entry.locals)) = some actual
  fits : kindsRefine actual (ks.extract 0 args.size) = true
  read : evalArgs s.env args = .ok caps
  short : args.size < d.params.size

variable {s : MachineState} {d : LCNF.Decl .impure} {ks : Array AbiKind}

def Capture.bound (a : Capture s fn d ks caps) : MachineState :=
  let (r, ref) := alloc s.runtime (.closure fn d.params.size caps)
  s.continueWith r (bind s.env a.decl.fvarId (.object ref)) a.cont

/-- A real source step binds the very address at which the typed
prefix is stored. The prefix may be empty. -/
theorem Capture.allocate (a : Capture s fn d ks caps) :
    coreStep s = .next a.bound ∧
    LivePap a.bound.runtime s.runtime.nextLocation fn d.params.size caps ∧
    SemanticValuesAtAbi (ks.extract 0 caps.size).toList caps.toList := by
  have len := evalArgs_size_of_ok a.read
  refine ⟨?_, ⟨Nat.lt_succ_self _,
    ⟨{ object := .closure fn d.params.size caps, rc := 1 }, ?_, rfl, rfl⟩⟩, ?_⟩
  · have short : ¬caps.size ≥ d.params.size := Nat.not_le.mpr (len.symm ▸ a.short)
    simp [coreStep, a.control, evalLetValue, a.pap, a.read, a.found, short,
      Bind.bind, Except.bind, Pure.pure, Except.pure, bound, MachineState.continueWith]
  · simp [bound, MachineState.continueWith, alloc, findCell?]
  · rw [len]
    exact a.preparation.values a.entry.caller a.classified a.fits a.read

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

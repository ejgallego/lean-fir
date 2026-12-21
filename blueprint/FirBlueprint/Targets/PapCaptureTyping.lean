import FirBlueprint.Targets.EvaluatedArguments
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
  /-- Fresh allocations cannot hide this lookup. -/
  below : loc < rt.nextLocation
  /-- The first matching cell is live and carries the exact captured row. -/
  cell : ∃ c, findCell? rt.heap loc = some c ∧ c.live = true ∧
    c.object = .closure fn arity caps

variable {rt after : RuntimeState} {loc : Location} {fn : Name}
  {arity : Nat} {caps : Array Value}

/-- `OperandSteps` keeps an older address allocated and its exact lookup
unchanged below the initial `nextLocation`. -/
theorem OperandSteps.findCell?_below
    {start ready : MachineState} {extra : LocalKinds} {loc : Location} {heap : OperandHeap}
    (below : loc < start.runtime.nextLocation)
    (steps : OperandSteps start ready extra heap) :
    loc < ready.runtime.nextLocation ∧
    findCell? ready.runtime.heap loc = findCell? start.runtime.heap loc := by
  have cell := steps.lookupCell loc
  rw [ite_eq_right (fun h => Nat.not_le_of_lt below h.1)] at cell
  exact ⟨below.trans_le steps.object_range.1, cell⟩

/-- Producer lets leave this older live cell accessible at its address. -/
theorem LivePap.prepare {start s : MachineState} {extra : LocalKinds}
    (live : LivePap start.runtime loc fn arity caps)
    (steps : OperandSteps start s extra) : LivePap s.runtime loc fn arity caps := by
  obtain ⟨below, same⟩ := steps.findCell?_below live.below
  exact ⟨below, same.symm ▸ live.cell⟩

/-- A successful increment preserves the live payload and allocation bound. -/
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
  /-- Name used for the enclosing declaration lookup. -/
  name : Name
  /-- Declaration containing the partial application. -/
  owner : LCNF.Decl .impure
  /-- Code before any producer lets run. -/
  body : LCNF.Code .impure
  /-- Effective kinds of the enclosing parameters. -/
  kinds : Array AbiKind
  /-- Source arguments at the start of the trace. -/
  inputs : Array Value
  /-- Resolve the owner in the machine’s own program. -/
  found : start.program.findDecl? name = some owner
  /-- Exclude host entry at the start of this trace. -/
  internal : owner.value = .code body
  /-- Begin at the first instruction of the body. -/
  control : start.control = .code body
  /-- Classify with the same program used for lookup. -/
  params : declarationParameterKinds? start.program owner = some kinds
  /-- Connect the initial environment to the supplied arguments. -/
  bind : bindParams owner.params inputs = .ok start.env
  /-- Input typing required from the enclosing call. -/
  typed : SemanticValuesAtAbi kinds.toList inputs.toList

/-- The initial local row in binding order. -/
def SourceEntry.locals {start : MachineState} (e : SourceEntry start) : LocalKinds :=
  semanticParameterLocalKinds e.owner.params.toList e.kinds.toList

/-- Derive the local row from the typed inputs and actual parameter bind. -/
theorem SourceEntry.caller {start : MachineState} (e : SourceEntry start) :
    SemanticEnvAtLocalKinds e.locals start.env :=
  e.typed.semanticEnv_of_bindParams
    (by rw [Array.length_toList, declarationParameterKinds?_size_of_some e.params]) e.bind

/-- Source facts at the allocating let. Classification uses the actual
declaration's effective parameters, including erased positions. -/
structure Capture (s : MachineState) (fn : Name) (d : LCNF.Decl .impure)
    (ks : Array AbiKind) (caps : Array Value) where
  /-- Enclosing function entry. -/
  start : MachineState
  /-- Kinds derived since entry, newest first. -/
  extra : LocalKinds
  /-- Provenance of the initial parameter environment. -/
  entry : SourceEntry start
  /-- Kinds of the raw operands used to create the closure. -/
  actual : Array AbiKind
  /-- Binder of the new closure reference. -/
  decl : LCNF.LetDecl .impure
  /-- Original operands before any erasure by the backend. -/
  args : Array (LCNF.Arg .impure)
  /-- Code following the allocation. -/
  cont : LCNF.Code .impure
  /-- All intervening lets justify their own new binding. -/
  preparation : OperandSteps start s extra .data
  /-- The partial application is the next operation. -/
  control : s.control = .code (.let decl cont)
  /-- Fix both the stored name and the operand syntax. -/
  pap : decl.value = .pap fn args
  /-- Resolve the eventual callback at allocation time. -/
  found : s.program.findDecl? fn = some d
  /-- Use the effective row of that exact declaration. -/
  params : declarationParameterKinds? s.program d = some ks
  /-- Read kinds with local producers shadowing entry bindings. -/
  classified : args.mapM (supportedArgKind? (extra ++ entry.locals)) = some actual
  /-- Compare the operands with the leading formals in order. -/
  fits : kindsRefine actual (ks.extract 0 args.size) = true
  /-- Evaluate those same operands in the source environment. -/
  read : evalArgs s.env args = .ok caps
  /-- Leave at least one formal for a later application. -/
  short : args.size < d.params.size

variable {s : MachineState} {d : LCNF.Decl .impure} {ks : Array AbiKind}

/-- The source state just after binding the allocated reference. -/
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

/-- Guard both the caller's input check and the take's liveness
requirement by the same positive increment on the allocated closure. -/
def Capture.OnPositiveRetain (a : Capture s fn d ks caps) (p : Prop) : Prop :=
  ∀ count check k, a.bound.control = .code (.inc a.decl.fvarId count check false k) →
    0 < count → p

/-- Zero and a direct transfer need no scan of the captured cells. -/
def Capture.SharedCapturesLive (a : Capture s fn d ks caps) : Prop :=
  a.OnPositiveRetain <| ∀ l, Value.object (.heap l) ∈ caps.toList →
      ∃ c, findCell? s.runtime.heap l = some c ∧ c.live = true

/-- Check only the entry references that are actually captured and have
not been shadowed by producer lets. Erasure never requires a lookup. -/
theorem Capture.live_of_inputs (a : Capture s fn d ks caps)
    (input : a.OnPositiveRetain <| ∀ x, .fvar x ∈ a.args.toList → findLocalKind? a.extra x = none →
      ∀ l, lookup a.start.env x = some (.object (.heap l)) →
      ∃ c, findCell? a.start.runtime.heap l = some c ∧ c.live = true) :
    a.SharedCapturesLive := by
  intro count check k inc positive l mem
  specialize input count check k inc positive
  obtain ⟨arg, occurs, eval⟩ := forall₂_mem_right (evaluatedArguments a.read) mem
  cases arg with
  | erased => simp [evalArg] at eval
  | type _ h => nomatch h
  | fvar x =>
    cases hit : lookup s.env x with
    | none => simp [evalArg, hit] at eval
    | some v =>
      simp only [evalArg, hit, Except.ok.injEq] at eval
      subst v
      exact a.preparation.liveLookup hit (fun clear => input x occurs clear l)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

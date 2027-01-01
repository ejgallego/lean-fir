module

public import FirTalos.HostedModel
public import Fir.LeanIR.InterpreterExamples
public import Fir.Wasm.Concrete.SpecHeapRC
meta import FirTalos.HostedModel
meta import Fir.LeanIR.InterpreterExamples
meta import Fir.LeanIR.Spec.Ownership.Check
meta import Fir.Wasm.WellFormed

/-!
# Nonpersistent reference-count increments on the hosted machine

When the operand is an object, a nonpersistent retain and the generated
import share one heap transition. The erased-input regression below shows
why the operand premise matters.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

/-- Retaining any related object-or-erased value (including `.erased` at word
zero when `check = true`) executes the generated host function and preserves
the heap relation at the same address map and heap frontier. -/
theorem incrementStep_of_objectRel
    {tables : ClosureTables} {h : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v : Spec.Value .bits32} {a : Word32}
    {amount : Nat} {check : Bool} {h' : Spec.Heap .bits32}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (object : SpecObjectRel m a v)
    (retained : Spec.retains h v amount check = .ok h') :
    ∃ mem,
      (incrementFn amount check).invoke initial
          [.i32 (UInt32.ofNat a.value)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      HeapRel tables h' mem m := by
  obtain ⟨mem, operation, cursor, related⟩ := heap.inc_value object retained
  refine ⟨mem, ?_, cursor, related⟩
  simp [incrementFn, incrementStep, clearFailure, Word32.ofUInt32_ofNat_value,
    operation, replaceHeap]

/-- Retaining a source object executes the actual generated host function and
preserves the heap relation at the same address map and heap frontier. -/
theorem incrementStep_of_heapRel
    {tables : ClosureTables} {h : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {ref : Spec.ObjectRef .bits32} {a : Word32}
    {amount : Nat} {check : Bool} {h' : Spec.Heap .bits32}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (object : SpecObjectRel m a (.object ref))
    (retained : Spec.retains h (.object ref) amount check = .ok h') :
    ∃ mem,
      (incrementFn amount check).invoke initial
          [.i32 (UInt32.ofNat a.value)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      HeapRel tables h' mem m :=
  incrementStep_of_objectRel heap object retained

private theorem source_inc_step
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {amount : Nat} {check : Bool} {tail : Spec.Code}
    (ctrl : st.control = .code sc (.inc x amount check false tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    ∃ value, sc.get x = .ok value ∧
      Spec.retains st.rt.heap value amount check = .ok next.rt.heap ∧
      next = {st with rt.heap := next.rt.heap, control := .code sc tail} := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp [Spec.advance, ctrl, Spec.runCode] at run
  cases get : sc.get x with
  | error err => simp [get, Bind.bind, Except.bind] at run
  | ok value =>
    cases retained : Spec.retains st.rt.heap value amount check with
    | error err => simp [get, retained, Bind.bind, Except.bind, Functor.map, Except.map] at run
    | ok heap =>
      simp [get, retained, Bind.bind, Except.bind, Functor.map, Except.map] at run
      have stateEq := run
      subst next
      exact ⟨value, rfl, retained, rfl⟩

/-- At a successful source `.inc` step whose operand is an object, the
represented local contains the mapped object and the actual host function
invocation succeeds. The heap relation uses the same address map. Local
correspondence is unchanged. -/
theorem CodeImage.inc_hostInvocation
    {E : Type} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {tables : ClosureTables} {seed : AddrMap} {ctx : Fir.Wasm.Context}
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {stack : List Wasm.Value} {outer : Wasm.Program} {frames : List StructuredWasmFrame}
    {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
    {st next : Spec.State .bits32} {before : StructuredWasmState Host}
    {sc : Spec.Scope .bits32} {x : FVarId} {amount : Nat} {check : Bool}
    {tail : Spec.Code}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames
      view event st before)
    (ctrl : st.control = .code sc (.inc x amount check false tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (operand : ∃ ref, sc.get x = .ok (.object ref)) :
    ∃ ref a index mem ls m program,
      sc.get x = .ok (.object ref) ∧
      SpecValueRel m (.word32 a) (.object ref) ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) x = some index ∧
      before.control = .running ls (program ++ outer) ∧
      ls.get index = some (.i32 (UInt32.ofNat a.value)) ∧
      (incrementFn amount check).invoke before.store
        [.i32 (UInt32.ofNat a.value)] = .Return [] (replaceHeap before.store mem) ∧
      mem.heapCursor = before.store.host.runtime.heap.heapCursor ∧
      HeapRel tables next.rt.heap mem m ∧
      Nonempty (LocalImage m sc (fun _ => True) fn ls) := by
  obtain ⟨trace, world, saved, sc', body, compiled, program, ls, m, state,
    lowered, emitted, runControl, same, seedExt, heap, charge, ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  obtain ⟨ref, getObject⟩ := operand
  obtain ⟨value, get, retained, nextState⟩ := source_inc_step ctrl step
  have valueEq : value = .object ref := by
    rw [get] at getObject
    exact Except.ok.inj getObject
  subst value
  obtain ⟨c, localValue, related⟩ := image.reads trivial getObject
  cases c with
  | word32 a =>
    have nonScalar : ∀ scalar, Spec.Value.object ref ≠ .scalar scalar := by
      intro scalar impossible
      cases impossible
    have objectRel : SpecObjectRel m a (.object ref) :=
      related.toObjectRel nonScalar
    obtain ⟨index, found, physical⟩ := image.physical localValue
    have physicalWord : ls.get index = some (.i32 (UInt32.ofNat a.value)) := by
      simpa [ConcreteValue.toLaneValue, physicalOfLane] using physical
    obtain ⟨mem, invoke, cursor, postHeap⟩ :=
      incrementStep_of_heapRel heap objectRel retained
    refine ⟨ref, a, index, mem, ls, m, program, getObject, related, found, runControl, physicalWord,
      invoke, cursor, postHeap, ⟨image⟩⟩
  | word64 value => cases related
  | float32 bits => cases related
  | float64 bits => cases related

/-- At any successful source `.inc` step whose operand is a non-scalar value
(either a tagged/heap object or `.erased`), the represented local contains the
related word and the actual host function invocation succeeds. -/
theorem CodeImage.inc_hostInvocation_of_nonScalar
    {E : Type} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {tables : ClosureTables} {seed : AddrMap} {ctx : Fir.Wasm.Context}
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {stack : List Wasm.Value} {outer : Wasm.Program} {frames : List StructuredWasmFrame}
    {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
    {st next : Spec.State .bits32} {before : StructuredWasmState Host}
    {sc : Spec.Scope .bits32} {x : FVarId} {amount : Nat} {check : Bool}
    {tail : Spec.Code}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames
      view event st before)
    (ctrl : st.control = .code sc (.inc x amount check false tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (nonScalar : ∀ value, sc.get x = .ok value → ∀ scalar, value ≠ .scalar scalar) :
    ∃ value a index mem ls m program,
      sc.get x = .ok value ∧
      SpecValueRel m (.word32 a) value ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) x = some index ∧
      before.control = .running ls (program ++ outer) ∧
      ls.get index = some (.i32 (UInt32.ofNat a.value)) ∧
      (incrementFn amount check).invoke before.store
        [.i32 (UInt32.ofNat a.value)] = .Return [] (replaceHeap before.store mem) ∧
      mem.heapCursor = before.store.host.runtime.heap.heapCursor ∧
      HeapRel tables next.rt.heap mem m ∧
      Nonempty (LocalImage m sc (fun _ => True) fn ls) := by
  obtain ⟨trace, world, saved, sc', body, compiled, program, ls, m, state,
    lowered, emitted, runControl, same, seedExt, heap, charge, ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  obtain ⟨value, get, retained, nextState⟩ := source_inc_step ctrl step
  obtain ⟨c, localValue, related⟩ := image.reads trivial get
  cases c with
  | word32 a =>
    have objectRel : SpecObjectRel m a value :=
      related.toObjectRel (nonScalar value get)
    obtain ⟨index, found, physical⟩ := image.physical localValue
    have physicalWord : ls.get index = some (.i32 (UInt32.ofNat a.value)) := by
      simpa [ConcreteValue.toLaneValue, physicalOfLane] using physical
    obtain ⟨mem, invoke, cursor, postHeap⟩ :=
      incrementStep_of_objectRel heap objectRel retained
    refine ⟨value, a, index, mem, ls, m, program, get, related, found, runControl, physicalWord,
      invoke, cursor, postHeap, ⟨image⟩⟩
  | word64 value =>
    cases related with
    | uint64 => exact False.elim (nonScalar _ get _ rfl)
  | float32 bits =>
    cases related with
    | float32 => exact False.elim (nonScalar _ get _ rfl)
  | float64 bits =>
    cases related with
    | float => exact False.elim (nonScalar _ get _ rfl)

end FirTalos.HostedSteps


/- Regression for FIR-BUG-wasm-none-hosted-erased-increment: checked retain of
an erased `tobject` is a no-op matching `Spec.retains`, while unchecked retain
of word zero still traps with `expectedObject`. -/
namespace FirTalos.ErasedIncrementProbe

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.InterpreterExamples Fir.Wasm.Concrete
open FirTalos.Concrete

private def entryDecl : Spec.Decl :=
  decl `retain #[param x LCNF.ImpureType.tobject] LCNF.ImpureType.tobject
    (.code (.inc x 1 true false (.dec x 1 true false none (.return x))))

private def uncheckedEntryDecl : Spec.Decl :=
  decl `retainUnchecked #[param x LCNF.ImpureType.tobject] LCNF.ImpureType.tobject
    (.code (.inc x 1 false false (.return x)))

private def program : ImpureProgram := { decls := #[entryDecl] }
private def uncheckedProgram : ImpureProgram := { decls := #[uncheckedEntryDecl] }
private def source := Spec.Module.ofProgram program
private def args : Array (Spec.Value .bits32) := #[.erased]

example : Spec.EntryArgs source `retain args [] := by
  have found : source.program.findDecl? `retain = some entryDecl := by
    simp [source, program, Spec.Module.ofProgram, Program.findDecl?, entryDecl, decl]
  refine ⟨⟨entryDecl, found, .cons (t := .tobject) rfl rfl .nil⟩, ?_⟩
  intro i hi
  have empty : (Spec.Roots.arguments {} source `retain args).borrowed = [] := by
    simp [Spec.Roots.arguments, found, entryDecl, decl, args,
      Spec.Roots.add, Spec.Value.loc?]
  rw [empty] at hi
  exact hi

example (m : AddrMap) : SpecValueRel m (.word32 Word32.zero) .erased := .erased

#guard (Spec.checkTier1Ownership .bits32 source `retain).isOk
#guard Fir.Wasm.supportedProgram program
#guard match Spec.atTime source (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unused")
    (Spec.start source `retain args) 5 with
  | .inr ⟨.ret .erased, [], rt⟩ => rt.heap.isEmpty && rt.trace.isEmpty && rt.world == 0
  | _ => false

#guard match hostedBackend.compile program #[`retain] with
  | .error _ => false
  | .ok art =>
    let wm := art.adapted.wasmModule
    match wm.findExport (Fir.Wasm.Symbol.spelling `retain),
        FirTalos.Concrete.resolveHosts art.symbolic with
    | some id, .ok hosts =>
      let store := initialStore art.symbolic wm rejectExternalImpl
      match Wasm.run 50 wm id store [.i32 0] hosts.env with
      | .Success [.i32 0] final =>
        final.host.failure?.isNone &&
        final.host.runtime.trace.isEmpty &&
        final.host.runtime.world == 0
      | _ => false
    | _, _ => false

#guard match hostedBackend.compile uncheckedProgram #[`retainUnchecked] with
  | .error _ => false
  | .ok art =>
    let wm := art.adapted.wasmModule
    match wm.findExport (Fir.Wasm.Symbol.spelling `retainUnchecked),
        FirTalos.Concrete.resolveHosts art.symbolic with
    | some id, .ok hosts =>
      let store := initialStore art.symbolic wm rejectExternalImpl
      match Wasm.run 50 wm id store [.i32 0] hosts.env with
      | .Trap final _ =>
        match final.host.failure? with
        | some (.runtime (.source (.runtime .expectedObject))) => true
        | _ => false
      | _ => false
    | _, _ => false

end FirTalos.ErasedIncrementProbe

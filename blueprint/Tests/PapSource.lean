import FirBlueprint.Targets.PapNamedTransfer
import Fir.LeanIR.InterpreterExamples

/-! Regression controls for the typed source route. No compiled behavior
is assumed. The UInt64 box has a coarser compiler local than its use. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

namespace PapSourceTest

private def target := decl `project
  #[param x LCNF.ImpureType.void, param y objType, param z objType] objType (.code (.return y))
private def applyDecl := letDecl r objType (.fvar j #[.fvar z])
private def freshBox := letDecl z LCNF.ImpureType.tobject (.box u64Type x)
private def applyCode : LCNF.Code .impure := .let applyDecl (.return r)
private def body : LCNF.Code .impure := .let freshBox applyCode
private def receiver := decl `apply #[param x u64Type, param j objType] objType (.code body)
private def kinds : Array AbiKind := #[.erased, .object, .object]
private def inputs : Array (LCNF.Arg .impure) := #[.erased, .fvar p]
private def boxDecl := letDecl p LCNF.ImpureType.tobject (.box u64Type u)
private def makePap := letDecl c objType (.pap `project inputs)
private def invoke := letDecl r objType (.fap `apply #[.fvar u, .fvar c])
private def code : LCNF.Code .impure := .let invoke (.return r)
private def entryCode : LCNF.Code .impure := .let boxDecl (.let makePap code)
private def owner := decl `main #[param u u64Type] objType (.code entryCode)
private def start (n : UInt64) : MachineState :=
  { program := ⟨#[target, receiver, owner]⟩
    control := .code (.let boxDecl (.let makePap code))
    env := [(u, .scalar (.uint64 n))] }
private def boxed (n : UInt64) : MachineState :=
  (start n).continueWith (alloc {} (.boxed u64Type (.scalar (.uint64 n)))).1
    (bind (start n).env p (.object (.heap (start n).runtime.nextLocation))) (.let makePap code)
private def caps (n : UInt64) : Array Value :=
  #[.erased, .object (.heap (start n).runtime.nextLocation)]

example : boxResultKind u64Type .tobject = .tobject := rfl
example : kindsRefine #[.erased, .tobject] (kinds.extract 0 2) = false := by decide +kernel
example : kindsRefine #[.object, .object] (kinds.extract 0 2) = false := by decide +kernel

private def capture (n : UInt64) : Capture (boxed n) `project target kinds (caps n) where
  start := start n
  extra := [(p, .object)]
  entry := {
    name := `main, owner, body := entryCode, kinds := #[.uint64]
    inputs := #[.scalar (.uint64 n)]
    found := rfl, internal := rfl, control := rfl, bind := rfl
    params := by
      simp [start, owner, decl, declarationParameterKinds?, List.mapM_cons]
      rfl
    typed := .cons .uint64 .nil }
  actual := #[.erased, .object]
  decl := makePap
  args := inputs
  cont := code
  preparation := .step (d := boxDecl) (k := .let makePap code) (s := start n)
    (v := .object (.heap (start n).runtime.nextLocation))
    (rt := (alloc {} (.boxed u64Type (.scalar (.uint64 n)))).1)
    .nil rfl (.heapBox boxUsesTaggedRepresentation_uint64) rfl
  control := rfl
  pap := rfl
  found := rfl
  params := by
    simp [boxed, MachineState.continueWith, start, target, kinds,
      Fir.LeanIR.InterpreterExamples.decl, declarationParameterKinds?, List.mapM_cons]
    rfl
  classified := by simp [inputs, supportedArgKind?, findLocalKind?, List.mapM_cons]
  fits := by decide +kernel
  read := by simp [inputs, evalArgs, List.mapM_cons, evalArg, boxed,
    MachineState.continueWith, caps, Bind.bind, Except.bind, Pure.pure, Except.pure]
  short := by decide

example (n : UInt64) :
    FirTalos.Concrete.SemanticValuesAtAbi [.erased, .object] (caps n).toList :=
  (capture n).allocate.2.2

private def hop (n : UInt64) : NamedHop (capture n) where
  before := (capture n).bound
  pass := .direct
  decl := invoke
  cont := .return r
  name := `apply
  args := #[.fvar u, .fvar c]
  values := #[.scalar (.uint64 n), .object (.heap (boxed n).runtime.nextLocation)]
  receiver := receiver
  body := body
  env := [(j, .object (.heap (boxed n).runtime.nextLocation)), (x, .scalar (.uint64 n))]
  actual := #[.uint64, .object]
  kinds := #[.uint64, .object]
  params := by
    simp [boxed, MachineState.continueWith, start, receiver, decl,
      declarationParameterKinds?, List.mapM_cons]
    rfl
  classified := by
    simp [List.mapM_cons, supportedArgKind?]
    rfl
  fits := by decide +kernel
  index := 1
  control := rfl
  call := rfl
  read := by
    simp [evalArgs, List.mapM_cons, evalArg, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  found := rfl
  internal := rfl
  distinct := by simp [receiver, decl, param, x, j]
  bound := rfl
  valid := by decide
  position := rfl

private def ready (n : UInt64) : MachineState :=
  let st := (hop n).entry
  st.continueWith (alloc st.runtime (.boxed u64Type (.scalar (.uint64 n)))).1
    (bind st.env z (.object (.heap st.runtime.nextLocation))) applyCode

private theorem operands (n : UInt64) :
    OperandSteps (hop n).entry (ready n) ([(z, .object)]) :=
  .step (d := freshBox) (k := applyCode) (s := (hop n).entry)
    (v := .object (.heap (hop n).entry.runtime.nextLocation))
    (rt := (alloc (hop n).entry.runtime (.boxed u64Type (.scalar (.uint64 n)))).1)
    .nil rfl (.heapBox boxUsesTaggedRepresentation_uint64) rfl

private def pending (n : UInt64) : MachineState :=
  { pushBindFrame (ready n) applyDecl (.return r) with
    control := .invokeValue (.object (.heap (boxed n).runtime.nextLocation))
      #[.object (.heap (hop n).entry.runtime.nextLocation)] }

private def advance (st : MachineState) : MachineState :=
  match coreStep st with
  | .next next => next
  | _ => st

-- Parameter 1 is the closure. A second box in the receiver must preserve it.
example (n : UInt64) :
    ∃ fuel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry.CoreSteps
      fuel (start n) (advance (pending n)) ∧
      lookup (ready n).env j = some (.object (.heap (boxed n).runtime.nextLocation)) ∧
      FirTalos.Concrete.SemanticValuesAtAbi kinds.toList
        (caps n ++ #[Value.object (.heap (hop n).entry.runtime.nextLocation)]).toList := by
  have ok := (hop n).enter (decl := applyDecl) (k := .return r) (body := .return y)
    (pending := pending n) (t := advance (pending n))
    (args := #[.fvar z]) (vs := #[.object (.heap (hop n).entry.runtime.nextLocation)])
    (actual := #[.object]) (operands n) rfl rfl rfl
    (by simp [supportedArgKind?, findLocalKind?, List.mapM_cons])
    (by change kindsRefine #[.object] (kinds.extract 2 3) = true; decide +kernel)
    (by simp [evalArgs, evalArg, ready, MachineState.continueWith, List.mapM_cons,
      Bind.bind, Except.bind, Pure.pure, Except.pure])
    rfl (by
      simp [coreStep, ready, applyCode, MachineState.continueWith, evalLetValue, applyDecl,
        letDecl, lookupValue, evalArgs, List.mapM_cons, evalArg, Bind.bind, Except.bind,
        Pure.pure, Except.pure, pending, pushBindFrame]
      rfl) (by rfl) (by rfl) (by rfl)
  obtain ⟨⟨fuel, path⟩, _, hit, _, _, _, _, typed⟩ := ok
  exact ⟨fuel, path, hit, typed⟩

-- A preceding live target has the same arity and capture count. It
-- returns the receiver's new box instead of the captured box.
run_cmd do
  for shared in [false, true] do
    for bad in [false, true] do
      let other := decl `other target.params objType (.code (.return z))
      let first := letDecl s objType (.pap `other inputs)
      let last := if shared then LCNF.Code.inc c 1 false false code else code
      let main := decl `main #[param u u64Type] objType (.code <|
        .let boxDecl <| .let first <| .let makePap last)
      let selected := if bad then
          { target with params := target.params.set! 2 (param z u64Type) }
        else target
      let prog : Fir.LeanIR.ImpureProgram := ⟨#[other, selected, receiver, main]⟩
      let some ks := declarationParameterKinds? prog selected | throwError "missing row"
      unless kindsRefine #[.object] (ks.extract 2 ks.size) == !bad do
        throwError "unused incompatible parameter passed classification"
      let .done obs := runProgram 24 rejectExternals prog `main #[.scalar (.uint64 7)]
        | throwError "unexpected timeout"
      unless obs.outcome == .returned (.object (.heap 0)) do
        throwError "wrong target or argument order"
      let some old := findCell? obs.heap 1 | throwError "missing other cell"
      let some called := findCell? obs.heap 2 | throwError "missing called cell"
      unless old.live && old.rc == 1 && called.live == shared &&
          called.rc == (if shared then 1 else 0) do
        throwError "wrong cell or ownership case"

end PapSourceTest

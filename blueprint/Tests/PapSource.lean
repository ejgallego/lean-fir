import FirBlueprint.Targets.PapCaptureTyping
import Fir.LeanIR.InterpreterExamples

/-! Regression controls for the typed source route. No compiled behavior
is assumed. The UInt64 box has a coarser compiler local than its use. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

namespace PapSourceTest

private def target := decl `project
  #[param x LCNF.ImpureType.void, param y objType, param z objType] objType (.code (.return y))
private def kinds : Array AbiKind := #[.erased, .object, .object]
private def inputs : Array (LCNF.Arg .impure) := #[.erased, .fvar p]
private def boxDecl := letDecl p LCNF.ImpureType.tobject (.box u64Type u)
private def makePap := letDecl c objType (.pap `project inputs)
private def code : LCNF.Code .impure :=
  .let (letDecl r objType (.fap `apply #[.fvar u, .fvar c])) (.return r)
private def start (n : UInt64) : MachineState :=
  { program := ⟨#[target]⟩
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
  extra := insertLocal [] p .object
  locals := []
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
  caller := by intro _ _ h; cases h
  classified := by simp [inputs, supportedArgKind?, insertLocal, findLocalKind?, List.mapM_cons]
  fits := by decide +kernel
  read := by simp [inputs, evalArgs, List.mapM_cons, evalArg, boxed,
    MachineState.continueWith, caps, Bind.bind, Except.bind, Pure.pure, Except.pure]
  short := by decide

example (n : UInt64) :
    FirTalos.Concrete.SemanticValuesAtAbi [.erased, .object] (caps n).toList :=
  (capture n).allocate.2.2

end PapSourceTest

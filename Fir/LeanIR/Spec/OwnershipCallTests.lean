import Fir.LeanIR.Spec
import Fir.Compiler.LCNF
import Lean.Elab.Command

open Lean Fir.LeanIR Fir.LeanIR.Spec
open Lean.Compiler

namespace Fir.LeanIR.Spec.OwnershipCallTests

structure PairStrings where
  fst : String
  snd : String

@[noinline] def keepString (s : String) : String := s

def updateFst (p : PairStrings) : PairStrings :=
  {p with fst := keepString p.fst}

run_cmd Lean.Elab.Command.liftCoreM do
  let entry := ``Fir.LeanIR.Spec.OwnershipCallTests.updateFst
  let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry #[]
  let some d := art.program.findDecl? entry
    | throwError "compiled {entry} is missing"
  let .code _ := d.value
    | throwError "compiled {entry} is not executable code"
  let module := Module.ofProgram art.program
  unless (Fir.LeanIR.Spec.RC.bodyCallees module entry).contains
      ``Fir.LeanIR.Spec.OwnershipCallTests.keepString do
    throwError "compiled {entry} lost the named keepString call"
  for a in [WordSize.bits32,.bits64] do
    if let .error why := checkTier1Ownership a module entry then
      throwError "A7 call probe rejected {entry} at {repr a}: {why}"

private def ptr (l : Nat) : Value .bits32 := .object (.heap l)
private def parent : Constructor .bits32 :=
  ⟨0,#[ptr 1],#[some 8],Array.replicate 4 none⟩
private def frameHeap : Heap .bits32 :=
  #[{object := .ctor parent},{object := .string "child"}]

example : RC.Fields.NoOpenReceiver frameHeap (RC.Fields.mask 0 [0]) #[ptr 1] := by
  apply RC.Fields.noOpenReceiver_mask
  · intro v mem
    have same : v = ptr 1 := by simpa using mem
    subst v
    decide
  · decide

example : ¬ RC.Fields.NoOpenReceiver frameHeap (RC.Fields.mask 0 [0]) #[ptr 0] := by
  intro disjoint
  have path : Reachable frameHeap #[ptr 0] 0 :=
    .root (v := ptr 0) (by simp) (by simp [pointsTo,ptr,Value.loc?])
  exact disjoint 0 ⟨0,by simp [RC.Fields.mask]⟩ 0 path rfl

end Fir.LeanIR.Spec.OwnershipCallTests

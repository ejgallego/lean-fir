import Fir.LeanIR.Spec

open Lean Fir.LeanIR Fir.LeanIR.Spec
open Lean.Compiler
open Lean.Compiler

namespace Fir.LeanIR.Spec.OwnershipCallTests

private def arg : FVarId := ⟨`arg⟩
private def answer : FVarId := ⟨`answer⟩
private def objParam (x : FVarId) (borrow := false) : Param :=
  ⟨x,x.name,LCNF.ImpureType.object,borrow⟩
private def decl (n : Name) (ps : Array Param) (k : Code) : Decl :=
  { name := n, params := ps, levelParams := [], type := LCNF.ImpureType.object,
    inlineAttr? := none, value := .code k }

private def namedIdentity : Decl :=
  decl `namedIdentity #[objParam arg true] (.inc arg 1 false false (.return arg))

private def namedMap : Decl :=
  decl `namedMap #[objParam arg true]
    (.let ⟨answer,`answer,LCNF.ImpureType.object,
      .fap `namedIdentity #[.fvar arg]⟩ (.return answer))

private def namedMapModule : Module := Module.ofProgram ⟨#[namedIdentity,namedMap]⟩

-- The internal call uses the checked noSlots body frame from namedIdentity.
#guard (checkTier1Ownership .bits32 namedMapModule `namedMap).isOk
#guard (checkTier1Ownership .bits64 namedMapModule `namedMap).isOk

structure PairStrings where
  fst : String
  snd : String

@[noinline] def keepString (s : String) : String := s

def updateFst (p : PairStrings) : PairStrings :=
  {p with fst := keepString p.fst}

@[noinline] def mapKeep (s : String) : String := s

def mapStrings (xs : List String) : List String := xs.map mapKeep

def mapRecursive : List String → List String
  | [] => []
  | x :: xs => mapKeep x :: mapRecursive xs

inductive T where
  | leaf (value : String)
  | node (left right : T)

def T.mirror : T → T
  | .leaf value => .leaf value
  | .node left right => .node (mirror right) (mirror left)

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

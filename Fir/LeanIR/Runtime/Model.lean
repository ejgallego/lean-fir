module

public import Lean.Expr

/-!
# Impure values, heap observations, runtime state and outcomes
-/

@[expose] public section

namespace Fir.LeanIR.Impure

open Lean

abbrev Location := Nat

inductive ObjectRef where
  | tagged (payload : UInt64)
  | heap (location : Location)
  deriving Inhabited, BEq, Repr

inductive ScalarValue where
  | uint8 (value : UInt8)
  | uint16 (value : UInt16)
  | uint32 (value : UInt32)
  | uint64 (value : UInt64)
  /-- An IEEE-754 binary32 value, represented by its exact physical bits. -/
  | float32Bits (bits : UInt32)
  /-- An IEEE-754 binary64 value, represented by its exact physical bits. -/
  | float64Bits (bits : UInt64)
  deriving Inhabited, BEq, Repr

/-- Values in final impure LCNF, including the internal reset/reuse token. -/
inductive Value where
  | object (reference : ObjectRef)
  | usize (value : UInt64)
  | scalar (value : ScalarValue)
  | erased
  | reuseToken (location? : Option Location)
  deriving Inhabited, BEq, Repr

structure ScalarField where
  width : Nat
  offset : Nat
  value : ScalarValue
  deriving Inhabited, BEq, Repr

structure ConstructorObject where
  tag : Nat
  objectFields : Array Value
  usizeFields : Array UInt64
  scalarFields : List ScalarField
  deriving Inhabited, BEq, Repr

inductive HeapObject where
  | ctor (object : ConstructorObject)
  | closure (function : Name) (arity : Nat) (fixed : Array Value)
  | boxed (type : Expr) (value : Value)
  | string (value : String)
  | natural (value : Nat)
  | integer (value : Int)
  | byteArray (value : Array UInt8)
  /-- A generic Lean `Array` runtime object. `capacity` is the number of
  allocated element slots and must be at least `elements.size`. Only the live
  prefix owns references. -/
  | array (elements : Array Value) (capacity : Nat)
  | opaque (typeName : Name)
  deriving Inhabited, BEq

structure HeapCell where
  object : HeapObject
  rc : Nat := 1
  persistent : Bool := false
  live : Bool := true
  deriving Inhabited, BEq

abbrev Heap := List (Location × HeapCell)
abbrev Globals := List (Name × Value)
abbrev Env := List (FVarId × Value)

structure ExternalEvent where
  name : Name
  args : Array Value
  result : Value
  deriving Inhabited, BEq, Repr

structure RuntimeState where
  heap : Heap := []
  nextLocation : Location := 0
  globals : Globals := []
  world : Nat := 0
  trace : Array ExternalEvent := #[]
  deriving Inhabited, BEq

inductive RuntimeFault where
  | unknownVar (fvarId : FVarId)
  | unknownDecl (name : Name)
  | unknownJoinPoint (fvarId : FVarId)
  | arityMismatch (expected actual : Nat)
  | deadObject (location : Location)
  | expectedObject
  | expectedConstructor
  | expectedClosure
  | expectedScalar
  | expectedUSize
  | expectedReuseToken
  | objectFieldOutOfBounds (index size : Nat)
  | usizeFieldOutOfBounds (index size : Nat)
  | scalarFieldMissing (width offset : Nat)
  | invalidCases
  | referenceCountUnderflow (location : Location)
  | expectedHeapReference
  | externalFailure (name : Name) (message : String)
  | unreachable
  | malformed (message : String)
  deriving Inhabited, BEq, Repr

def lookup : Env → FVarId → Option Value
  | [], _ => none
  | (candidate, value) :: rest, fvarId =>
      if candidate.name == fvarId.name then some value else lookup rest fvarId

def findCell? : Heap → Location → Option HeapCell
  | [], _ => none
  | (candidate, cell) :: rest, location =>
      if candidate == location then some cell else findCell? rest location

def findGlobal? : Globals → Name → Option Value
  | [], _ => none
  | (candidate, value) :: rest, name =>
      if candidate == name then some value else findGlobal? rest name

structure ExternalRequest where
  name : Name
  paramTypes : Array Expr
  resultType : Expr
  args : Array Value
  deriving Inhabited, BEq

structure ExternalResponse where
  value : Value
  heap : Heap
  nextLocation : Location
  world : Nat
  deriving Inhabited, BEq

inductive Outcome where
  | returned (value : Value)
  | fault (fault : RuntimeFault)
  deriving Inhabited, BEq, Repr

structure Observation where
  outcome : Outcome
  heap : Heap
  world : Nat
  trace : Array ExternalEvent
  deriving Inhabited, BEq

end Fir.LeanIR.Impure

module

public import Fir.Compiler.PrimitiveTable

/-!
# Totality of scalar floating-point externals

The two words range over all bit patterns. A unary operation ignores the
second word. The result uses the meaning stored in the shared declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Fir.Compiler.Primitives
open Fir.LeanIR Fir.LeanIR.Spec Fir.LeanIR.FloatPrimitives

structure FloatCall where
  args : Array (ScalarValue .bits32)
  result : ScalarValue .bits32

def floatCall (x y : UInt64) : Meaning → FloatCall
  | .fromWord f => ⟨#[.uint64 x], .float (f x).val⟩
  | .toWord f => ⟨#[.float x], .uint64 (f ⟨x⟩)⟩
  | .unary f => ⟨#[.float x], .float (f ⟨x⟩).val⟩
  | .binary f => ⟨#[.float x, .float y], .float (f ⟨x⟩ ⟨y⟩).val⟩
  | .decision f => ⟨#[.float x, .float y], .uint8 (if f ⟨x⟩ ⟨y⟩ then 1 else 0)⟩

private theorem floatLent (ps : Array Spec.Param) (xs : Array (ScalarValue .bits32)) :
    allLent ps (xs.map Value.scalar) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨p, v⟩ hp
  rw [Array.toList_map] at hp
  obtain ⟨s, _, hs⟩ := List.mem_map.mp (List.of_mem_zip hp).2
  change Value.scalar s = v at hs
  subst v
  simp [Value.loc?]

private theorem floatResult (x y : UInt64) (m : Meaning) (h : Heap .bits32) :
    (contents h ((floatCall x y m).args.map Value.scalar)).bind (floatFunction m) =
      some (.scalar (floatCall x y m).result) := by
  cases m <;> simp [contents, floatCall, content, floatFunction, fn1, fn1?, fn2, fn2?,
    Leaf.read, Leaf.give] <;> rfl

/-- All floating inputs at the specified argument and result types give
an answer. The source preserves heap and world and emits no report. -/
theorem float_reply (op : Op) (x y : UInt64) (q : Request .bits32)
    (h : Heap .bits32) (world : Nat)
    (name : q.name = op.entry.name)
    (args : q.args = (floatCall x y op.entry.meaning).args.map Value.scalar)
    (result : q.result = .scalar (floatCall x y op.entry.meaning).result.type)
    (mode : q.resultMode = .owned) :
    scalarPrimitives.meaning q h world =
      .ok (.scalar (floatCall x y op.entry.meaning).result) h world := by
  change leafMeaning (fun cs => do (← leafTable q.name) cs) q h world = _
  unfold leafMeaning
  rw [name, leafTable_float, args, floatLent, mode]
  have run : (fun cs => do (← some (floatFunction op.entry.meaning)) cs) = floatFunction op.entry.meaning := rfl
  rw [run, floatResult]
  simp only [answerable, build, Value.matchesType, result]
  cases (floatCall x y op.entry.meaning).result.type <;> rfl

end Fir.Compiler.Primitives

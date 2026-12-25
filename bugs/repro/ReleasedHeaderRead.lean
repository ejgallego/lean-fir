import Fir.Wasm.Concrete.Runtime

/-! A released block at 1024 has 72 bytes. Its old payload, from 1056 on, reads as
the header of a live object. The linked allocator keeps the link of its free list
in the first payload word; the hosted model leaves the old bytes. -/

open Fir.Wasm.Concrete

def addressAt (n : Nat) (h : n < UInt32.size := by decide) : Word32 := ⟨n, h⟩

def spoof : Header :=
  { kind := .string, persistent := false, live := true, refCount := 1, allocationBytes := 40,
    aux0 := 0, aux1 := 0, aux2 := 0, aux3 := 0 }

def hosted : Except MemoryError MemoryState := do
  let block := addressAt 1024
  let memory := LinearMemory.withPages 1
  let memory ← ({ spoof with live := false, allocationBytes := 72 } : Header).write memory block
  let memory ← spoof.write memory (addressAt 1056)
  return { memory, heapCursor := 1096, released := [{ address := block, bytes := 72 }] }

/-- The same memory with the end of the free list in the link word. -/
def linked : Except MemoryError MemoryState := do
  let state ← hosted
  return { state with memory := ← state.memory.writeUInt32 1056 0 }

def shared (state : Except MemoryError MemoryState) : Option UInt8 := do
  let state ← state.toOption
  (readIsShared state (addressAt 1056)).toOption

/-- info: some 0 -/
#guard_msgs in #eval shared hosted
/-- info: none -/
#guard_msgs in #eval shared linked

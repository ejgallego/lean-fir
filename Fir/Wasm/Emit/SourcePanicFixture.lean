module


/-!
Functions that panic and continue. The same definitions run as native code
and, through captured final LCNF, in Wasm modules with and without reports.
The message text contains this module's name and the source positions.
-/

@[expose] public section

namespace Fir.Wasm.Emit.SourcePanicFixture

/-- One `panicCore` call on arguments chosen by the caller. -/
@[export fir_panic_core]
def core {α : Type} (fallback : α) (message : String) : α :=
  @panicCore α ⟨fallback⟩ message

/-- Continue with an immediate default. -/
@[export fir_panic_immediate]
def immediate (index : UInt32) : UInt32 :=
  have : Inhabited Nat := ⟨17⟩
  let value : Nat := if index < 10 then index.toNat * 2 else panic! s!"no entry {index}"
  value.toUInt32 * 100 + index

/-- Continue with a heap default, then use the default itself. -/
@[export fir_panic_heap]
def heap (fallback : String) (index : UInt32) : String :=
  have : Inhabited String := ⟨fallback⟩
  let value : String := if index < 10 then "found" else panic! "λ: no entry"
  value ++ "+" ++ fallback

/-- Update the message after reporting it. -/
@[export fir_panic_update]
def update (message : String) : String :=
  have : Inhabited Nat := ⟨17⟩
  let value : Nat := panic message
  if value == 17 then message.push '!' else message

/-- Several panics in one call, with different types and defaults. -/
@[export fir_panic_several]
def several (index : UInt32) : UInt32 :=
  have : Inhabited Nat := ⟨3⟩
  have : Inhabited String := ⟨"four"⟩
  let first : Nat := panic! "first"
  let second : String := panic! s!"second after {first}"
  let third : UInt32 := if index == second.utf8ByteSize.toUInt32 then unreachable! else 1
  first.toUInt32 * 100 + second.utf8ByteSize.toUInt32 * 10 + third

def repeatFrom (count : Nat) (total : UInt32) : UInt32 :=
  match count with
  | 0 => total
  | rest + 1 =>
      have : Inhabited UInt32 := ⟨5⟩
      let step : UInt32 := if rest % 2 == 0 then panic! s!"step {rest}" else 1
      repeatFrom rest (total * 3 + step)

/-- Panic on every second step of a loop whose result needs every step. -/
@[export fir_panic_repeated]
def repeated (count : UInt32) : UInt32 :=
  repeatFrom count.toNat 0

/-- `a[i]!` whose result outlives the array: the owned getter. -/
@[export fir_panic_array_get]
def arrayGet {α : Type} (fallback : α) (values : Array α) (index : Nat) : α :=
  have : Inhabited α := ⟨fallback⟩
  values[index]!

/-- `a[i]!` whose result is only inspected: the borrowed getter. -/
@[export fir_panic_array_read]
def arrayRead (fallback : String) (values : Array String) (index : Nat) : UInt32 :=
  have : Inhabited String := ⟨fallback⟩
  values[index]!.utf8ByteSize.toUInt32 * 10 + values.size.toUInt32

def sumFrom (values : Array Nat) (count : Nat) (total : UInt32) : UInt32 :=
  match count with
  | 0 => total
  | rest + 1 =>
      have : Inhabited Nat := ⟨5⟩
      sumFrom values rest (total * 3 + values[rest]!.toUInt32)

/-- Read below `count` from an array of three elements. -/
@[export fir_panic_array_sum]
def arraySum (count : UInt32) : UInt32 :=
  sumFrom #[7, 8, 9] count.toNat 0

/-- `a.set! i v`, called directly so that a linker may inline the update. -/
@[export fir_panic_array_set]
def arraySet {α : Type} (values : Array α) (index : Nat) (value : α) : Array α :=
  values.set! index value

def fillFrom (values : Array Nat) (count : Nat) : Array Nat :=
  match count with
  | 0 => values
  | rest + 1 =>
      have : Inhabited Nat := ⟨5⟩
      fillFrom (values.set! rest (values[rest]! + values[rest / 2]!)) rest

/-- Read and write below `count` in an array of three elements. -/
@[export fir_panic_array_fill]
def arrayFill (count : UInt32) : UInt32 :=
  sumFrom (fillFrom #[7, 8, 9] count.toNat) 3 0

/-- Failed accesses and explicit panics in one call, each needing the previous. -/
@[export fir_panic_array_mixed]
def arrayMixed (values : Array String) (index : Nat) : String :=
  have : Inhabited String := ⟨"none"⟩
  let first := values[index]!
  let second : String := panic! s!"after {first}"
  let values := values.set! (index + second.utf8ByteSize) (second ++ "!")
  let third := values[index + first.utf8ByteSize]!
  let fourth : String := panic! s!"then {third}"
  let values := (values.set! 1 fourth).set! index third
  first ++ second ++ third ++ values.foldl (· ++ ·) ""

/-- The one import of the module that `FirWasmPanicSource` links with a host. -/
@[extern "fir_panic_host_step"]
opaque hostStep (value : UInt32) : UInt32

/--
Host calls between failures, each needing the result of the previous step. The
fourth step succeeds and the last three failures follow the last host call.
-/
@[export fir_panic_host_alternate]
def hostAlternate (values : Array String) (spare : String) (seed : UInt32) :
    Array String :=
  have : Inhabited String := ⟨spare⟩
  let step := hostStep seed
  let first := values[step.toNat + 3]!
  let step := hostStep (step + first.utf8ByteSize.toUInt32)
  let second : String := panic! s!"after {step}"
  let step := hostStep (step + second.utf8ByteSize.toUInt32)
  let values := values.set! (step.toNat + 3) (second ++ "!")
  let step := hostStep (step + values.size.toUInt32)
  let values := values.set! 1 s!"{second}{step}"
  let step := hostStep (step + values[1]!.utf8ByteSize.toUInt32)
  let last : String := panic! s!"last {step}"
  let final := values[step.toNat + last.utf8ByteSize]!
  values.set! values.size final

/-- Failed reads in loops of chosen lengths, with a host call between loops. -/
@[export fir_panic_host_bursts]
def hostBursts (small large : UInt32) : UInt32 :=
  let read (count total : UInt32) := sumFrom #[7, 8, 9] count.toNat total
  let step := hostStep 1
  let step := hostStep (read small step)
  let step := hostStep (read large step)
  let step := hostStep (read small step)
  read small step

end Fir.Wasm.Emit.SourcePanicFixture

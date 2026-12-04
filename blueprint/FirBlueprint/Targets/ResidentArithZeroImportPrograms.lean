import FirBlueprint.Targets.ResidentArithZeroImportLink
import FirBlueprint.Targets.ArithFragmentAcceptance
import FirBlueprint.Targets.WasmBinaryDecoder
import Fir.Wasm.Emit.Binary

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open FirBlueprint.Contracts.ArithFragment FirBlueprint.Targets.ArithFragment
open FirBlueprint.Targets.ArithFragment.Examples FirBlueprint.Targets.WasmBinaryDecoder

namespace FirBlueprint.Targets.ResidentArithZeroImport

private def idOf (n : Name) : FVarId := ⟨n⟩

def recursiveFunction (entry : Name) (test combine : NatOperation) (threshold base : Nat) (k : AbiKind) (resident := false) :
    Fir.Wasm.Function :=
  let get (n : Name) := Instruction.localGet (idOf n)
  let set (n : Name) := Instruction.localSet (idOf n)
  let lit (n : Nat) := if resident then Instruction.i32Const .tobject (word n)
    else Instruction.call (.runtime (.literal (.nat n) .tobject))
  let call (n : Name) := Instruction.call (.declaration n)
  { name := entry, params := #[(idOf `input, .tobject)], results := #[k]
    locals := #[(idOf `threshold, .tobject), (idOf `done, .uint8), (idOf `base, .tobject),
      (idOf `one, .tobject), (idOf `predecessor, .tobject), (idOf `recursive, k),
      (idOf `result, .tobject)]
    body := [lit threshold, set `threshold, get `input, get `threshold, call test.name,
      set `done, get `done, .i32Const .uint8 1, .i32Eq,
      .ifElse [lit base, set `base, get `base, .ret]
        [lit 1, set `one, get `input, get `one, call NatOperation.sub.name, set `predecessor,
          get `predecessor, call entry, set `recursive, get `input, get `recursive,
          call combine.name, set `result, get `result, .ret]] }

def factorialSymbolic (k : AbiKind) : Fir.Wasm.Module := arithSymbolicModule factorialProgram
  #[recursiveFunction factorialEntry .eq .mul 0 1 k]

def triangularSymbolic (k : AbiKind) : Fir.Wasm.Module := arithSymbolicModule triangularSumProgram
  #[recursiveFunction triangularSumEntry .lt .add 1 0 k]

def exampleLinked (entry : Name) (test combine : NatOperation) (threshold base : Nat)
    (k : AbiKind) : Fir.Wasm.Module :=
  { imports := #[], runtimeOperations := #[], initializers := #[], exports := #[entry]
    functions := #[recursiveFunction entry test combine threshold base k true,
      symbolicHelper test, symbolicHelper .sub, symbolicHelper combine] }

abbrev factorialLinked := exampleLinked factorialEntry .eq .mul 0 1
abbrev triangularLinked := exampleLinked triangularSumEntry .lt .add 1 0

end FirBlueprint.Targets.ResidentArithZeroImport

import FirTalos.Binary.FloatBridge
import Fir.Compiler.ContractProbes

open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.ContractProbes Fir.Compiler.Primitives
open Fir.Wasm.Concrete FirTalos.HostedSteps FirTalos.Binary.LinkerFloat
open Lean.Compiler.LCNF.ImpureType (float)

namespace FloatHostArity

def source : Spec.Module :=
  Spec.Module.ofProgram (externCall `Float.neg [float] float)
    (fun _ => {publicIO := false})

def request : ConcreteExternalRequest :=
  { name := `Float.neg, paramTypes := #[float], resultType := float
    paramKinds := #[.float], resultKind := .float
    args := #[.float64Bits 0, .float64Bits 1] }

def target := externalImplOfOracle (leafHost source scalarTable)

#guard match target.call request {} with
  | .ok {value := .float64Bits bits, ..} => bits == 0x8000000000000000
  | _ => false

#guard (floatLaneSpec request.name request.args.toList).isNone

end FloatHostArity

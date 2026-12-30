import FirTalos.ExportRoutingRefinementRoute
import FirTalos.HostedExecution
import Fir.Compiler.Coverage
import Batteries.Tactic.OpenPrivate

/-!
# Closure tables of two compilations

Two compilations of the same program can differ in the requested exports.
Both tables used to encode closures are independent of those requests.
-/

set_option autoImplicit false

open Lean Fir.Wasm Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete.SpecHeap
open private hostedCompile_lower_and_route from FirTalos.HostedBackend

namespace FirTalos

end FirTalos

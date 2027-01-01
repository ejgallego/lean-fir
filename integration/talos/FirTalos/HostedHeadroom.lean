module

public import FirTalos.ExportRoutingRefinementRoute
public import FirTalos.HostedExecution
public import Fir.Compiler.Coverage
public import Batteries.Tactic.OpenPrivate
import all FirTalos.HostedBackend

/-!
# Closure tables of two compilations

Two compilations of the same program can differ in the requested exports.
Both tables used to encode closures are independent of those requests.
-/

@[expose] public section

set_option autoImplicit false

open Lean Fir.Wasm Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete.SpecHeap
open private hostedCompile_lower_and_route from FirTalos.HostedBackend

namespace FirTalos

end FirTalos

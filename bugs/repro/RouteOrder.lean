import FirTalos.HostedCacheAllocCheck

/-! Export the allocator from the existing cold / warm cache regression.
Routing changes first use while retaining the indexed runtime imports. -/

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit
open FirTalos.HostedSteps.AllocatingExample
open private m from FirTalos.HostedCacheAllocCheck

namespace RouteOrder

private def supported (entry : Name) : Bool :=
  supportedProgram m.program && decide ([entry] : List Name).Nodup &&
    m.program.decls.any (fun d => d.name == entry && match d.value with
      | .code _ => true
      | _ => false)

private def label : RuntimeOp → Name
  | .cacheSet name _ => name
  | .allocCtor info _ _ => info.name
  | _ => .anonymous

private def check : Bool := Id.run do
  let .ok pre := lowerWithTailCalls m.program | return false
  let .ok () := validateModule pre | return false
  let .ok post := CachedExport.route pre #[`nested] | return false
  let .ok () := validateModule post | return false
  return pre.imports == post.imports && pre.runtimeOperations == post.runtimeOperations &&
    pre.runtimeOperations.map label == #[`Leaf, `Root, `nested] &&
    (collectRuntimeOps post.functions).map label == #[`nested, `Leaf, `Root]

#guard Spec.checkModule .bits32 m
#guard (Spec.checkTier1Ownership .bits32 m `nested).isOk
#guard (Spec.checkTier1Ownership .bits32 m `caller).isOk
#guard supported `nested && supported `caller
#guard check
#guard (FirTalos.hostedBackend.compile m.program #[`nested]).isOk
#guard (FirTalos.hostedBackend.compile m.program #[`caller]).isOk
-- The binary linker collects the runtime operations again.
#guard (compileBinaryArtifact m.program #[`nested]).isOk
#guard (compileBinaryArtifact m.program #[`caller]).isOk

end RouteOrder

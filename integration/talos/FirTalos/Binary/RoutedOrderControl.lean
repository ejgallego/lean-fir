import FirTalos.Binary.ConstantsControl

/-!
# Declaration order regression for cached exports

This `program-instance` is a `retain-control` regression. Putting the three
constants before their callers used to make the hosted compiler reject
the same export request that the binary compiler accepted.
-/

namespace FirTalos.Binary.ConstantsControl

open Lean Fir.LeanIR Fir.Wasm Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel
open private objConst scalarConst deadConst unused entry groundAnswer from FirTalos.Binary.ConstantsControl

private def reordered : ImpureProgram :=
  { decls := #[objConst, scalarConst, deadConst, unused, entry, groundAnswer] }

#guard entries.all fun e =>
  (Spec.checkTier1Ownership .bits32 (Spec.Module.ofProgram reordered mod.metaOf) e).isOk

-- The change in first use must actually occur. Both backends still
-- compile all four exports and retain their lookup results.
private def orderCheck : Bool := Id.run do
  let .ok b := typedBinaryBackend.compile reordered entries | return false
  let .ok h := FirTalos.hostedBackend.compile reordered entries | return false
  return h.symbolic.functions.size == b.source.functions.size + 2 &&
    collectRuntimeOps h.symbolic.functions != b.source.runtimeOperations &&
    h.symbolic.runtimeOperations == b.source.runtimeOperations &&
    h.symbolic.imports == b.source.imports &&
    entries.all fun e =>
      (FirTalos.hostedBackend.lookupExport h e).isSome &&
      (typedBinaryBackend.lookupExport b e).isSome

#guard orderCheck

end FirTalos.Binary.ConstantsControl

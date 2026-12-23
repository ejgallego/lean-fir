import Fir.LeanIR.Arch
import Fir.Compiler.Target
import Fir.Compiler.TargetProbes
import Fir.Wasm.ValidateLaws
import FirTalos.Binary
import FirTalos.Counterexamples.AddressSpaceZero

/-!
Smoke and axiom-sanity check for the promoted FIR v2 contract, 12-way type
classifier, Wasm binary round-trip, and permanent negative probes.
-/

#check @Fir.LeanIR.WordSize.decodeSmallIntPayload_encodeSmallIntPayload
#check @Fir.Wasm.abiKind?_eq_impureType_ofExpr?
#check @Fir.Compiler.Behavior.Refines.refl
#check @Fir.Compiler.Behavior.Refines.trans
#check @Fir.Compiler.artifactRefines_of_forward_oracle
#check @Fir.Compiler.TargetProbes.no_silent_refines_reactive
#check @Fir.Compiler.TargetProbes.no_unwitnessed_oom
#check @Fir.Compiler.TargetProbes.no_stuck_target
#check @Fir.Compiler.TargetProbes.no_dropped_before_wrong
#check @Fir.Compiler.TargetProbes.no_hidden_bad_start
#check @Fir.Compiler.TargetProbes.headroom_ignores_unrelated_start
#check @FirTalos.Binary.Transport.terminatesWith_of_decodedCoreModule
#check @FirTalos.Counterexamples.AddressSpaceZero.impossible_at_entry

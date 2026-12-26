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
#check @FirTalos.Binary.BinaryModel.binaryModel
#check @FirTalos.Binary.BinaryModel.bytesOnly_binaryRuns
#check @FirTalos.Binary.BinaryModel.binary_selfContained
#check @FirTalos.Binary.CoreHelperStays.compiled_core_ships
#check @FirTalos.Linking.binaryMeetsContract_regular_or_ground_placed
#check @FirTalos.Linking.binaryMeetsContract_regular_placed
#check @FirTalos.Linking.binary_regular_placed_front
#check @FirTalos.HostedSteps.validated_route_of_binary
#check @FirTalos.Linking.binaryMeetsContract_constants_compiled
#check @FirTalos.Linking.binaryMeetsContract_constants_or_targetError
#check @FirTalos.Linking.binaryMeetsContract_constants_words
#check @FirTalos.Linking.binaryMeetsContract_words_of_imports
#check @FirTalos.Linking.binaryMeetsContract_words_of_bounds
#check @FirTalos.Linking.binaryMeetsContract_constants_words_via
#check @FirTalos.Binary.ExternalOracleBridge.live_of_return
#check @FirTalos.Counterexamples.AddressSpaceZero.impossible_at_entry

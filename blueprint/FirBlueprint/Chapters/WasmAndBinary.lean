import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.ExecutionAndContract
import Fir.Wasm.Lower
import Fir.Wasm.ValidateLaws
import FirTalos.ValidateLaws
import FirTalos.Binary
import FirTalos.Resident.LinkFacts
import FirTalos.Correctness.StructuredWasmLift
import FirTalos.Correctness.StructuredWasmHalt
import FirTalos.Correctness.StructuredWasmCall
import FirTalos.ConcreteRootResult

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Wasm32 lowering, structured Talos and binary round-trip" =>
%%%
tag := "target-refinement"
%%%

This chapter gathers the verified Wasm32 lowering, symbolic validation,
structured Talos execution, byte-level binary round-trip, and resident-linker
library theorems already promoted out of legacy sprawl into `Fir/Wasm/` and
`integration/talos/FirTalos/`.

# Total lowering and symbolic validator laws

:::definition "wasm-total-lower" (parent := "wasm32") (owner := "wasm32") (lean := "Fir.Wasm.fvarUsesOnlyInFalseGuard, Fir.Wasm.fvarUsesOnlyInFalseGuardAlts, Fir.Wasm.fvarUsesOnlyInFalseGuardAlt, Fir.Wasm.collectRuntimeOpsFrom, Fir.Wasm.lowerSupported")
`Fir/Wasm/Lower.lean` contains zero `partial def`s: the reset-join guard
checker (`fvarUsesOnlyInFalseGuard`) and runtime-operation collector
(`collectRuntimeOpsFrom`) are structurally terminating and directly inspectable
by kernel proofs.
:::

:::theorem "wasm-validator-laws" (parent := "wasm32") (owner := "wasm32") (lean := "Fir.Wasm.symbolicValidatorLocalGet, Fir.Wasm.symbolicValidatorLocalSet, Fir.Wasm.symbolicValidatorCall, Fir.Wasm.symbolicValidatorReturn, Fir.Wasm.symbolicValidatorLabelFreeInstructions, Fir.Wasm.foldLocalIndex_uniform, Fir.Wasm.foldRuntimeIndex, Fir.Wasm.runtimeImportKeys_nodup")
Direct kernel equations for straight-line symbolic validation (`localGet`,
`localSet`, `call`, `ret`, label-freeness) together with uniform local-index,
runtime-operation index, and import-key uniqueness laws.
:::

:::theorem "wasm-private-validator-laws" (parent := "wasm32") (owner := "wasm32") (lean := "FirTalos.ValidateLaws.firstDuplicateIndexed_eq_none_of_nodup, FirTalos.ValidateLaws.firstDuplicateFVarIds_eq_none_of_nodup, FirTalos.ValidateLaws.runtimeDeclFold")
Structural `Nodup` bypass for `HashSet`-backed duplicate checks in
`validateModule` (eliminating `cbv` / `whnf` blowups in `Function*Example` and
downstream lowering proofs) and runtime-import preservation over declaration
call indices.
:::

# Structured Talos execution and frame lifting

:::definition "structured-target-state" (parent := "wasm32") (owner := "wasm32") (lean := "FirTalos.Correctness.StructuredWasmControl, FirTalos.Correctness.StructuredWasmFrame, FirTalos.Correctness.StructuredWasmState, FirTalos.Correctness.FinitePath")
Structured Talos Wasm machine state (store, control, and label/loop/call frame
stack) and exact-length `FinitePath` transition derivations.
:::

:::theorem "structured-wasm-frame-lift" (parent := "wasm32") (owner := "wasm32") (lean := "FirTalos.Correctness.structuredWasmStep_no_successor_of_halted, FirTalos.Correctness.finitePath_structuredWasmStep_append_frames")
Any non-halting `FinitePath` of `StructuredWasmStep` transitions lifts cleanly
by appending arbitrary outer caller frames `extra` to both endpoint states,
with no frame-preservation side-condition on the path.
:::

:::theorem "structured-wasm-halt-inv" (parent := "wasm32") (owner := "wasm32") (lean := "FirTalos.Correctness.finitePath_running_to_halted_inv")
Exact inversion of the terminal step entering a top-level `.halted` structured
Wasm configuration.
:::

:::theorem "structured-wasm-call-steps" (parent := "wasm32") (owner := "wasm32") (lean := "FirTalos.Correctness.papResume_enterCall_step, FirTalos.Correctness.papResume_leaveCall_localSet_saved_path, FirTalos.Correctness.papResume_returnCall_localSet_saved_path")
Polymorphic small-step structured Wasm lemmas for entering an in-module call,
returning via fallthrough or explicit `ret`, and storing the result into a
caller local while preserving arbitrary outer frame stacks.
:::

# Verified Wasm binary round-trip and resident linking (Tier 3 core)

:::definition "wasm-binary-decoder" (parent := "binary") (owner := "wasm32") (lean := "FirTalos.Binary.WasmBinaryDecoder.decodeU32, FirTalos.Binary.WasmBinaryDecoder.decodeS32, FirTalos.Binary.WasmBinaryDecoder.decodeS64, FirTalos.Binary.WasmBinaryDecoder.decodeSection, FirTalos.Binary.WasmBinaryDecoder.decodeInstr, FirTalos.Binary.WasmBinaryDecoder.decodeExpr, FirTalos.Binary.WasmBinaryDecoder.decodeWasmModule")
Total WebAssembly core binary decoder preserving Talos types, imports, exports,
memories, globals, code bodies, and active data segments.
:::

:::theorem "wasm-binary-roundtrip" (parent := "binary") (owner := "wasm32") (lean := "FirTalos.Binary.BinaryRoundTrip.decodeU32_production, FirTalos.Binary.BinaryRoundTrip.decodeInstruction_production, FirTalos.Binary.BinaryRoundTrip.decodeFunctionBody_production, FirTalos.Binary.BinaryRoundTrip.decodeModule_production, FirTalos.Binary.BinaryRoundTrip.decodeModule_encodeValidated, FirTalos.Binary.BinaryRoundTrip.decodeModule_encodeValidated_memory")
Byte-level encode/decode round-trip theorems for FIR's Wasm binary encoder
(`encodeValidated`), establishing module and initial-memory agreement between
adapted Talos modules and decoded Wasm bytes.
:::

:::theorem "wasm-closed-binary" (parent := "binary") (owner := "wasm32") (lean := "FirTalos.Binary.BinaryRoundTrip.ClosedBinary.localLookup, FirTalos.Binary.BinaryRoundTrip.ClosedBinary.closedLookups, FirTalos.Binary.BinaryRoundTrip.ClosedBinary.closedFit")
Lookup and instruction-bound certificates for import-free closed Wasm binaries,
discharging `ModuleIndexAgreement` and `ModuleInstructionsFit`.
:::

:::theorem "wasm-binary-transport" (parent := "binary") (owner := "wasm32") (lean := "FirTalos.Binary.Transport.CoreFunctionAgreement, FirTalos.Binary.Transport.CoreModuleAgreement, FirTalos.Binary.Transport.terminatesWith_of_decodedCoreModule")
Direct-call Talos execution transport across type-index annotation and dead
terminal padding, lifting `TerminatesWith` from adapted modules to decoded
binary modules while preserving the complete final store and result.
:::

:::theorem "resident-link-facts" (parent := "binary") (owner := "wasm32") (lean := "FirTalos.Resident.LinkFacts.applySteps_append, FirTalos.Resident.LinkFacts.emptyRefine, FirTalos.Resident.LinkFacts.explore_correct, FirTalos.Resident.LinkFacts.pruneGraph, FirTalos.Resident.LinkFacts.validateRows, FirTalos.Resident.LinkFacts.moduleValidOfRows")
Core resident-linker reachability, dead-code pruning, call-graph exploration,
and row-wise symbolic module validation theorems.
:::

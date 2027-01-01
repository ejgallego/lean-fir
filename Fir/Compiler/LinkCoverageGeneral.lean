import Fir.Compiler.LinkCoverage.General
import Fir.Compiler.LinkCoverage.ClosureLimitLink
import Fir.Compiler.LinkCoverage.MetadataGuard
import Fir.Compiler.LinkCoverage.NatLimitLink
import Fir.Compiler.LinkCoverage.SourceWidths
import Fir.Compiler.LinkCoverage.StringLimitLink
import Fir.Compiler.LinkCoverage.TableLimitLink

/-!
# Stage 4 General Coverage (`Fir/Compiler/LinkCoverageGeneral.lean`)

Umbrella module re-exporting the modular Stage 4 general core + closures linker
and binary-artifact coverage proofs under `Fir/Compiler/LinkCoverage/`:

- `Fir.Compiler.LinkCoverage.Validation`: Parts 1–3 (`ci_*` toolkit, general
  dead-code pruning with initializers/globals, general panic-report finalization).
- `Fir.Compiler.LinkCoverage.Planning`: Part 4 (`specializeCheckedDecrements`,
  call-site rewrites, persistent probe planning).
- `Fir.Compiler.LinkCoverage.Helpers`: Parts 5.1–5.2c (global-remapping
  validation toolkit and individual core resident-helper validation lemmas).
- `Fir.Compiler.LinkCoverage.Batch1`: Parts 5.3a–5.3c (`CoreLinkableModule`,
  family partition, and Plan 1 `plan1_ok_of_core_linkable`).
- `Fir.Compiler.LinkCoverage.Batch2`: Part 5.4 (Phase B `.cacheSets`, Phase C
  `plan2Batch`, and Phase D `linkModule_and_finalize_ok_of_core`).
- `Fir.Compiler.LinkCoverage.General`: Part 5.5 (`StrictCacheGlobalsBacked`
  bridge, flagship `link_ok_of_general_core_accepted` /
  `compileBinaryArtifact_ok_of_general_core_accepted`, and positive witness
  `generalCoreWitness_compiles`).
-/

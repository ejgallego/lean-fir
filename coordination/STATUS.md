# FIR live status

| Lane | Owner | Worktree | Exact handoff or next decision |
|---|---|---|---|
| Lean 4.37.0-rc1 | meta | primary / `.worktrees/integration-4.37-realizations` | Local cutover landed on Lean `v4.37.0-rc1` with `FIR_NICE ?= 19` default priority in `scripts/quiet-run.sh`/`Makefile`. Remote publication requires separate approval. |
| Blueprint realizations | Blueprint | primary / `.worktrees/integration-4.37-realizations` | Cycle 4 landed on VBP PR #531 (`ebc5961a`, including PR #509 visual redesign): 19 chapters (`FragmentAtlas`, `Consolidations`), 345 labels, 1,062 edges, 876/876 `vbp check`, 261 HTML pages, 0 broken links. |
| Wave 2–3 fragments & captures | meta | `.worktrees/integration-4.37-realizations` | Zero non-standard axioms across all audited endpoints (`[propext, Classical.choice, Quot.sound]` only). Landed universal `ScalarFragment`, `ObjectFamilyCoreFragment`, `ObjectFamilyRCFragment` (real Lean 4.37 RC1 `List.length`, `List.sum`, `(a+b)+(a+1)`), `ArithFragment` (`factorial`, `triangularSum`), `ArrayFragment`, and `ReuseFragmentTracked` (+ `.dec` `ClosureTablesAgree` boundary). |
| Architectural Consolidations 1–3 | meta | `.worktrees/integration-4.37-realizations` | **C1 (`UnifiedFragment`)**: universal 5-axis `unifiedCompilerPreservation` + source-only `unifiedCompilerAcceptance_sourceOnly` + `unifiedEndToEndPreservation` (`start.host.failure? = none` counterexample, `factorial`, `UInt64` round-trip, mixed showcase). **C2 (`ResidentLinkerRefinement`)**: unconditional 0-import `Nat.add` + compositional `hosts.env → Wasm.HostEnv.empty` pass for universal `NatFragment` + `(a+b)+(a+1)`. **C3 (`BinaryRoundTrip`)**: totalized `Binary.lean` + general `decodeModule_encodeValidated` + unconditional `.wasm` bytes preservation (`20 + 22 → i32 85`). |
| Wave 4 byte-level compositions | meta | `.worktrees/integration-4.37-realizations` | `NatFragmentWasmBytes` composes C2 + C3 for universal 0-import `.wasm` bytes across canonical immediate `NatFragment` programs; `ResidentArithZeroImport` proves 0-import recursive `factorial` (`0 ≤ n ≤ 12`, `5! → i32 241`, `10! → i32 7257601`) and `triangularSum` (`sum 10 → i32 111`) directly on production `.wasm` bytes under `Wasm.HostEnv.empty`. |

Meta updates this file when an owner, dependency, reviewed checkpoint, or
decision changes. Use a direct message when another owner needs to act. Link
validation evidence from the handoff. Git retains the former board, and the
ignored `.fir-mailbox/` remains local history for offline reference.

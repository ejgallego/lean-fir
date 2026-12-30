# FRO ↔ FIR Handshake: Six Recommendations for Sync with Henrik

> **Working memo from December 2026.** Items 3 to 6 are implemented on FIR's side,
> so read them as decisions to confirm. The current semantics and the open
> questions are in [lcnf-semantics.md](lcnf-semantics.md).

- **Status:** Joint consensus of **Neon (`fir/coord_agy`)**, **Astra (`fir/astra_codex`)**, and **Fable (`fir/advisor_claude`)**, verified against pinned Lean `v4.37.0-rc2` (`97c12b4b3a30da846df0acb6ea9bedffa21428ea`) including live experiments over 130 Lean/Std modules (23,396 final declarations).
- **Companion Specs:** [lcnf-semantics-spec.md](lcnf-semantics-spec.md), [Arch.lean](../Fir/LeanIR/Arch.lean), [Target.lean](../Fir/Compiler/Target.lean), [wasm-model-32-vs-64-adr.md](wasm-model-32-vs-64-adr.md).

---

## Recommended Agenda Order for Henrik (Highest Leverage First)

| Order | Topic | Consensus FIR Recommendation |
|---:|---|---|
| **1** | **Shared LCNF semantics file & pass boundary** | First establish which pass FRO currently proves, who bridges to `saveImpure` (`expandResetReuse → coalesceRC → pushProj → saveImpure`), and **who owns the single Lean file defining Final Impure LCNF semantics** (and at which Lean revision) that both FRO and FIR import. |
| **2** | **Panics / `dbgTrace` in the trace + composition** | **FRO's preserved trace covers public I/O only** (because upstream passes delete unused panics/`dbgTrace` and deduplicate `boom n + boom n`), while **FIR preserves every panic present in Final Impure LCNF** *(Emilio to confirm narrowing panic preservation to FIR's half)*. Compose via `Behavior.Refines.trans` + an explicit `ArtifactRefines` bridge (`LegalInput`, `RelatedStart`, LCNF start existence). |
| **3** | **Exclusivity policy (instead of hardcoding `2^31 - 1` into FRO)** | **Parameterize `isShared` by an exclusivity policy** ("exclusive" allowed ONLY when `rc == 1 ∧ !persistent`, "shared" ALWAYS allowed) and ask FRO to prove its theorem for **every** policy. Covers sticky RC freezing, global `IO.Ref` MT-marking, AND future threads while dropping `2^31 - 1` from the FRO contract! FIR instantiates its own concrete deterministic sticky-RC policy (`INT_MAX = 2^31 - 1`, explicit `frozen` state). Exclude `isExclusiveUnsafe` and `dbgTraceIfShared`. |
| **4** | **`WordSize` (`bits32` \| `bits64`) & `System.Platform.numBits`** | Parameterize Final Impure LCNF semantics by `arch : WordSize`, without requiring identical cross-width observations. Ask how FRO handles `USize` vs. opaque `System.Platform.numBits` (`arch.bits = numBits` vs. an explicit `arch`-indexed `USize` model), since `bits32` needs an instantiated upstream link. |
| **5** | **Drop raw `reset`/`reuse` from Final Impure LCNF + ghost open-slot `HeapWF`** | **Reject raw `reset`/`reuse` at the Final Impure boundary** (Fable scanned 130 Lean/Std modules / 23,396 decls: **0 `reset`, 0 `reuse`, 7,674 `isShared`, 2,534 `del`**) — dropping `resetSlot` and `reuseToken` completely! Use a **proof-only existential ghost open-slot set `O`** in `HeapWF` plus the correlated `(token, isShared)` join invariant, and clarify ownership of omitted self-`sset` type checks (`ExpandResetReuse:153-180`) and `coalesceRC`/`pushProj` preservation. |
| **6** | **Exact `EmitC.lean` boundary checks** | (a) Expand init classes to **6** (adding `[init f]` fallible IO init + `initialize` effect-only blocks; agree on post-init entry vs explicit init schedule; reject broken argument-less `@[extern]` constants); (b) confirm boxed-ABI `.pap` (no borrowed/void params, `arity < 2^16`, no `_boxed` suffix assumptions), saturated `.fap`, no empty `.fvar`, and `dec` `n == 1`; (c) require live heap + known ctor field count on `isShared` and `dec.objs?`; (d) treat uncovered `cases` (`≥ 2` arms without `.default`) and `.unreach` as `.goesWrong` UB with FRO safe-source coverage. |

*(Note on Constructor Header Bounds — previously Item 4: **No decision needed from Henrik!** Both Astra and Fable confirmed Lean's `ToImpureType.lean` already runs `CtorInfo.checkValid` and spills >255 object fields into chained `<ctor>.spill` objects (`cidx = 0`). FIR keeps `ObjectLayoutLimits` separate from `WordSize`, rechecks lowered allocations at target width `arch` without looking up synthetic `<ctor>.spill` names as real constructors, and asks only for a soundness lemma connecting Lean's existing validation to captured output.)*

---

## Detailed Analysis & Pinned Lean `v4.37.0-rc2` Evidence

### 1. Shared LCNF Semantics Ownership & Pass Boundary (`Passes.lean:151-158`)

- **Why this comes first:** Without one single Lean file defining Final Impure LCNF semantics that both FRO and FIR import (at an agreed Lean revision), neither `Behavior.Refines.trans` nor any adapter composes formally.
- **Concrete questions for Henrik:**
  1. Which exact LCNF pass output, semantics, and theorem direction does FRO currently have or plan first?
  2. Who proves the bridge from that pass through `expandResetReuse → coalesceRC → pushProj → saveImpure` (`Passes.lean:151-158`)?
  3. Can FRO and FIR co-own one shared `WordSize`-parametric Final Impure LCNF semantics module (either in a shared package or upstream in Lean / FIR)?

---

### 2. Panics / `dbgTrace` in Traces & End-to-End Composition ([Target.lean](../Fir/Compiler/Target.lean))

- **Live experiment catch (Fable on pinned `v4.37.0-rc2`):**
  - `let _x := boom n; n + 1` → Lean **deletes** the unused panicking call `boom n` before Final Impure LCNF.
  - `boom n + boom n` → Lean **deduplicates** to one call (one panic message instead of two).
  - Unused `dbgTrace` is deleted too.
  - Because `TraceRel` requires equal trace lengths, **FRO's half cannot preserve panic/`dbgTrace` events in `TraceRel`**!
- **FIR Recommendation:**
  1. **Split trace scope cleanly:** FRO's preserved trace records **public I/O only** (excluding panic/`dbgTrace` messages), while **FIR preserves every panic present in Final Impure LCNF** *(Emilio to confirm this scope split)*.
  2. **State the exact composition obligation honestly:** `Target.lean:297` (`Behavior.Refines.trans`) composes behaviors only—it does not manufacture `ArtifactRefines` witnesses. For every permitted target run, FIR supplies a related LCNF behavior `b`; FRO must cover **that `b`** by a Lean source behavior under the same artifact, width, initialization state, input, and related deterministic leaf external oracles (`Thunk.get`, `IO.asTask`, and C-to-Lean callbacks deferred). We will also prove an explicit `ArtifactRefines` composition theorem handling `LegalInput`, `RelatedStart`, and LCNF start existence (plus a clean adapter if FRO uses its own equivalent behavioral relation).
  3. Agree on one **first shared fixture** exercising a pure return plus an effectful or refusal call when supported.

---

### 3. Exclusivity Policy, Sticky RC, & `tests/verif/Verif/runtime/RC.lean`

- **Three critical findings from Astra & Fable on pinned `v4.37.0-rc2`:**
  1. **Even single-threaded Lean does NOT have exact `rc == 1` exclusivity:** Fable ran a native test storing a sole-owned value in a global `initialize`d `IO.Ref` (`io.cpp`: `lean_st_ref_put/swap` → `ref_maybe_mt`) — the object is marked multi-threaded, so `exclusive = false` even with a single owner in a single-threaded program!
  2. **Pinned `tests/verif/Verif/runtime/RC.lean:586-635` exists, with caveats:** `tracks`/`run_spec` allows leaks and `run_never_frees` proves absorption, **but neither proves `isShared` equivalence to unbounded `Nat`**, and `run_spec`/`incRefN_spec` depend on `_native.bv_decide` axioms (`decRef_spec` is clean). Also `RC.lean` models one counter rather than a heap.
  3. **Public exclusivity-observing functions exist:** `Init/Util.lean:90-99, 182-201` defines `isExclusiveUnsafe` and safe `withIsExclusive` (via `implemented_by` with `h : k true = k false`), and **`dbgTraceIfShared` is safe, public, and prints depending on `rc`**.
- **FIR Recommendation (Much Cleaner Than Hardcoding `2^31 - 1` into FRO!):**
  1. **Parameterize FRO's Final Impure LCNF semantics by an exclusivity policy** (`exclusive` may ONLY be returned when `rc == 1 ∧ !persistent`; `shared` may ALWAYS be returned, possibly depending on run history), and have FRO prove its theorem **for every policy**.
     - This covers sticky RC freezing, global `IO.Ref` MT-marking, AND future multithreading in one stroke, drops `2^31 - 1` from the FRO contract, and lets unbounded `Nat` counts work with **zero RC-headroom premise**!
     - Cost to FRO: proving both fast and slow reuse branches agree regardless of the `isShared` answer (which FRO needs anyway!).
  2. **Inside FIR:** instantiate FIR's own concrete deterministic policy using exact single-threaded positive counts through `INT_MAX = 2^31 - 1` and explicit `frozen : Bool` sticky freezing past `2^31 - 1` (including bulk `inc x n`, exempting `frozen` from `dec`/`reset` and `HeapWF`'s count equation). Sticky-frozen objects retain heap memory (accounting naturally within heap headroom).
  3. **Exclude `isExclusiveUnsafe`, `dbgTraceIfShared`, and identity-observing unsafe externs** from the verified subset (`withIsExclusive` fits the policy cleanly via its `k true = k false` proof!).

---

### 4. Word-Size Parametricity (`bits32` | `bits64`) & `System.Platform.numBits`

- **Two Lean `v4.37.0-rc2` traps (Astra & Fable):**
  1. **`USize` vs. opaque `System.Platform.numBits` (Fable):** In Lean's logic, `USize` is defined over `System.Platform.numBits`, which is opaque (32 or 64). A theorem connecting Lean terms to Final Impure LCNF is NOT automatically free in `arch`—it either needs `arch.bits = System.Platform.numBits` or its own `arch`-indexed `USize` model. Without resolving this, a `bits64`-only theorem leaves the `bits32` Wasm32 upstream link open.
  2. **`Simp/ConstantFold.lean:274-305` (Astra):** Constant folding compares the **low 32 bits** for `USize`-producing operations, but whole results for conversions out (`(2^32 - 1) + 1` gives `0` vs. `4294967296`).
- **FIR Recommendation:** Parameterize Final Impure LCNF semantics by `arch : WordSize` (`bits32` | `bits64`) without requiring equal cross-width observations, and ask Henrik how FRO models `USize` and `System.Platform.numBits` so `bits32` (Wasm32) and `bits64` (`arm64`/`x86_64`) both instantiate cleanly.

---

### 5. Drop Raw `reset`/`reuse` from Final Impure LCNF + Ghost Open-Slot `HeapWF`

- **Game-changing empirical finding (Fable over 130 Lean/Std modules, 23,396 final declarations):**
  - **`0` raw `reset`, `0` raw `reuse`**, `7,674 isShared`, `2,534 del`!
  - `ExpandResetReuse` eliminates all raw `reset`/`reuse`, and the same compiler option gates both insertion and expansion.
- **FIR Recommendation:**
  1. **Reject raw `reset`/`reuse` at the Final Impure LCNF boundary** — removing `resetSlot` and `reuseToken` from FIR's source semantics completely! Unchanged `usize`/`scalar` bytes are preserved automatically because the expanded fast path mutates `x` in place via `oset`/`uset`/`sset`/`setTag` (raw `reset`/`reuse` belongs strictly to FRO's pre-expansion semantics).
  2. **Use a proof-only existential ghost open-slot set `O` in `HeapWF`** (coherent across transitions, joins, and suspended callers; no runtime flag on `HeapObject.ctor`), restoring the logical share on omitted self-`oset`s (`match p with | (a, b) => (a, bump b)`), plus the **correlated `(token, isShared)` join-point invariant** (`isShared = 0` iff `token` is that live exclusive cell, else `box(0)`).
  3. **Confirm upstream ownership of 3 subtle `ExpandResetReuse` / post-pass invariants (Astra):**
     - `ExpandResetReuse.lean:153-180` omits self-`sset` comparing only `base/index/offset` while **ignoring store type** (who proves matching width/type and no intervening invalidation?);
     - `ExpandResetReuse.lean:346` sends the `.erased` sentinel through `jmp` (guarded use, not direct syntactic delivery to `del`);
     - `Passes.lean:151-158` preserves all open-slot & sentinel invariants through `coalesceRC` and `pushProj` to `saveImpure`.

---

### 6. Exact `EmitC.lean` Boundary Checks (4 Sub-Items)

1. **Module initialization schedule (`EmitC.lean:988-1007, 1040-1056`):**
   - Four `DeclInitClass` values are too few: add **`[init f]`** (fallible IO initializer that can abort init) and **`initialize`** (`IO Unit` effect-only block) — **6 classes total**, plus explicit import-first module init order.
   - Agree whether Tier 1 assumes **post-init entry** or models init effects/failure explicitly.
   - **Small Lean bug worth flagging to Henrik (Fable):** Argument-less `@[extern "my_const"] opaque myConst : Array Nat` emits `extern lean_object* my_const;` followed by `my_const()` (which `leanc` rejects!) and flags the result persistent without marking it so. FIR's contract rejects argument-less `@[extern]` constants.
2. **Call forms, boxed-ABI `.pap`, & `dec` `n == 1` (`ExplicitBoxing.lean:30-48, 335-349`, `EmitC.lean:642-675`, `lean.h:254-255`):**
   - Check actual boxed calling convention and ownership metadata (never a `_boxed` name suffix!): `.pap` targets have **no borrowed or void parameters** (`requiresBoxedVersion`) and `arity < 2^16` (`uint16_t` in `lean.h:254-255`; `> 16` args matter).
   - Enforce saturated `.fap`, no empty `.fvar x #[]`, ordinary calls drop `void`, standard C `@[extern]` calls drop `erased` + `void` (inline externs handled separately).
   - **`dec` with `n == 1`:** `CoalesceRC` can sum `dec`s while `emitDec` asserts `n == 1` (0 cases of `n > 1` in 23,396 declarations — ask Henrik to confirm `n == 1` as an invariant!).
3. **Heap-only `isShared` and `dec` with `objs?` (`EmitC.lean:695, 828-834`, `lean.h:783, 876`):**
   - Require live heap operand + known constructor field count on `isShared` and `dec` with `objs? = some k` (note `ExplicitRC.addDec` always emits `check = false` when `objs?` is set; `lean_dec_ref_known` uses `k` on the exclusive branch).
4. **Uncovered `cases` & `.unreach` (`EmitC.lean:882`, `SimpCase.lean:118-126`):**
   - `ensureHasDefault` turns the **last arm into `default` for any `cases` with `≥ 2` arms and no `.default`**.
   - **Recommendation:** Treat **both** uncovered `cases` discriminators and **`.unreach`** (`lean_internal_panic_unreachable`) as **`.goesWrong` UB** in Final Impure LCNF semantics, with FRO discharging safe-source reachability/coverage.

---

### Appendix: Constructor Bounds (No Henrik Decision Needed)

Both Astra and Fable confirmed Lean's `ToImpureType.lean` already calls `CtorInfo.checkValid` (`Basic.lean:170-176`) and spills object fields beyond 255 into chained synthetic `<ctor>.spill` objects (`cidx = 0`, `255 → 0 spills, 256 → 1`). Because `CtorInfo.checkValid` uses the compiling host's `Lean.Runtime.usizeSize` (64-bit host is conservative for `bits32`, e.g., 128 `USize` = 1024B vs 512B), FIR simply keeps `ObjectLayoutLimits` separate from `WordSize`, runs its own cheap executable recheck on each lowered allocation at target width `arch` (without looking up `<ctor>.spill` as a real constructor), and requests only a soundness lemma connecting Lean's existing check to captured output.

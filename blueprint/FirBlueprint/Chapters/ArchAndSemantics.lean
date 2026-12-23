import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Metadata
import Fir.LeanIR.Arch
import Fir.LeanIR.Phase
import Fir.LeanIR.Runtime
import Fir.LeanIR.Interpreter
import Fir.Wasm.ValidateLaws

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Word-size foundations and source machine" =>
%%%
tag := "arch-and-semantics"
%%%

This chapter establishes the target-independent Final Impure LCNF type surface,
word-size parameterization, object-header limits, and operational machine state
shared by Pure Wasm32 (`arch = .bits32`) and future 64-bit native targets
(`arch = .bits64`, `arm64` and `x86_64`).

# Target word-size parameters and object-header profiles

:::definition "word-size-arch" (parent := "foundations") (owner := "semantics") (lean := "Fir.LeanIR.WordSize, Fir.LeanIR.WordSize.bits, Fir.LeanIR.WordSize.wordBytes, Fir.LeanIR.WordSize.maxTaggedPayload, Fir.LeanIR.WordSize.smallIntMin, Fir.LeanIR.WordSize.smallIntMax, Fir.LeanIR.Endianness")
`WordSize` isolates all architecture-dependent value boundaries (`bits32` vs
`bits64`): pointer and `USize` width (`32` vs `64`), slot bytes (`4` vs `8`),
`maxTaggedPayload` (`2^31 - 1` vs `2^63 - 1`), and signed immediate `Int`
ranges (`[-2^30, 2^30 - 1]` vs `[-2^31, 2^31 - 1]`). `Endianness` records
scalar byte ordering (little-endian for `sproj`/`sset`).
:::

:::theorem "small-int-payload-roundtrip" (parent := "foundations") (owner := "semantics") (lean := "Fir.LeanIR.WordSize.encodeSmallIntPayload, Fir.LeanIR.WordSize.decodeSmallIntPayload, Fir.LeanIR.WordSize.encodeSmallIntPayload_le_maxTaggedPayload, Fir.LeanIR.WordSize.decodeSmallIntPayload_encodeSmallIntPayload")
For every `arch : WordSize` and signed integer `v`, the canonical tagged payload
fits within `arch.maxTaggedPayload` (`-1` maps to `2^31 - 1` on `bits32` and
`2^32 - 1` on `bits64`), and whenever `arch.isSmallInt v = true`,
`decodeSmallIntPayload` is an exact left inverse of `encodeSmallIntPayload`.
:::

:::definition "object-layout-limits" (parent := "foundations") (owner := "semantics") (lean := "Fir.LeanIR.RcOverflowPolicy, Fir.LeanIR.ObjectLayoutLimits, Fir.LeanIR.ObjectLayoutLimits.leanC")
`ObjectLayoutLimits` separates object-header and RC-overflow limits from
`WordSize` so FRO's word-size-parametric semantics is not coupled to C-header
constants. `ObjectLayoutLimits.leanC` matches Lean `v4.37.0-rc2` (`lean.h`):
heap constructor tags `0..243`, object fields `≤ 255`, scalar area `≤ 1023`
bytes, and single-threaded sticky RC freezing past `INT_MAX = 2^31 - 1`.
:::

:::definition "scalar-boxing-policy" (parent := "foundations") (owner := "semantics") (lean := "Fir.LeanIR.ScalarType, Fir.LeanIR.ScalarType.byteWidth, Fir.LeanIR.ScalarType.boxIsTagged")
`ScalarType` enumerates the seven finite unboxed scalar types (`uint8`, `uint16`,
`uint32`, `uint64`, `usize`, `float32`, `float`). `boxIsTagged` captures Lean's
exact representation split: `uint8` and `uint16` are always tagged, `uint32` is
tagged on `bits64` and heap-allocated on `bits32`, and `uint64`/`usize`/`float32`/`float`
are always heap-allocated.
:::

:::definition "impure-type-classifier" (parent := "foundations") (owner := "semantics") (lean := "Fir.LeanIR.ImpureType, Fir.LeanIR.ImpureType.ofExpr?, Fir.LeanIR.ImpureType.refines, Fir.LeanIR.ImpureType.isValidCasesDiscr, Fir.LeanIR.ImpureType.ofLiteral, Fir.LeanIR.ImpureType.ofCtor")
`ImpureType.ofExpr?` classifies the exact 12 canonical `LCNF.ImpureType.*`
constants (empty universe lists `[]`, including `lcVoid`), avoiding dynamic
`Expr.eqv` checks in operational semantics. Target-independent predicates
(`refines`, `isValidCasesDiscr`, `ofLiteral`, `ofCtor`) live here rather than
inside Wasm lowering.
:::

:::theorem "impure-type-abi-correspondence" (parent := "foundations") (owner := "semantics") (lean := "Fir.Wasm.impureTypeToAbiKind?, Fir.Wasm.abiKind?_eq_impureType_ofExpr?")
On every expression classified by `ImpureType.ofExpr?` (all 12 canonical
`LCNF.ImpureType.*` constants), `Fir.Wasm.abiKind?` succeeds and agrees with
`impureTypeToAbiKind?`.
:::

:::definition "decl-init-class" (parent := "foundations") (owner := "semantics") (lean := "Fir.LeanIR.DeclInitClass")
Distinguishes Lean's six declaration initialization classes (`simpleGround`,
`closedLazy`, `ioInit`, `initEffect`, `moduleInit`, `regular` per
`EmitC.lean:988-1007, 1040-1056`) so zero arguments alone never conflates lazy
constants with fallible or effectful initializers.
:::

# Final Impure LCNF program and machine state

:::definition "lcnf_phase_program" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.Program, Fir.LeanIR.ImpureProgram, Fir.LeanIR.Program.findDecl?")
A phase-indexed LCNF declaration group (`ImpureProgram := Program .impure`)
supporting declaration lookup by name.
:::

:::definition "lcnf-hygiene-check" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.ImpureHygiene.exprScoped, Fir.LeanIR.ImpureHygiene.declHygienic")
Lexical hygiene and unique-binder checks for Final Impure LCNF declarations.
:::

:::definition "source-runtime-model" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.Impure.Value, Fir.LeanIR.Impure.HeapObject, Fir.LeanIR.Impure.HeapCell, Fir.LeanIR.Impure.RuntimeState, Fir.LeanIR.Impure.RuntimeFault")
Semantic values, heap objects, reference-counted cells, runtime state (heap,
allocation frontier, cached globals, world, and external trace), and runtime
faults for the current executable LCNF interpreter.
:::

:::definition "source-machine-step" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.Impure.MachineState, Fir.LeanIR.Impure.CoreResult, Fir.LeanIR.Impure.coreStep, Fir.LeanIR.Impure.executeStep, Fir.LeanIR.Impure.run")
Small-step machine configurations (program, control, local environment, join
points, saved continuation frames, and runtime), single-step inspection
`coreStep`, external-aware `executeStep`, and fuel-bounded runner `run`.
:::

:::theorem "source-step-preserves-program" (parent := "semantics") (owner := "semantics") (lean := "Fir.LeanIR.Impure.CoreResult.PreservesProgram, Fir.LeanIR.Impure.coreStep_preserves_program")
Every `coreStep` transition preserves the active `ImpureProgram` across internal
steps and external-call suspension states.
:::

# Open FIR v2 semantics upgrades (Track A)

:::definition "v2-parametric-runtime" (parent := "frontier") (owner := "semantics") (uses := "word-size-arch, object-layout-limits, scalar-boxing-policy, impure-type-classifier, decl-init-class")
*Open obligation (Track A):* Migrate `Fir/LeanIR/Runtime/` and `Interpreter.lean`
to the revised `WordSize`-parametric operational rules in
`docs/lcnf-semantics-spec.md`: word-slot `sproj`/`sset` over byte-addressed
scalar areas, typed `box`/`unbox`, lexical non-recursive `jp`/`jmp`, preserved
`usize`/`scalar` bytes on successful `reuse` with `oldTag == info.cidx` when
`updateHeader = false`, heap-only `isShared`, `dec` with `objs?` requiring a
live constructor, and explicit `moduleInit` ordering.
:::

:::definition "v2-ghost-open-slot-heapwf" (parent := "frontier") (owner := "semantics") (uses := "v2-parametric-runtime")
*Open obligation (Track A):* Formalize `HeapWF arch rt` using an *existential
ghost set `O` of open `(loc, fieldIdx)` slots* (handling both
`ExpandResetReuse.mkFastPath` early drops and omitted self-`oset` on unchanged
fields without runtime flags on `HeapObject.ctor`), owned vs. borrowed root
accounting, heap acyclicity, and CakeML `closLang`-style local boxed-ABI closure
invariants.
:::

:::definition "v2-sticky-rc-semantics" (parent := "frontier") (owner := "semantics") (uses := "object-layout-limits, v2-ghost-open-slot-heapwf")
*Open obligation (Track A):* Implement single-threaded sticky RC freezing past
`INT_MAX = 2^31 - 1` (distinguishing `frozen` from `persistent`, including bulk
`inc x n` with `rc + n > 2^31 - 1`) identically in source semantics and the
Wasm32 runtime, eliminating 32-bit RC-overflow exhaustion across all targets.
:::

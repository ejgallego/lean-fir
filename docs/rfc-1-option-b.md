# RFC 1 · Option B · Honest binary size refusals

**Approved by Emilio at `beb6124ff`.** “Great, both approved, thanks!”

## Clause 1 · Typed refusals

Keep `Covers` for [`B := typedBinaryBackend`](../integration/talos/FirTalos/Binary/BinaryModel.lean#L56)
with `CompiledDecode.typedExportLookup`. For every `Accepted m entry` with
`B.Supported m.program entries` and `entry ∈ entries`, let `p := m.program`
and `C := B.compile m.program entries`. Require a `CompiledArtifact` for the entry or
a size refusal. Place both types beside `Fir/Wasm/Concrete/Layout.lean`.

```lean
inductive TargetSizeLimit where
  | stringBytes | naturalLimbs | naturalBytes | closureArity | captureCount
  | closureBytes | projectionOffset | targetIndex | descriptorIndex
  | descriptorCount | binaryBytes

inductive BinaryCompileError where
  | tooLarge (k : TargetSizeLimit) (n : Nat)
  | other (message : String)
```

`B.tooLarge e ↔ ∃ k n, e = .tooLarge k n`. Report the untruncated operand.
Require both guarantees.

```
∀ k ≠ .binaryBytes, ∀ n, C = .error (.tooLarge k n) → Exceeds p k n
∀ n, C = .error (.tooLarge .binaryBytes n) ↔
  ∃ bytes, Encoded p entries bytes ∧ n = bytes.size ∧ maxBinaryBytes < n
```

`Exceeds` requires the source witness below and `n` strictly above its
maximum. Write W = 4,294,967,295 and L(v) = `v.log2 / 64 + 1` in Nat.

| Kind | Witness in p or output measure | Maximum |
|---|---|---:|
| `stringBytes` | String literal with n UTF-8 bytes | 2,147,483,647 |
| `naturalLimbs` | Natural literal v with n = L(v) | W |
| `naturalBytes` | Natural literal v with n = 32 + 8 L(v) | W |
| `closureArity` | Declaration with n parameters | W |
| `captureCount` | Proper parameter prefix of length n | W |
| `closureBytes` | Proper prefix of length f with n = 32 + 8f | W |
| `projectionOffset` | Declaration of arity ≥ i + 2 with n = 32 + 8i | W |
| `targetIndex` | n + 1 distinct declarations | W |
| `descriptorIndex` | n + 1 distinct capture candidates | W |
| `descriptorCount` | n distinct capture candidates | W |
| `binaryBytes` | Encoded byte count | `maxBinaryBytes` |

Exact indices and sharing depend on compilation. Count distinct
partial-application sites and (declaration, proper prefix length) pairs as
disjoint candidates. The [source bounds](../Fir/Compiler/BinaryDomain.lean#L94)
certify sufficient candidates. The [first failing check](../Fir/Compiler/LinkCoverage/FirstFailure.lean#L234)
identifies the exact operand in the actual plan, including its probes.

`Encoded` requires [this input’s successful lowering, preparation and report
linking](../Fir/Compiler/Contract.lean#L875), memory, no runtime operations,
`operation? = none` for every import and `encode linked = .ok bytes`.
No `Metadata.fits` or lookup. Exactly `maxBinaryBytes` passes the size check.

## Clause 2 · Widen binary support

Adopt [ValidatedBinary](../Fir/Compiler/BinaryDomain.lean#L33) only for B.
Drop `closureFlowSafeProgram`. Keep `validateSupported` via `validated_iff`,
distinct code entries and resident externs. Hosted compilation uses
[`adaptHosted`](../integration/talos/FirTalos/HostedBackend.lean#L661)
without `ResidentLiteral`. Hosted support and coverage stay unchanged.

At `9684124a8`, [`MetadataGuard.covers_validated`](../Fir/Compiler/LinkCoverage/MetadataGuard.lean#L274)
proved guarded coverage conditional on decoding. Captured prettyM (44 declarations)
and lean-zip Level1 (391) validated and compiled despite failing closure flow.
On the 725-case corpus at `9684124a8`, binary support rose from 371 to
410 (+39), and from 322 to 331 (+9) among the 643 accepted cases.
The con-leche demo gained zero entries. Its 50,907-declaration capture
had 22 nonresident externs. Source acceptance is separate. Stop widening
if an admitted input shows a non-size failure, misreported operand or
missing requested export within budget.

## Proof and implementation only

Preserve typed failures at their origin through `ResidentLinker.transform`
and `compileBinaryArtifact`, bypassing `manifest` and `reprStr`. Prove each
refusal iff its check fails first, including planning probes. The
[coverage proof](../Fir/Compiler/LinkCoverage/HonestCoverage.lean) splits on
an actual linker refusal with a source witness. In its absence, each
installer discharges its checks after its predecessors succeed.
[The decoded backend](../integration/talos/FirTalos/Binary/MainTheorem.lean)
uses the closed-module decoder theorem for the successful branch.

[Lean probe](../Fir/Compiler/LinkCoverage/Draft/OptionB.lean) on the three-step
subsequence of the raw lowered module proved the 2³¹-byte string failure.
A synthetic projection at 2³² wins. [Dispatch](../Fir/Wasm/Lower.lean#L2211)
considers all declarations. Accepted tests at arities 5 and 17 projected
index arity − 2 despite `boxedABI = false`. Overflow at arity 536,870,910
is predicted, still unproved.

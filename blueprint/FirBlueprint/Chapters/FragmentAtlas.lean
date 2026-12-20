import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Targets.JoinFragmentPreservation
import FirBlueprint.Targets.ScalarFragmentUniversalPreservation
import FirBlueprint.Targets.ScalarFragmentPreservation
import FirBlueprint.Targets.CapturedCharges
import FirBlueprint.Targets.ArithFragmentPreservation
import FirBlueprint.Targets.ArrayFragmentPreservation
import FirBlueprint.Targets.ReuseFragmentTrackedPreservation

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Which source programs compile and run?" =>
%%%
tag := "fragment-atlas"
%%%

A fragment checker answers a question about a program before execution. A preservation
theorem also relates an invocation, its inputs, its initial heap and the bytes it can
allocate. The distinction matters even for a two-field pair. The compiler can
accept an in-place swap while a shared pair needs space for a second allocation.

# Jumps and scalar representations

:::theorem "join-acceptance" (parent := "compiler") (uses := "wasm-support-check, symbolic-module-validation") (lean := "FirBlueprint.Targets.JoinFragment.joinFragmentCompilerAcceptance") (autoDeps := false)
A canonical join program lowers to a validated module with a Talos adaptation and
resolved hosts. A nested `.jp` introduces a scoped destination and `.jmp` supplies
the operands at a transfer to that destination.
:::

:::theorem "join-preservation" (parent := "execution") (uses := "core-fragment-all-object-fields, concrete-export-termination") (lean := "FirBlueprint.Targets.JoinFragment.joinFragmentUniversalPreservation, FirBlueprint.Targets.JoinFragment.Examples.optionJoinAddOnePreservation") (autoDeps := false)
For a successful, budgeted execution on related object inputs, the export preserves
the return across nested joins. The option example reaches a join from either case arm.
:::

:::proof "join-preservation" (uses := "join-acceptance")
The execution derivation distinguishes a returned value from a jump with operands.
An inner join passes an outward transfer on to the enclosing destination.
:::

:::theorem "scalar-acceptance" (parent := "compiler") (uses := "abi-kinds-and-carriers, symbolic-module-validation") (lean := "FirBlueprint.Targets.ScalarFragment.wellTypedScalarCompilerAcceptance") (autoDeps := false)
The well-typed scalar judgment checks operand representations, calls and return
kinds. It supplies successful lowering, validation, adaptation and host resolution.
:::

:::theorem "scalar-preservation" (parent := "execution") (uses := "core-fragment-all-object-fields, return-post") (lean := "FirBlueprint.Targets.ScalarFragment.wellTypedScalarUniversalPreservation") (autoDeps := false)
Related mixed-ABI arguments, compatible reached unboxes, a clear failure channel
and enough address space for the charged trace suffice to return the source
result at its declared ABI.
:::

:::proof "scalar-preservation" (uses := "scalar-acceptance")
The proof follows each charged step with its local representation and keeps the
remaining allocation budget through calls and returns.
:::

:::theorem "scalar-word-and-branch" (parent := "execution") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.ScalarFragment.Examples.uint64BoxRoundTripUniversalPreservation, FirBlueprint.Targets.ScalarFragment.Examples.boolScalarBranchUniversalPreservation") (autoDeps := false)
Boxing and unboxing preserves every bit of a UInt64. A Bool discriminator selects
an i64 result, 73 for true and 41 for false.
:::

:::proof "scalar-word-and-branch" (uses := "scalar-preservation")
Instantiate the argument relation at the word and Bool inputs and charge the
box allocation on the round trip.
:::

:::theorem "scalar-representation-limits" (parent := "execution") (uses := "abi-kinds-and-carriers, return-post") (lean := "FirBlueprint.Targets.ScalarFragment.Counterexample.wideScalarCasesRejected, FirBlueprint.Targets.ScalarFragment.Counterexample.annotatedScalarProgramsNeedRepresentationChecks, FirBlueprint.Targets.ScalarFragment.Counterexample.objectFieldTypingDoesNotSuffice") (autoDeps := false)
Three failures identify separate checks. Direct UInt32 and UInt64 case discriminators
fail the support test. A boxed UInt8 has a tagged representation, so projecting a
field from it fails lowering despite its object annotation. A heap box containing
UInt64 41 can unbox successfully at a UInt8 annotation, leaving no result satisfying
the declared return relation even with well-formed object fields and sufficient space.
:::

# From captured constructors to recursive lists

:::theorem "object-family-core" (parent := "execution") (uses := "core-fragment-all-object-fields, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.ObjectFamilyCoreFragment.objectFamilyCoreCompilerAcceptance, FirBlueprint.Targets.ObjectFamilyCoreFragment.objectFamilyCoreUniversalPreservation") (autoDeps := false)
The object-family checker follows the representations of `tobj`, `obj` and
`tagged` values across constructors, projections, cases and calls. Its checked
programs compile, and the export preserves successful charged executions on related inputs.
:::

:::proof "object-family-core"
For each checked declaration, recover its parameter and local rows and
compile the body with reference-count operations disabled. Keep the
compiler's equation for the emitted functions together with their names,
runtime imports and instruction checks. This single description of the
module gives validation, adaptation and host resolution. At each call,
use the same equation to locate the function, build its entry frame and
return the result. Induct on the charged execution to supply the body
proof at that frame.
:::

:::theorem "object-family-captures" (parent := "execution") (lean := "FirBlueprint.Targets.CapturedObjectFamilyPrograms.capturedOptionPair_preservation, FirBlueprint.Targets.CapturedObjectFamilyPrograms.capturedChainMarker_preservation, FirBlueprint.Targets.CapturedObjectFamilyPrograms.capturedBuildChoice_preservation, FirBlueprint.Targets.CapturedObjectFamilyPrograms.capturedMatchChoice_preservation") (autoDeps := false)
The pinned Lean compiler supplies the final impure declarations through `compileEntry`.
The four exports compute the specified results for `sourceOptionPair`,
`sourceChainMarker`, `sourceBuildChoice` and `sourceMatchChoice` on their
encoded inputs. These instances exercise both construction and case analysis.
:::

:::proof "object-family-captures" (uses := "object-family-core")
Each instance checks membership of the captured declarations and supplies the
input encoding, source execution and allocation budget for that program.
:::

:::theorem "object-rc-preservation" (parent := "execution") (uses := "core-fragment-all-object-fields, return-post") (lean := "FirBlueprint.Targets.ObjectFamilyRCFragment.objectFamilyRCCompilerAcceptance, FirBlueprint.Targets.ObjectFamilyRCFragment.objectFamilyRCUniversalPreservation") (autoDeps := false)
Checked nonpersistent increments and decrements extend the object-family language.
Entry requires agreement between the host and witness closure descriptors so the
host can traverse captures when it releases the last reference.
:::

:::proof "object-rc-preservation"
Enable the two count operations in the description of compiled bodies.
Both lower to unary imports with no result. The layout, branch selection,
entry frame and return arguments are shared with the core proof.
The induction on the charged execution has two additional cases.
An increment uses the bound on the reference count. A decrement uses
descriptor agreement when releasing a closure can release its captures.
:::

:::definition "captured-natural-costs" (parent := "contracts") (uses := "object-rc-preservation, source-runtime-model") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.EncodedNatList, FirBlueprint.Targets.CapturedRealAlgorithms.affineBytes, FirBlueprint.Targets.CapturedRealAlgorithms.lengthBytes, FirBlueprint.Targets.CapturedRealAlgorithms.sumBytes") (autoDeps := false)
A represented list ends at tagged zero. At a cons cell the interpreter
can read tag one and both object fields. The head denotes a natural and
the tail represents the remaining list. The allocation charge adds the
concrete cost of each intermediate natural, including every suffix sum in
the recursive sum program.
:::

:::theorem "natural-result-zero" (parent := "execution") (uses := "abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.naturalBytes_zero_iff") (autoDeps := false)
A natural costs zero bytes precisely when it fits the Wasm32
immediate payload. Promoted tags and heap naturals require a header.
:::

:::theorem "captured-zero-charge" (parent := "execution") (uses := "captured-natural-costs, abi-kinds-and-carriers") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.affineBytes_zero_iff, FirBlueprint.Targets.CapturedRealAlgorithms.lengthBytes_zero_iff, FirBlueprint.Targets.CapturedRealAlgorithms.sumBytes_zero_iff") (autoDeps := false)
For each of the three programs, the total charge is zero exactly when
the mathematical result fits the Wasm32 immediate payload, at most
$`2^{31}-1`.
:::
:::proof "captured-zero-charge" (uses := "natural-result-zero, captured-spine-cost")
A promoted tag or a heap natural needs at least a header. All intermediate
arithmetic results are bounded by the final one. For the list programs,
induct on the list and compare the tail's result with the whole result.
:::

:::theorem "captured-length-zero" (parent := "execution") (uses := "captured-natural-costs, concrete-heap-relation") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.EncodedNatList.length_unique, FirBlueprint.Targets.CapturedRealAlgorithms.EncodedNatList.length_le_heap, FirBlueprint.Targets.CapturedRealAlgorithms.EncodedNatList.lengthBytes_zero") (autoDeps := false)
An encoded list has at most as many elements as the source heap has
entries. With a related heap whose cursor is within the Wasm32 address
space, the captured length computation always has zero charge.
:::
:::proof "captured-length-zero" (uses := "captured-spine-reader, captured-spine-cost")
Two encodings from the same reference have the same length because a
projection has a unique result. A repeated location would therefore have
to represent both a list and a strictly shorter suffix. The distinct
locations all occur in the heap. Each heap entry accounts for at least 32
bytes below the cursor, which puts the length in the immediate range.
:::

:::theorem "captured-list-algorithms" (parent := "execution") (uses := "captured-natural-costs") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.CapturedRealAlgorithms.capturedAffineNat_preservation, FirBlueprint.Targets.CapturedRealAlgorithms.capturedRecursiveLength_preservation, FirBlueprint.Targets.CapturedRealAlgorithms.capturedListSum_preservation") (autoDeps := false)
The `capturedAffineNat` export computes `(a+b)+(a+1)`. Two recursive Lean
captures compute `xs.length` and `xs.sum` for every related finite list of
naturals. Each theorem gives its own byte budget as a function of the input.
:::

:::proof "captured-list-algorithms" (uses := "object-rc-preservation")
Induction on the encoded list supplies a charged source execution of the actual
captured body. Reference-count preservation transports that execution through
the production compiler to the corresponding export.
:::

# Arithmetic and dynamic Arrays

:::theorem "arith-fragment" (parent := "execution") (uses := "concrete-runtime-relation, return-post") (lean := "FirBlueprint.Targets.ArithFragment.arithFragmentCompilerAcceptance, FirBlueprint.Targets.ArithFragment.arithFragmentUniversalPreservation") (autoDeps := false)
The arithmetic provider implements `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.decEq`,
`Nat.decLt` and `Nat.decLe`. Arithmetic returns naturals, including heap values
when needed. Decisions return unboxed UInt8 values. The simulation charges
result allocation through recursive calls.
:::

:::theorem "recursive-arithmetic-examples" (parent := "execution") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.ArithFragment.Examples.factorialCompilerPreservation, FirBlueprint.Targets.ArithFragment.Examples.triangularSumCompilerPreservation") (autoDeps := false)
The recursive factorial export multiplies by each predecessor's result.
The triangular-sum export adds instead. Both theorems use an input-dependent
allocation budget for the intermediate naturals.
:::

:::proof "recursive-arithmetic-examples" (uses := "arith-fragment")
Natural-number induction constructs each source execution and its charges.
The arithmetic fragment transports the derived result to the export.
:::

:::theorem "array-fragment" (parent := "execution") (uses := "concrete-runtime-relation, return-post") (lean := "FirBlueprint.Targets.ArrayFragment.arrayFragmentCompilerAcceptance, FirBlueprint.Targets.ArrayFragment.arrayFragmentUniversalPreservation") (autoDeps := false)
The dynamic Array provider covers `Array.emptyWithCapacity`, `Array.push`,
`Array.size` and `Array.get!Internal`. Its charged operations track the live
header, unique receiver for mutation, capacity and the element or fallback selected by the index.
:::

:::theorem "array-build-read" (parent := "execution") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.ArrayFragment.Examples.buildPushTwoSizePreservation, FirBlueprint.Targets.ArrayFragment.Examples.pushAndReadBackPreservation") (autoDeps := false)
The `buildPushTwoSize` export reports size two after pushing two inputs.
The `pushAndReadBack` export returns the element it just inserted.
:::

:::proof "array-build-read" (uses := "array-fragment")
The two traces construct the array, establish the live slot bounds and supply
the allocation budget for the reached operations.
:::

# Reusing a constructor allocation

:::theorem "reuse-capacity-validation" (parent := "compiler") (uses := "wasm-support-check") (lean := "FirBlueprint.Targets.ReuseFragment.reuseFragmentCompilerAcceptance_refuted, FirBlueprint.Targets.ReuseFragment.reuseValidation_iff_tracked") (autoDeps := false)
A reset of an incoming constructor can lack the capacity fact required by lowering.
For a canonical program in the original reuse fragment, production source
validation succeeds exactly when the tracked reuse judgment holds.
:::

:::theorem "reuse-exact-budgets" (parent := "execution") (lean := "FirBlueprint.Targets.ReuseFragment.trackedReuseRetainedHostBudget, FirBlueprint.Targets.ReuseFragment.Examples.trackedOptionExactBudget, FirBlueprint.Targets.ReuseFragment.Examples.trackedPairExactBudget, FirBlueprint.Targets.ReuseFragment.Examples.trackedPairReuseRuntime") (autoDeps := false)
A retained allocation costs zero additional constructor bytes. For the pair swap,
the shared path allocates a fresh 48-byte pair. The whole-program budgets also
include the original allocation on both paths. The tracked option uses only
its initial constructor allocation.
:::

:::theorem "reuse-release-counterexample" (parent := "execution") (uses := "core-fragment-all-object-fields, return-post") (lean := "FirBlueprint.Targets.ReuseFragment.trackedReuseUniversalPreservation_refuted") (autoDeps := false)
Even an exact byte budget leaves a dynamic obligation at `.dec`. When the last
reference to an incoming closure is released, the source succeeds but the host
can trap if the capture descriptor is missing. A preservation theorem allowing
this release needs descriptor agreement, as in `ClosureTablesAgree`.
:::

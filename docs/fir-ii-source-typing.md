# FIR II · Wave D · Where do closure arguments get their types?

**Goal.** Remove the caller's obligation to supply the `callee` premise of
[typed_dispatch_both](../blueprint/FirBlueprint/Targets/PapRelocatedEntry.lean#L185)
for a class of higher-order calls. The first case is an internal function
partially applied in final impure LCNF. A named function receives that
closure as a parameter and supplies exactly the missing arguments. The
source enters the callee body with no extra application frame.

Keep the broad interpreter for diagnostics. Specify the smaller domain of
the theorem using source formation and entry facts. The semantics of final
LCNF were reconstructed. Validate proposed restrictions against real
compiler output and keep [adequacy to original Lean](../blueprint/FirBlueprint/Chapters/SemanticResearch.lean)
as a separate question.

## D1 · Choose the source rule

Compare two ways to establish the required argument types on the same calls.
First try a signature preserved from closure creation, with directional
refinement at transfer. For a coarser local whose use requires a more
precise kind, try carrying a fact about its actual value from the producer.
Use [SemanticBindingAtUseSite](../integration/talos/FirTalos/ConcreteFinalLcnfTyping.lean#L58)
to isolate exactly where that extra fact is needed. A compatible Wasm
carrier alone cannot establish that a value is a heap reference.

**Decision.** Give the proposed implication, its quantified inputs, and a
worked positive and negative trace. Identify who establishes each premise.
Reject a rule that presupposes the eventual callee environment, a matcher
hit or a target execution. If a genuine capture fails, locate the first
disagreement between Lean's boxing pass, FIR's effective parameter kinds
and actual source values before narrowing the domain.

## D2 · Establish the captured prefix at allocation

At the [source partial application](../Fir/LeanIR/Interpreter.lean#L115),
use the actual declaration lookup, parameter classification and evaluated
captures. For a row of kinds `ks` and `k` captured values, establish
`SemanticValuesAtAbi` for the first `k` kinds. Retain the function identity,
arity and the open suffix. Check when a void slot is erased by lowering
and what value the source really stores.

**Exit test.** Use [ClosureHeap.alloc](../blueprint/FirBlueprint/Targets/ClosureOrigin.lean#L32)
or a justified extension to carry the prefix fact in a live closure. Check
that the fact survives the intervening source steps used by D3. Existing
origin evidence supplies a name and arity but leaves capture types open.
The proof must allow arbitrary capture counts below arity in its domain.

## D3 · Transfer the closure and type the supplied suffix

Prove that the named parameter refers to the very closure passed to it.
Reuse [positional readback](../blueprint/FirBlueprint/Targets/NamedAlias.lean#L82)
under binder hygiene. Connect the local read at the indirect call to the
live heap payload. Track what survives a shared or last-owner take without
assuming the parent stays live afterwards.

Independently type the actual supplied operands at the remaining kinds
using [argument evaluation](../integration/talos/FirTalos/ConcreteFinalLcnfTyping.lean#L179)
and the D1 rules. Require evidence for any narrowing at its point of origin.

**Exit test.** Combine both rows in capture-first order for the declaration
actually invoked. Derive saturation and the binding equation from
[source entry](../blueprint/FirBlueprint/Targets/CallSaturation.lean#L10).
The full typed row must be an output. Preserve erased positions and show
that changing the unused formal in the negative control blocks the derivation.

## D4 · Consume the evidence in Wave C

Apply [semanticEnv_of_bindParams](../integration/talos/FirTalos/ConcreteFinalLcnfTyping.lean#L955)
to the D3 row and actual bind. Use [parameter_kind_at_index](../blueprint/FirBlueprint/Targets/ReturnKindAt.lean#L126)
and the local typing judgment to recover each binding required by
[typed_saturated_branch](../blueprint/FirBlueprint/Targets/PapTypedEntry.lean#L129).
Pass this evidence to the two-module dispatch theorem. The existing
[physical argument route](../blueprint/FirBlueprint/Targets/DispatchCalleeEnv.lean)
already takes a resolved call and related physical operands. It cannot
serve as a source derivation for this purpose.

**Exit test.** Compare the old and new theorem signatures and inspect the
compiled proof dependencies. One general consumer must use D2 and D3 and
reach both direct bodies without a callee-typing hypothesis in disguise.
List remaining premises, including caller typing, result annotations,
capacity, adapted code and related stores. Proving the returned value fits
its receiving use and executing the continuation belong to the next stage.

## Controls and review

| Control | What would change the decision |
| --- | --- |
| [Captured UInt64 projection](../blueprint/Tests/CapturedClosureEntry.lean), polymorphic and Unit callbacks | A rule excludes a genuine wrapper, an erased argument or a tagged immediate. Retain the actual captured LCNF for comparison. |
| Both Format captures | Requiring all operands to be objects excludes real erased slots. Recheck declaration and call-site kinds at the pinned compiler. |
| [Mismatched unused parameter](../blueprint/Tests/LiveMatcherProbe.lean) | The source can still return 11. Admitting the mismatched call would let the compiler theorem promise a branch that is absent. |
| Host-supplied closure | Keep ordinary compilation available when the producer is outside the closed program. |
| [Relocated shared box](../blueprint/Tests/RelocatedEntry.lean) | Exercise independent indices, release, unbox and the caller stack suffix. Retain the executable test when the argument theorem succeeds. |

Run D1 as design review. After choosing its rule, separate allocation
from argument evaluation and review their shared row representation before
the named transfer. Keep one owner for the D4 consumer. At each handoff
state the premise removed, the next consumer, the counterexample checked
and any change to the accepted domain. [FIR's proof review rules](../blueprint/README.md#proof-swarms-and-retirement)
apply. Fixed programs are controls.

Use focused Lean checks while iterating. At the first authored checkpoint,
check source links, statement and proof citations, and reverse users of
`closure-target-relocated` against actual Lean dependencies. Track
`compiler-return-preservation` separately. A conditional dispatch result
can be complete while the compiler theorem remains open.

Keep performance qualification independent. Compare the existing and
candidate VBP versions on identical FIR sources in isolated checkouts.
Separate Lean target compilation, chapter elaboration, site generation,
checking, links and public queries. Compare fresh builds and the same
authored edit with matched caches. Check the generated statement, source
selection and browser proof panel before drawing a timing conclusion.

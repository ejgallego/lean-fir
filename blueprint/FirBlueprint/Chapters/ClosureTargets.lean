import FirBlueprint.Targets.PapPadAcceptance
import FirBlueprint.Targets.PapPadResult
import FirBlueprint.Targets.PapFuelCost
import FirBlueprint.Targets.PapFuelSource
import FirBlueprint.Targets.PapResumeReturn
import FirBlueprint.Targets.PapResumeOriginal
import FirBlueprint.Targets.PapResumeMiss
import FirBlueprint.Targets.PapResumeRetained
import FirBlueprint.Targets.PapResumeConcrete
import FirBlueprint.Targets.PapPathReachable
import FirBlueprint.Targets.PapRelocatedEntry
import FirBlueprint.Targets.PapSourceDispatch
import FirBlueprint.Targets.PapProjectionReturn
import FirBlueprint.Targets.PapRealization
import FirBlueprint.Targets.PapEvaluatedDispatch
import FirBlueprint.Targets.PapSharing
import FirBlueprint.Targets.PapBoxPrologue
import FirBlueprint.Targets.AdapterReturn
import FirBlueprint.Targets.PapPathExcess
import FirBlueprint.Targets.PapPathPost
import FirBlueprint.Targets.PapPathGap
import FirBlueprint.Targets.PapPathUnder
import FirBlueprint.Targets.PapLiftEquivalence
import FirBlueprint.Targets.PapRunReturns
import FirBlueprint.Targets.PapPhysicalInitial
import FirBlueprint.Targets.PapPhysicalRun
import FirBlueprint.Targets.PapCheckFiltered
import FirBlueprint.Targets.PapScanAdmission
import FirBlueprint.Targets.PapScanCall
import FirBlueprint.Targets.PapScanLeast
import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Selecting closure targets" =>
%%%
tag := "closure-targets"
%%%

An indirect call can select a declaration through a closure on the heap.
Which declarations need branches in the generated code? Start at each
partial application in the source. Keep its target, including sites inside
join bodies and case alternatives, and filter the original declaration
array. This chapter connects that executable choice to the
{bpref "closure-origin-coverage"}[closure-origin invariant] and follows
one call down to its actual Wasm instruction sequence.

The proof uses the compiler's filtered lowering interface. The emitter
also supports a separate pruning pass after lowering. That pass retains
the original dispatch metadata. We compare the two paths by execution
and make no assumption that the emitter's partial traversal agrees with
the total traversal on every program.


# A total source traversal
%%%
tag := "target-scan"
%%%

:::definition "closure-target-scan" (parent := "execution") (uses := "closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectCode, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectAlt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectDecl, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.targets") (autoDeps := false)
Visit the declaration bodies in order, entering each join body before its
continuation and each alternative in array order. Each partial application
adds its target to the end of the name array if it is absent.
:::

:::definition "closure-target-candidates" (parent := "execution") (uses := "closure-target-scan") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.candidates") (autoDeps := false)
Keep exactly those declarations whose names occur in the scan, preserving
the order of the declaration array.
:::

:::theorem "closure-target-occurrence" (parent := "execution") (uses := "closure-target-scan, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_collectCode_iff") (autoDeps := false)
A name occurs in the result of scanning a code tree precisely if it was in
the input accumulator or occurs at a partial application in that tree.
:::

:::proof "closure-target-occurrence"
Induct on the code size. Split the join into its two subtrees. For a case,
membership in the fold is equivalent to initial membership or an occurrence
in one of its alternatives.
:::

:::theorem "closure-target-prefix" (parent := "execution") (uses := "closure-target-scan") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.addUniqueName_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.addUniqueName_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectCode_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectAlt_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectDecl_prefix") (autoDeps := false)
The old names remain a prefix of the result of scanning a declaration,
code tree or alternative. A single insertion also preserves distinctness.
:::

:::proof "closure-target-prefix"
An insertion either leaves the array unchanged or pushes one fresh name.
Compose the prefix relations along the recursive calls and alternative fold.
:::

:::theorem "closure-target-distinct" (parent := "execution") (uses := "closure-target-scan") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectCode_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectAlt_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectDecl_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.targets_nodup") (autoDeps := false)
Starting from distinct names, the scan preserves distinctness. In particular
the program's target array contains no duplicate names.
:::

:::proof "closure-target-distinct" (uses := "closure-target-prefix")
Apply the insertion property at each partial application and thread it
through the recursive visits, starting the program fold with the empty array.
:::

:::theorem "closure-target-coverage" (parent := "execution") (uses := "closure-target-scan, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_targets_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papCoverage_some_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papCoverage_targets") (autoDeps := false)
A name appears in the program scan exactly when a declaration body has
a site for it. A filter covers all sites precisely when it contains every
scanned name. The computed list consequently covers all sites.
:::

:::proof "closure-target-coverage" (uses := "closure-target-occurrence")
Lift the code membership test through the declaration fold. External
declarations leave the accumulator unchanged. The two inclusions now
follow by choosing the witnessing declaration and site.
:::


# Which declarations are necessary?
%%%
tag := "target-least"
%%%

:::theorem "closure-target-converse" (parent := "execution") (uses := "closure-origin-control, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.codeOrigin_papSite_contains, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.codeOrigin_papSite_mem") (autoDeps := false)
The code-origin condition implies that every target at a syntactic
partial application belongs to the permitted names.
:::

:::proof "closure-target-converse"
Follow the occurrence through the code invariant, including stored
joins and alternatives. At the binding the invariant states membership.
:::

:::theorem "closure-target-lookup" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.findDecl?_of_namesUnique") (autoDeps := false)
When declaration names are unique, looking up any declaration by its
own name returns that declaration.
:::

:::proof "closure-target-lookup"
Use pairwise inequality to exclude an earlier match in the array.
:::

:::theorem "closure-target-origin" (parent := "execution") (uses := "closure-origin-control, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papCoverage_of_programOrigin_findDecl, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papCoverage_of_programOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.programOrigin_iff_papCoverage_findDecl, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.programOrigin_iff_papCoverage") (autoDeps := false)
For a supported program in which every declaration is found under its
own name, program origin is equivalent to coverage of all syntactic sites.
Unique declaration names suffice for the lookup condition.
:::

:::proof "closure-target-origin" (uses := "closure-target-converse, closure-target-lookup, closure-origin-coverage")
Recover the code invariant at the declaration containing each site.
Use the converse on that body. The forward construction of the invariant
uses the existing coverage theorem.
:::

:::theorem "closure-target-found" (parent := "execution") (uses := "closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.supportedCodeWithJoins_papSite_found, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.wasmSupported_papSite_found") (autoDeps := false)
Every partial application in a supported program refers to a declaration
that can be found by name.
:::

:::proof "closure-target-found"
Follow the support checks through the syntax to the binding. A successful
partial application check requires a successful lookup.
:::

:::theorem "closure-target-retained" (parent := "execution") (uses := "closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papSite_target_mem_filteredDecls, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papSite_retained_in_filteredDecls, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papSite_name_mem_filteredDeclNames") (autoDeps := false)
With site coverage, the actual declaration returned by lookup at each
supported site survives the filter. Its name appears in the filtered array.
:::

:::proof "closure-target-retained" (uses := "closure-target-found")
The lookup identifies the declaration and its name. Apply coverage at
the site to discharge the filter test for that name.
:::

:::theorem "closure-target-order" (parent := "execution") (uses := "closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredDecls_sublist_of_subset, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredDecls_sublist_all, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredDecls_option_sublist, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_filteredDecls_iff") (autoDeps := false)
Restricting a filter by name inclusion gives an ordered sublist of the
declarations. The same property holds for the optional filter, with an
absent filter keeping all declarations.
:::

:::proof "closure-target-order"
Induct on the original list. A retained head in the smaller list must
also occur at the head of the larger one. A removed head requires no match.
:::

:::theorem "closure-target-permutation" (parent := "execution") (uses := "closure-target-scan, closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.selected_permutation") (autoDeps := false)
For a supported program with unique declaration names, the target list
and the names of the selected declarations are permutations of each other.
:::

:::proof "closure-target-permutation" (uses := "closure-target-distinct, closure-target-occurrence, closure-target-coverage, closure-target-retained, closure-target-order")
Both lists have distinct names. Resolve each scanned occurrence to a
surviving declaration. Conversely every survivor passed the name filter.
:::

:::theorem "closure-target-least" (parent := "execution") (uses := "closure-target-candidates, closure-origin-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.programOrigin_iff_sublist") (autoDeps := false)
For supported programs with unique names, a filter satisfies program
origin exactly when its declaration row contains the computed row as
an ordered sublist. This is minimality for the syntactic invariant.
A particular invocation can visit fewer sites.
:::

:::proof "closure-target-least" (uses := "closure-target-origin, closure-target-coverage, closure-target-order, closure-target-permutation")
Coverage forces inclusion of every scanned name and hence the sublist.
Conversely use the permutation to recover every required name from the
included declarations.
:::


# Preserving the selected branch
%%%
tag := "target-rows"
%%%

:::theorem "closure-target-rows" (parent := "execution") (uses := "closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidateRows_sublist_of_decls_sublist, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidateRows_sublist_of_name_subset, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidateRows_sublist_all, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidateRows_option_sublist, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileClosureDispatch_eq_chain") (autoDeps := false)
Candidate generation preserves sublist inclusion of declarations,
including between two filters or relative to unrestricted generation.
The compiler folds those rows into a chain and appends the result load.
:::

:::proof "closure-target-rows" (uses := "closure-target-order")
Lift the declaration sublist through the concatenation of each target's
rows. Unfold the dispatch compiler to identify the resulting chain.
:::

:::theorem "closure-target-guard" (parent := "execution") (uses := "closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_compileClosureCandidatesForTarget_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidateRow_matcher_of_mem_target") (autoDeps := false)
Each emitted candidate has a matcher naming its owner, full arity and
the number of captured arguments. The fixed count is in the enumerated
range and the candidate compiler succeeds at that count.
:::

:::proof "closure-target-guard"
Invert the range and the successful optional candidate. Both the
underapplication and saturated branches use the same guard format.
:::

:::theorem "closure-target-keep" (parent := "execution") (uses := "closure-target-candidates, closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_closureCandidateRows_filtered_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_closureCandidateRows_filtered_iff_all_of_matcher, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_closureCandidateRows_subset_iff_of_matcher") (autoDeps := false)
A candidate row with a given closure matcher survives filtering exactly
when its owner is retained and the same row occurs in the full expansion.
For retained names this equivalence compares the branch bodies as well
as their guards.
:::

:::proof "closure-target-keep" (uses := "closure-target-guard, closure-target-order")
Recover the owner from the guard of the generating declaration. Factor
its name test out of membership in the concatenated rows and apply the
result to both filters.
:::

:::theorem "closure-target-call" (parent := "execution") (uses := "closure-target-candidates, closure-origin-host, closure-origin-witness, closure-origin-matcher, closure-origin-gap, named-source-entry, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.selected_call") (autoDeps := false)
Consider a supported program with the computed candidates, enough entry
arguments, an initially empty runtime and a host that injects no closures.
At an aligned, adapted call reached by execution, suppose the source stages
a variable application and enters code without pushing a further frame.
Then the selected declaration and argument split can be recovered. Every
branch with its exact matcher occurs in the filtered expansion if and only
if it occurs in the full expansion. Unique resolution still requires that
the matcher exist and no directional object-kind gap occur.
:::

:::proof "closure-target-call" (uses := "closure-target-coverage, closure-origin-coverage, closure-origin-core, external_resumption, closure-origin-reconstruction, closure-origin-decision, closure-target-order, closure-target-keep")
Split the adapted tape at the result store. Local alignment supplies the
result slot. Propagate origin along the source prefix using the computed
coverage, reconstruct the call from its two steps, and recover the owner
from the selected array. Apply the row equivalence at that owner.
:::


# A smaller module for scheduled projections
%%%
tag := "target-pair"
%%%

:::definition "closure-target-pair" (parent := "execution") (uses := "closure-origin-trial, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairDispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule") (autoDeps := false)
The filtered pair caller tests only the projection's two capture counts.
Keep the original projection function. Recompute the operations, imports
and closure tables from the resulting function array.
:::

:::theorem "closure-target-sites" (parent := "execution") (uses := "closure-target-scan, closure-target-candidates, closure-origin-trial, closure-origin-receivers") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectCode_rcPrefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.targets_pairProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.candidates_pairProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.targets_pairInvocation, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.candidates_pairInvocation, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.targets_objectBoundary, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.candidates_objectBoundary") (autoDeps := false)
The pair program and each object-boundary variant select just the
projection. The ownership schedule contributes no additional name.
:::

:::proof "closure-target-sites"
Skip the count instructions by induction and compute the two scans.
The caller contains a single partial application.
:::

:::theorem "closure-target-dispatch" (parent := "execution") (uses := "closure-target-pair, closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileClosureDispatch_eq_pairDispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileLetValue_applyPair_eq_pairDispatch") (autoDeps := false)
With the projection as sole candidate, the dispatch compiler emits the
shorter chain. In the caller's local layout this is the code of the
variable application.
:::

:::proof "closure-target-dispatch" (uses := "closure-origin-classify, closure-origin-results, closure-origin-branches")
Recover the two parameter kinds and result kind. Enumerate the two
capture counts for the selected declaration and compile the operands.
:::

:::theorem "closure-target-caller" (parent := "execution") (uses := "closure-target-pair, closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pair_entry_lowered_filtered") (autoDeps := false)
The filtered caller lowers to the expected function for every schedule.
:::

:::proof "closure-target-caller" (uses := "closure-target-dispatch, closure-origin-classify, closure-origin-tape, closure-origin-results, closure-origin-functions")
Compile capture, count changes, application and return in the filtered
context. The shorter chain leaves the local layout unchanged.
:::

:::theorem "closure-target-imports" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_pairModule_runtimeOperations_iff") (autoDeps := false)
The runtime operations are exactly the projection's allocator, two
matchers and field read, together with the scheduled count operations.
:::

:::proof "closure-target-imports"
Split collection at the count sequence. The repeated allocator in
the underapplication branch contributes no new operation.
:::

:::theorem "closure-target-count" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_runtimeOperations_abiWellFormed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_runtimeOperations_size_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_imports_size_eq") (autoDeps := false)
Every collected operation passes the ABI test. The number of imports
is four plus the number of distinct scheduled operations.
:::

:::proof "closure-target-count" (uses := "closure-target-imports, closure-origin-uniqueops, closure-origin-multiplicity")
Separate the four fixed operations from the count operations.
Deduplication and injectivity on count operations give the exact size.
:::

:::theorem "closure-target-tables" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_closureDispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_closureDescriptors, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_closureDispatch_lookup_zero, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_closureTargetId_project") (autoDeps := false)
The dispatch table contains only the projection at index zero. There
is one capture descriptor with a single general object slot.
:::

:::proof "closure-target-tables" (uses := "closure-target-imports, closure-origin-tables")
Fold the two table collectors over the same operation sequence.
Count operations supply neither a target nor a descriptor.
:::

:::theorem "closure-target-lower" (parent := "execution") (uses := "closure-target-pair, closure-target-scan") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pair_project_lowered_with_candidates, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_lowered") (autoDeps := false)
Lowering with the computed target names produces the filtered module
for every scheduled pair. The projection function itself is independent
of the candidate list.
:::

:::proof "closure-target-lower" (uses := "closure-target-sites, closure-target-caller, closure-target-count, closure-origin-validatepair, closure-origin-classify, closure-origin-results")
Compute the filter, lower both declarations, and check the collected
operations. The caller follows the shorter dispatch path.
:::

:::theorem "closure-target-admission" (parent := "execution") (uses := "closure-target-pair, closure-target-scan, closure-origin-filter") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_lowering_and_admission, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.minimal_context_iff") (autoDeps := false)
The filtered pair module needs four fewer imports. The projection keeps
index zero and the capture descriptor is unchanged. Every code position
reached after allocation satisfies source admission and finite runtime
safety in the selected context. A filter gives this same candidate row
exactly when it omits the caller and admits all those positions.
:::

:::proof "closure-target-admission" (uses := "closure-target-lower, closure-target-count, closure-target-tables, closure-target-coverage, closure-origin-multiplicity, closure-origin-tables, closure-origin-reachablecode, closure-origin-cover, closure-target-sites")
Compare the two lowering results and their tables. Apply coverage at
the reached states. For the converse use the actual reached call,
which forces inclusion of the projection, and inspect the two names.
:::


# Which filters preserve the module?
%%%
tag := "filtered-equivalence"
%%%

:::theorem "closure-target-equivalent" (parent := "execution") (uses := "closure-target-scan") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowerWithClosureTargetFilter_eq_of_mem_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowerSupportedWithClosureTargets_eq_of_mem_iff") (autoDeps := false)
Two target lists give the same lowering result if membership agrees
on the names of all declarations in the program. This holds before
and after checking support.
:::

:::proof "closure-target-equivalent"
Filtering examines only the name of each declaration. Equal filtered
arrays give identical lowering contexts and identical results.
:::

:::theorem "closure-target-redundant" (parent := "execution") (uses := "closure-target-pair, closure-origin-filter") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_lowered_of_papCoverage, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_lowered_of_minimal_context") (autoDeps := false)
Any covering filter that omits the caller produces the same module.
The same conclusion follows from admission and finite safety at all
reached positions after allocation, with the caller excluded.
:::

:::proof "closure-target-redundant" (uses := "closure-target-equivalent, closure-target-sites, closure-target-admission, closure-target-lower")
Coverage forces inclusion of the projection. For the second claim,
recover the exact candidate array by the admission characterization.
:::

:::theorem "closure-target-trailing" (parent := "execution") (uses := "closure-target-pair, closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.symbolicModule_runtimeOperations_toList_eq_append, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_runtimeOperations_isPrefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.symbolicModule_imports_toList_eq_append, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_imports_isPrefix") (autoDeps := false)
The filtered operations and imports are prefixes of the ordinary
ones. In order, the omitted suffix handles the caller’s zero-capture
match, partial application, one-capture match and field access.
:::

:::proof "closure-target-trailing" (uses := "closure-target-imports, closure-origin-members")
Split the operation collector at the last declaration. The four
additional operations are fresh. Indexed mapping preserves the prefix
and numbers the remaining imports from its length.
:::


# Validation after filtering
%%%
tag := "filtered-validation"
%%%

:::theorem "closure-target-keys" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_importKeys_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_noDuplicate_importKeys, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_importNames_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_import_names_unique") (autoDeps := false)
Both import keys and pairs of module and item names are unique.
The indexed duplicate checks succeed.
:::

:::proof "closure-target-keys" (uses := "closure-target-imports, closure-target-count")
Use uniqueness of the collected operations for keys. For printed
names, recover the import index from the operation stem and suffix.
:::

:::theorem "closure-target-prefixcheck" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_validateOperations_ok, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_validateImportPrefix_ok, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_imports_filterMap_declaration?_eq_empty") (autoDeps := false)
The operation validator and runtime import prefix check succeed.
There are no declaration imports.
:::

:::proof "closure-target-prefixcheck" (uses := "closure-target-imports, closure-target-count")
Check each allowed operation and traverse the indexed imports in
order. Each row represents a runtime operation.
:::

:::theorem "closure-target-declarations" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_checkIndex_callSignature_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_checkIndex_callSignature_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_lazyCacheInitializersValid, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_lazyCacheInitializers_valid, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_projectRow_valid, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_functionNames_eq") (autoDeps := false)
Both declarations have two object arguments and one object result.
The lazy initializer check and projection body check succeed.
:::

:::proof "closure-target-declarations"
Look up the two defined functions after skipping runtime imports.
The initializer list is empty. The projection reads one parameter.
:::

:::theorem "closure-target-shape" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_shape") (autoDeps := false)
The filtered module passes symbolic shape validation.
:::

:::proof "closure-target-shape" (uses := "closure-target-declarations, closure-target-keys, closure-target-prefixcheck, closure-target-tables, closure-origin-tablelookup")
Use the same shape argument as for ordinary lowering. The collected
operations determine both tables. Each table now has one entry and
the module still exports both functions.
:::

:::theorem "closure-target-signatures" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.module_checkIndex_callSignature?_runtime_of_imports, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.module_checkIndex_callSignature?_runtime_of_mem, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_checkIndex_callSignature?_runtime, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_checkIndex_callSignature?_runtime_of_mem, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_checkIndex_callSignature?_fixed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_checkIndex_callSignature?_step") (autoDeps := false)
In a module whose imports are the indexed runtime operations, the
checker finds a runtime signature exactly for members of that array.
This covers every projection operation and each scheduled update.
:::

:::proof "closure-target-signatures" (uses := "closure-target-imports")
Relate the index fold to membership in the operations list. Apply
the lookup equation to the filtered collection.
:::

:::theorem "closure-target-flow" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.checkInstructions_pairDispatch") (autoDeps := false)
Given the required local kinds and call signatures, the projection
branches followed by the result load produce one object from the
empty stack.
:::

:::proof "closure-target-flow"
The fallback is unreachable. The two successful branches leave an
empty stack before loading the result local.
:::

:::theorem "closure-target-valid" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.validatePairRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_valid") (autoDeps := false)
The filtered caller and the entire symbolic module pass validation
for every balanced schedule.
:::

:::proof "closure-target-valid" (uses := "closure-target-shape, closure-target-declarations, closure-target-signatures, closure-target-flow, closure-origin-countflow, closure-origin-checkcontext")
Reuse the unchanged local index. Check capture, every count update,
the shortened dispatch and the return. Combine both body checks with
shape and initializer validation.
:::


# Runtime slots and export indices
%%%
tag := "filtered-slots"
%%%

:::theorem "closure-target-resolved" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_imports_keys, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_resolved, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_resolved_keys_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_resolved_runtime_at") (autoDeps := false)
If the module validates, its hosts resolve. For any successful
resolution the host keys match the operation sequence and each slot
contains the implementation of the operation collected there.
:::

:::proof "closure-target-resolved" (uses := "closure-target-imports, closure-target-count, closure-origin-members")
Resolve the allowed operations pointwise. Import order carries keys,
count and implementation lookup to the resolved array.
:::

:::theorem "closure-target-slot" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_runtimeOp_callIndex, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_instruction_call_runtime_of_callIndex, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_runtimeOp_call_adapt") (autoDeps := false)
Each retained operation has an in-bounds call index with its own
key and signature. Adaptation emits a call to that index.
:::

:::proof "closure-target-slot" (uses := "closure-target-imports")
Find the operation in the indexed imports and read its row.
The instruction adapter uses that same lookup.
:::

:::theorem "closure-target-exports" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_callIndex_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_callIndex_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_instruction_call_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_adapted_exports_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_adapted_exports") (autoDeps := false)
The projection and caller indices are the number of imports and
its successor. The projection call and both exports use these indices.
:::

:::proof "closure-target-exports"
There are no declaration imports. Locate the two functions by name
and add the import offset.
:::

:::theorem "closure-target-retainedslots" (parent := "execution") (uses := "closure-target-pair, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.retained_callIndex, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.retained_counts") (autoDeps := false)
Every retained operation keeps its original numeric slot. In
particular all count updates keep their slots, including repeated uses.
:::

:::proof "closure-target-retainedslots" (uses := "closure-target-trailing, closure-target-slot")
The first matching import lies within the retained prefix. Extending
the array cannot change this match. Apply the equality at each update.
:::

:::theorem "closure-target-implementation" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resolveHosts_runtime_at_callIndex, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resolveHosts_env_funcs_at_callIndex") (autoDeps := false)
When concrete host resolution and a runtime call lookup succeed,
the selected slot is in bounds. Its function and contract agree with
the runtime operation.
:::

:::proof "closure-target-implementation"
Read the import at the returned index, then apply positional
resolution to the host function and contract arrays.
:::

:::theorem "closure-target-runtime" (parent := "execution") (uses := "closure-target-pair, closure-origin-family") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_runtime") (autoDeps := false)
Both modules resolve their hosts. Every retained operation calls the
same concrete function at the same slot in the two environments.
:::

:::proof "closure-target-runtime" (uses := "closure-target-valid, closure-target-resolved, closure-target-slot, closure-target-retainedslots, closure-target-implementation, closure-origin-hostorder, closure-origin-schedulevalid")
Resolve each validated module. Transport the lookup across the shared
prefix and identify both functions by the same runtime operation.
:::

:::theorem "closure-target-physicalslots" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_adapt_imports_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_adaptedImports_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_adaptedImports_length_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_of_runtimeOp_at, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_slot, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_of_callIndex, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_partialOp, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_closureMatches, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_fieldOp, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_inc, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_dec, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_funcSig?_slot_cases") (autoDeps := false)
For a physical module with the adapted imports, every import slot
accepts one 32-bit word. Projection operations return one word and
count operations return no values. The length is four plus the number
of distinct updates.
:::

:::proof "closure-target-physicalslots" (uses := "closure-target-imports, closure-target-count")
Read the operation at each slot and translate its symbolic signature.
Classify the operation by membership in the collected array.
:::


# The shorter numeric caller
%%%
tag := "filtered-numeric"
%%%

:::definition "closure-target-branchtape" (parent := "execution") (uses := "closure-origin-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairDispatchTape") (autoDeps := false)
The numeric dispatch consists of the projection branches with an
unreachable fallback followed by a load of local three.
:::

:::theorem "closure-target-branchcode" (parent := "execution") (uses := "closure-target-pair, closure-target-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.instructions_pairRow_eq_entryRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.instructions_pairDispatch_of_callIndices") (autoDeps := false)
The shortened caller shares its local numbering with the original
caller. Given the four runtime indices and the projection index,
adaptation yields precisely the single declaration dispatch.
:::

:::proof "closure-target-branchcode" (uses := "closure-origin-branchtape")
Induct on the instruction translation with equal parameter and
local lists. Translate the projection branches and final load.
:::

:::theorem "closure-target-updates" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairRow_countCode_adapt_of_callIndices, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_countCode_adapt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairRow_countCode_adapt_iff_callIndices") (autoDeps := false)
A count sequence adapts exactly when every operation has a numeric
index. For the scheduled updates this always holds. Each update emits
a load of local two followed by its indexed call.
:::

:::proof "closure-target-updates" (uses := "closure-target-slot, closure-target-imports, closure-target-branchcode, closure-origin-updateindices")
Use equality of the local tables to transfer the count translation.
Obtain the required indices from membership in the filtered module.
:::

:::definition "closure-target-tape" (parent := "execution") (uses := "closure-target-pair, closure-target-branchtape, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredBody") (autoDeps := false)
The filtered numeric caller retains the original capture and update
indices and uses the new declaration offset in the projection branch.
:::

:::theorem "closure-target-numeric" (parent := "execution") (uses := "closure-target-pair, closure-target-tape, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_numeric") (autoDeps := false)
Any index witness for the original schedule determines the exact
adapted instructions of the filtered caller.
:::

:::proof "closure-target-numeric" (uses := "closure-target-retainedslots, closure-target-updates, closure-target-branchcode, closure-target-exports")
Lookup is single valued, so the count indices obtained by adaptation
agree with the original sequence. Concatenate capture, updates,
dispatch and return.
:::

:::theorem "closure-target-separate" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowerSupported_ne_ok_pairModule, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.checkUnifiedCompilation_symbolic_ne_pairModule") (autoDeps := false)
Neither ordinary lowering nor a successful ordinary compilation
can have the filtered symbolic module as its result.
:::

:::proof "closure-target-separate" (uses := "closure-target-count, closure-origin-multiplicity")
Ordinary compilation uses ordinary lowering. Its import count is
four greater for the same schedule.
:::

:::theorem "closure-target-width" (parent := "execution") (uses := "closure-target-pair") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_balanced_schedule_separating_filtered_width, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_invocation_separating_filtered_import_width") (autoDeps := false)
There is a balanced schedule for which ordinary compilation succeeds
with more than 2³² imports, while the filtered imports and both
functions together fit in the index space.
:::

:::proof "closure-target-width" (uses := "closure-target-count, closure-target-lower, closure-origin-multiplicity, closure-origin-scheduledreturn, named-entry-alternatingcount")
Alternate increments and decrements using 2,147,483,645 distinct
amounts. There are 4,294,967,290 distinct updates. Adding six fits
exactly and adding eight exceeds the bound. This arithmetic says
nothing about failure of a run.
:::


# The filtered physical module
%%%
tag := "filtered-layout"
%%%

:::definition "closure-target-physical" (parent := "execution") (uses := "closure-target-pair, closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical") (autoDeps := false)
The filtered physical layout keeps both function signatures and
the projection body. The caller body is a parameter. Adapt the
shorter import list and place both exports immediately after it.
:::

:::theorem "closure-target-size" (parent := "execution") (uses := "closure-target-physical, closure-target-tape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredBody_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredBody_allInstrs_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredBody_length_eq_body_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.body_allInstrs_length_eq_filteredBody_add, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_quantitative_reduction") (autoDeps := false)
For n updates the caller has 10 + 2n top-level instructions and
22 + 2n instructions counting nested branches. Filtering removes
four imports and fourteen nested instructions without changing the
top-level count.
:::

:::proof "closure-target-size" (uses := "closure-target-physicalslots, closure-origin-physicalsize")
Split the caller at the updates and the dispatch. Each update adds
two instructions. Removing the caller alternative changes the size
of the nested fallback alone.
:::

:::theorem "closure-target-bounds" (parent := "execution") (uses := "closure-target-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_imports_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_func_count_le_uint32_of_pos_amount_le, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_func_count_le_uint32_of_amount_le") (autoDeps := false)
The filtered imports and both declared functions fit in the 32-bit
index space when every amount lies between one and
2,147,483,645 inclusive. Allowing zero reduces the sufficient maximum to
2,147,483,644.
:::

:::proof "closure-target-bounds" (uses := "closure-target-count, closure-origin-amounts")
The adapted import count equals the symbolic count. Bound the
number of distinct updates by twice the number of possible amounts
and include six fixed slots.
:::

:::theorem "closure-target-tight" (parent := "execution") (uses := "closure-target-physical, named-entry-alternating") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_filtered_func_count_tight, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_filtered_func_count_exceeding_uint32") (autoDeps := false)
Alternating updates with 2,147,483,645 distinct positive amounts
use the entire function index space. One further amount exceeds
it by two slots. Both schedules end with one owner.
:::

:::proof "closure-target-tight" (uses := "closure-target-bounds, closure-target-count, named-entry-alternatingcount")
Enumerate the positive amounts and both directions, then use the
exact import count. The witnesses are symbolic.
:::

:::theorem "closure-target-range" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_func_count_le_uint32_of_prefix_range, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_func_count_le_uint32_of_prefix_range_pos, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_func_count_le_uint32_of_prefix_upper") (autoDeps := false)
The same bounds apply to the span of reachable prefix counts.
A uniform upper bound of 2,147,483,645 on these counts suffices
even for schedules with zero updates.
:::

:::proof "closure-target-range" (uses := "closure-target-bounds, named-entry-countspan, named-entry-spanwidth")
Each amount is a difference of two prefix counts. The lower
endpoint can be taken to be one since the closure stays live.
:::


# Validation and adaptation
%%%
tag := "filtered-adaptation"
%%%

:::theorem "closure-target-interface" (parent := "execution") (uses := "closure-target-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_project_sig, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_main_sig, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_interface") (autoDeps := false)
Both defined function slots have signature two words to one word.
The physical interface passes validation for any caller body.
:::

:::proof "closure-target-interface" (uses := "closure-target-physicalslots")
Look up each function just beyond the imported slots. The two
export names are distinct and there is no start function.
:::

:::theorem "closure-target-fixed" (parent := "execution") (uses := "closure-target-physical, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_proj_sigs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_funcSig?_counts, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_callIndex?_slot_eq_iff") (autoDeps := false)
The four fixed projection slots each take and return one word.
Every update slot takes one word and returns nothing. Successful
runtime lookups share a slot exactly when their operations agree.
:::

:::proof "closure-target-fixed" (uses := "closure-target-retainedslots, closure-target-physicalslots")
Transfer the fixed and scheduled lookups from the original indices.
Read the physical signatures. A slot identifies a single import.
:::

:::theorem "closure-target-domain" (parent := "execution") (uses := "closure-target-physical, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_import_slot_iff_mem_visited, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_import_slot_iff_mem_visited") (autoDeps := false)
The four projection indices together with the scheduled count
indices cover exactly the import slots. This is a static statement
about the indices in the caller.
:::

:::proof "closure-target-domain" (uses := "closure-target-retainedslots, closure-target-slot, closure-target-imports, closure-target-count")
For an arbitrary slot, look up its unique operation and classify it
as a fixed operation or one of the updates. Conversely each listed
index comes from an import lookup.
:::

:::theorem "closure-target-types" (parent := "execution") (uses := "closure-target-physical, closure-target-tape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_entry_types") (autoDeps := false)
Given the projection and count signatures, the full caller type
check reaches a return with empty stack and the result local initialized.
:::

:::proof "closure-target-types" (uses := "closure-target-fixed, closure-origin-branchtypes, closure-origin-partialtypes, closure-origin-counttypes, closure-origin-capturetypes")
Pass the empty stack through the capture and count sequence.
Check both projection arms against the unreachable fallback, then
check the final store, load and return.
:::

:::theorem "closure-target-refs" (parent := "execution") (uses := "closure-target-physical, closure-target-tape, closure-target-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_pairDispatch_refs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_entry_refs") (autoDeps := false)
Given the projection and count signatures, every instruction in the
caller uses valid references, including the unselected branches.
:::

:::proof "closure-target-refs" (uses := "closure-target-fixed, closure-origin-countrefs, closure-origin-branchrefs")
Split the reference check at the count sequence. Use the fixed
signatures for the projection branches and the four local slots.
:::

:::theorem "closure-target-depth" (parent := "execution") (uses := "closure-target-tape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredBody_checkBranchDepth") (autoDeps := false)
Branch-depth validation succeeds from every initial depth.
:::

:::proof "closure-target-depth"
Traverse the linear prefix and both nested conditionals. The
fallback is unreachable and the final instructions add no branch.
:::

:::theorem "closure-target-validated" (parent := "execution") (uses := "closure-target-physical, closure-target-tape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_valid") (autoDeps := false)
Talos validates the filtered physical module for any schedule
index witness.
:::

:::proof "closure-target-validated" (uses := "closure-target-interface, closure-target-fixed, closure-target-refs, closure-target-types, closure-target-depth, closure-origin-projectchecks, closure-origin-finaltypes")
Supply the projection and count signatures to both checks. Apply
the function checks to the projection and caller, then combine
these with the interface check.
:::

:::theorem "closure-target-adapted" (parent := "execution") (uses := "closure-target-physical, closure-target-tape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairRow_functionTerminal_nil, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.adapt_pairRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.adapt_pairModule") (autoDeps := false)
Given physical validation, adapting the filtered symbolic module
produces exactly this physical layout with the predicted body.
:::

:::proof "closure-target-adapted" (uses := "closure-target-exports, closure-target-valid, closure-target-numeric, closure-origin-pairindices")
The explicit return needs no extra terminal instruction. Adapt both
functions and exports, then use the symbolic and physical checks.
:::

:::theorem "closure-target-entrylaw" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.wasmModule_run_main_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.wasmModule_run_main_outOfFuel") (autoDeps := false)
In a module with two integer parameters and two integer locals at
local function index one, the caller passes the body its full fuel
budget. A single returned word lands above the original suffix.
Exhaustion passes through unchanged.
:::

:::proof "closure-target-entrylaw"
Subtract the import count from the external function index and
unfold the internal call rule.
:::

:::theorem "closure-target-entry" (parent := "execution") (uses := "closure-target-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_findExport_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_run_main_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_run_main_outOfFuel") (autoDeps := false)
The main export is the second defined slot. A return or fuel
exhaustion in its body gives the corresponding invocation result,
with the caller’s stack suffix preserved on return.
:::

:::proof "closure-target-entry" (uses := "closure-target-entrylaw")
Resolve the entry past the imports, unpack the two parameters,
initialize both local slots and apply the body equation.
:::

:::theorem "closure-target-accepted" (parent := "execution") (uses := "closure-target-physical, closure-target-tape, closure-target-scan") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_accepted") (autoDeps := false)
For any balanced schedule the selected lowering, adapter and
concrete host resolver succeed. The resulting module has the
predicted caller and export offset, with one host per retained
import. There is no width premise for these pass results.
:::

:::proof "closure-target-accepted" (uses := "closure-target-lower, closure-target-valid, closure-target-resolved, closure-target-adapted, closure-target-validated, closure-target-entry, closure-target-size, closure-origin-numeric")
Choose the ordinary numeric witness. Physical validation discharges
the adapter premise. Combine the exact module equation with export
lookup, resolved keys, host count and the instruction count.
:::


# Executing the filtered caller
%%%
tag := "filtered-execution"
%%%

:::theorem "closure-target-world" (parent := "execution") (uses := "closure-target-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairModule_lazyCacheValidationFacts, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_initialStore_fields, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_initialWorld") (autoDeps := false)
The initial store agrees with the empty source runtime, one target
and one capture descriptor for any reserve that fits from the heap
base. Cache and allocation alignment hold.
:::

:::proof "closure-target-world" (uses := "closure-target-tables, unified-reuse-closure-pap-initial")
Compute the initial fields, use the empty cache and location map,
and install the filtered closure tables.
:::

:::theorem "closure-target-prepare" (parent := "execution") (uses := "closure-target-physical, named-entry-tagpair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_prepareTags") (autoDeps := false)
For any two unsigned 64-bit tags the initial store can encode both
arguments and retain forty bytes for the closure. The words coincide
exactly for equal tags that are immediate or deliberately shared.
Both tags decode and the source arguments bind in order.
:::

:::proof "closure-target-prepare" (uses := "closure-target-world, named-entry-tagcache, named-entry-warmread, named-entry-pairbinding")
Reserve the input cost and the closure together. Apply tag preparation,
transport cache agreement and read the encoded arguments back.
:::

:::theorem "closure-target-unary" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.run_unary_runtime_host_tail") (autoDeps := false)
A unary runtime import in a module with the adapted import list
executes the resolved host function at any fuel. A successful host
invocation of the declared return arity preserves every stack suffix.
:::

:::proof "closure-target-unary"
Use the numeric lookup to identify the import and resolved function.
The interpreter takes one argument and appends the declared results.
:::

:::theorem "closure-target-calleelaw" (parent := "execution") (uses := "closure-origin-numericproject") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.module_project_callee_run, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.module_project_callee_run_zero") (autoDeps := false)
A projection at local function index zero selects its parameter
with one unit of fuel, independently of the import count. It
exhausts with zero fuel.
:::

:::proof "closure-target-calleelaw" (uses := "closure-target-returnlocal")
Read the function after the final import. Apply the
{bpref "closure-target-returnlocal"}[local return rule] at the selected
parameter. At zero fuel even the first read is impossible.
:::

:::theorem "closure-target-callee" (parent := "execution") (uses := "closure-target-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_callee_run, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_callee_run_zero") (autoDeps := false)
The internal projection returns the chosen argument with one or
more fuel units. With zero fuel it stops. Neither choice changes
the store on success.
:::

:::proof "closure-target-callee" (uses := "closure-target-calleelaw")
The index after the imports selects the first defined function.
Evaluate the selected parameter load and return.
:::

:::definition "closure-target-runs" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.CountRuns") (autoDeps := false)
A sequence of count calls threads the store through the given
indices at a fixed fuel, passing the closure address to each call
and accepting no result values.
:::

:::theorem "closure-target-transfercounts" (parent := "execution") (uses := "closure-target-runs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.CountRuns.transfer") (autoDeps := false)
A sequence of reference-count calls replays on another module and host
environment when each visited call agrees on all stores at the same
fuel and address.
:::

:::proof "closure-target-transfercounts"
Induct on the run. Transfer the first call and restrict agreement
to the remaining indices.
:::

:::theorem "closure-target-capture" (parent := "execution") (uses := "closure-target-runs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_capture_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_count_tape") (autoDeps := false)
At positive fuel a successful capture puts the new address in local
two. A sequence of count calls then leaves that local intact and
passes its final store to the remaining code.
:::

:::proof "closure-target-capture"
Reduce the capture prefix and induct on the sequence of calls.
Each update reloads the same address.
:::

:::theorem "closure-target-saturated" (parent := "execution") (uses := "closure-origin-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dispatch_saturated_exec, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dispatchBranch_outOfFuel") (autoDeps := false)
Given a miss at zero captures, a hit at one and a successful field
read, the saturated branch returns the projection call’s result at
fuel four or more when the callee succeeds. Lower fuel runs out
when the callee exhausts at zero and the host calls succeed.
:::

:::proof "closure-target-saturated"
Follow the two chosen conditional arms and the call into the
projection. At low fuel stop at the first unavailable nested step.
:::

:::theorem "closure-target-body" (parent := "execution") (uses := "closure-target-runs, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_body") (autoDeps := false)
When the indicated calls succeed and the callee selects the
argument at positive fuel, the scheduled body exhausts below four
units and returns at four or above. The fallback can be arbitrary.
:::

:::proof "closure-target-body" (uses := "closure-target-capture, closure-target-saturated")
Thread the store through the capture and sequential count calls.
The zero-capture miss and one-capture hit choose the saturated
arm without entering the fallback.
:::

:::theorem "closure-target-cutoff" (parent := "execution") (uses := "closure-target-physical, closure-target-tape, closure-target-runs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_run") (autoDeps := false)
Assume successful capture, count calls, matcher outcomes and field
read at the indicated slots for every host fuel. The filtered export
then runs out exactly below four fuel units. It returns the retrieved
field or the second parameter according to the selector and preserves
the caller’s stack suffix.
:::

:::proof "closure-target-cutoff" (uses := "closure-target-entry, closure-target-callee, closure-target-body")
Move the capture and update prefix past the execution equation.
The count calls are sequential at a common depth. The saturated
branch and the internal projection determine the cutoff.
:::


# Following the captured word
%%%
tag := "filtered-capture"
%%%

:::theorem "closure-target-sourcefuel" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papRunSource_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papRunSource_terminal") (autoDeps := false)
A schedule of length n reaches the terminal source state in n + 7
transitions. The terminal step returns the selected input and
the heap after the call.
:::

:::proof "closure-target-sourcefuel" (uses := "closure-origin-allocate, closure-origin-bodyrun")
Prepend the entry step to the body trace and inspect the yield
with an empty continuation.
:::

:::theorem "closure-target-allocation" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papRun_warm_capture") (autoDeps := false)
With the projection tables installed and forty bytes available, the
partial application accepts any represented left argument. It binds
source location zero to the old cursor and advances it by forty
bytes. The live closure has one owner.
:::

:::proof "closure-target-allocation" (uses := "named-entry-warmcursor")
Refine allocation at the current cursor. Extend the witness with the
new closure and retain both dispatch tables.
:::

:::theorem "closure-target-steps" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papRun_incrementStep_liveHeap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papRunDec_step") (autoDeps := false)
A checked increment that fits the count word and a decrement that
leaves an owner each establish the execution invariant at the new
count. Neither operation moves the heap cursor.
:::

:::proof "closure-target-steps"
Apply the concrete update rules to the live cell and transport the
remaining execution invariants across heap replacement.
:::

:::theorem "closure-target-raw" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papRun_partialApply_single_tobject_readClosureCapture") (autoDeps := false)
For any successful partial application with one tagged object
capture, the stored capture decodes to the very word passed to
the host.
:::

:::proof "closure-target-raw" (uses := "closure-origin-applystep, closure-origin-allocfacts")
Invert the successful host invocation. Follow the write to the
capture address through the remaining allocation writes.
:::

:::theorem "closure-target-incbytes" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papRunRawInc_readByte_outside_header, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papRunRawInc_readClosureCapture") (autoDeps := false)
A successful increment leaves every byte outside the header
unchanged. In particular it preserves each capture read.
:::

:::proof "closure-target-incbytes"
Separate the header write from the capture address and lift the
byte equalities through the lane reader.
:::

:::theorem "closure-target-decbytes" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.nonterminal_decrementReference_header_and_byteFrame, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.nonterminal_decrementStep_preserves_readClosureCapture") (autoDeps := false)
For a live nonpersistent object, decrementing by less than its
count changes the count in the header and preserves memory size
and every byte outside the header. Capture reads therefore agree.
:::

:::proof "closure-target-decbytes"
Induct on the decrement amount. Every intermediate update keeps
a positive count, so no release can disturb the payload.
:::

:::theorem "closure-target-updateslots" (parent := "execution") (uses := "closure-target-pair, closure-target-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_run_inc_slot_tail, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_run_dec_slot_tail") (autoDeps := false)
The retained increment and decrement indices execute the concrete
host step with an arbitrary caller stack suffix at every fuel.
:::

:::proof "closure-target-updateslots" (uses := "closure-target-runtime")
Resolve the import and match its one argument and empty result
against the host step.
:::

:::theorem "closure-target-callslots" (parent := "execution") (uses := "closure-target-pair, closure-target-physical, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_run_projPartial_tail, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_run_projMatch0_tail, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_run_projMatch1_tail, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_run_projField_tail") (autoDeps := false)
The partial application, both matches and the field projection use
their retained import slots. Each consumes one word and returns
one word above the unchanged stack suffix.
:::

:::proof "closure-target-callslots" (uses := "closure-target-retainedslots")
Look up each runtime import at its relocated index and evaluate
the host branch of the interpreter.
:::

:::theorem "closure-target-countframe" (parent := "execution") (uses := "closure-target-pair, closure-target-physical, closure-target-runs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_count_run_inv, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_count_run_host_inv, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_count_run_preserves_frame, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.countRuns_filteredPhysical_preserves_frame") (autoDeps := false)
A successful sequence of scheduled count calls preserves both
global stores, the external implementation, the heap cursor, both
closure tables and the saved application.
:::

:::proof "closure-target-countframe"
Invert a successful call to recover the concrete host invocation.
The host only replaces the heap. Compose these frame properties
along the sequence.
:::

:::theorem "closure-target-scheduled" (parent := "execution") (uses := "closure-target-pair, closure-target-runs, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_run_counts") (autoDeps := false)
Suppose the single updates refine their count changes and preserve
the cursor and first capture. The retained call sequence runs at
every fuel, reaches the scheduled owner count and preserves the
same cursor and capture.
:::

:::proof "closure-target-scheduled" (uses := "closure-target-retainedslots")
Induct on the correspondence between updates and call indices.
Balance supplies the strict bound needed at each step.
:::


# The consuming match and the returned word
%%%
tag := "filtered-return"
%%%

:::theorem "closure-target-matches" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_closureMatches_zero_miss, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_closureMatches_one_hit") (autoDeps := false)
The zero-capture test misses without changing the store. The
one-capture test succeeds, consumes an owner and records a related
application for the projection.
:::

:::proof "closure-target-matches" (uses := "closure-origin-liveheader")
Use the live closure and its descriptor to compute both matcher
results. Retain the application and the frame of the successful
consuming step.
:::

:::theorem "closure-target-snapshot" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureMatchesStep_singleTObject_snapshot, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureProjStep_singleTObject_of_match") (autoDeps := false)
With a single tagged capture descriptor, a successful consuming
match copies the stored word into the application. The following
field projection returns those exact bits, even for the last owner.
:::

:::proof "closure-target-snapshot"
Invert the successful match and decode the singleton capture from
the pre-consumption heap. Read the saved application after the
match.
:::

:::theorem "pap-source-snapshot" (parent := "execution") (uses := "semantic-value-at-abi, physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.semantic_projection, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.snapshot_field") (autoDeps := false)
A successful match saves the captured lanes. Given a related snapshot
and a capture typed at the formal parameter kind, projection at the
emitted kind returns the very lane saved at that index. Its physical
value represents the capture at the formal kind.
:::

:::proof "pap-source-snapshot"
The snapshot relates the lane at its stored kind. Classify the same
source value at both kinds. The stored kind supports the projection
that the compiler emits, even when the formal kind is more precise.
Read the indexed lane and transport its representation using the
formal type. The closure header may already have been released.
:::

:::theorem "closure-target-field" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureProj_field_of_application") (autoDeps := false)
The related application also supplies a projection step whose
result represents the original left argument.
:::

:::proof "closure-target-field" (uses := "pap-source-snapshot")
Specialize the saved projection to the first tagged operand. The
host failure channel is already clear.
:::

:::theorem "closure-target-post" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_consumed_executionState, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_answer_physicalValueRel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_consumed_returnPost") (autoDeps := false)
The frame of the consuming step restores the execution invariant.
Selecting between the represented capture and the right argument
establishes the return relation for every caller suffix.
:::

:::proof "closure-target-post"
Transport the runtime relation and the unchanged store components.
Split on the selector to identify the source answer.
:::

:::theorem "closure-target-readback" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_consumed_stored_capture_at, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_run_end_state_at") (autoDeps := false)
At the allocated address the last owner leaves a dead object.
Otherwise the live closure has one fewer owner and its stored field
still reads back the left tag. The input and result words decode
in the final heap.
:::

:::proof "closure-target-readback" (uses := "named-entry-pairread, named-entry-pairheader, named-entry-pairstored")
Identify the address by location zero. Apply the consumed-header
cases and read the payload only in the live case.
:::

:::definition "closure-target-trace" (parent := "execution") (uses := "closure-target-runs") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ProjectionTrace") (autoDeps := false)
A projection trace records the intermediate stores, the exact
captured word, the update calls, and both matcher results. The
field read returns the captured word from the final store.
:::

:::theorem "closure-target-identity" (parent := "execution") (uses := "closure-target-pair, closure-target-physical, closure-target-tape, closure-origin-indices, closure-target-trace") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_run_ready") (autoDeps := false)
Given represented inputs, resolved hosts, the projection tables
and forty bytes of reserve, the filtered export returns the exact
selected word at fuel four and above. Smaller budgets exhaust.
The saved capture retains the first word for either selector.
:::

:::proof "closure-target-identity" (uses := "closure-target-cutoff, closure-target-allocation, closure-target-steps, closure-target-raw, closure-target-incbytes, closure-target-decbytes, closure-target-updateslots, closure-target-callslots, closure-target-countframe, closure-target-scheduled, closure-target-matches, closure-target-snapshot, closure-target-field, closure-target-post, named-entry-warmread, closure-origin-liveheader")
Follow the capture bytes across the balanced updates into the
saved application. Compare the exact and relational field reads
by determinism. Supply the actual host runs to the fuel calculation.
:::

:::theorem "closure-target-returns" (parent := "execution") (uses := "closure-target-pair, closure-origin-trial, named-entry-tagpair") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_projection_returns") (autoDeps := false)
For either selector and any balanced schedule, one lowering,
adaptation and host resolution works for every pair of 64-bit tags
and either sharing choice. The filtered Talos export preserves the
caller’s suffix and returns the selected physical word. Source fuel
is the schedule length plus eight and target fuel is four.
:::

:::proof "closure-target-returns" (uses := "closure-target-sourcefuel, closure-target-accepted, closure-target-prepare, closure-target-identity, closure-target-readback, closure-origin-word, source-run-fuel-threshold, source-run-resume")
Apply the general completion and exhaustion criteria to the source
trace. Choose the module before the input tags. Deterministic adaptation
identifies its code with the code used for the chosen inputs. Prepare
the two words, run the export and inspect the consumed header and
both surviving tag representations. The interpreter uses natural
indices. Binary encoding is outside this claim.
:::


# What changes under relocation?
%%%
tag := "ordinary-relocation"
%%%

:::theorem "closure-target-ordinary" (parent := "execution") (uses := "closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.physicalModule_findExport_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.physicalModule_run_main_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.physicalModule_run_main_outOfFuel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.physicalModule_callee_run, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.physicalModule_callee_run_zero") (autoDeps := false)
The ordinary caller and its projection sit immediately after the
imports, with the projection first. Their entry and return rules
are the same as for the shorter module.
:::

:::proof "closure-target-ordinary" (uses := "closure-target-entrylaw, closure-target-calleelaw")
Instantiate the two internal function rules at the ordinary import
count and inspect the main export.
:::

:::theorem "closure-target-suffix" (parent := "execution") (uses := "closure-target-pair, closure-origin-family, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.symbolicModule_imports_size_eq_pairModule_add_four, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.scheduleIndices_main_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.symbolicModule_suffix_import_slot_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.main_indices_disjoint_visited") (autoDeps := false)
Four ordinary import slots lie beyond the filtered table. They
are exactly the two matchers, partial application and field read
for the unused entry branch. None occurs among the visited indices.
:::

:::proof "closure-target-suffix" (uses := "closure-target-domain, closure-target-trailing")
Read the final four operations in order. Use uniqueness of the
operation indices and the characterization of the filtered domain.
:::

:::theorem "closure-target-agreement" (parent := "execution") (uses := "closure-target-physical, closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_imports_isPrefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_imports_getElem?_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredHosts_env_funcs_getElem?_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredHosts_env_funcs_isPrefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredPhysical_run_import_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.run_import_slot_env_congr") (autoDeps := false)
The filtered import list and its resolved host functions are
prefixes of the ordinary lists. Calling a retained import on the
same store and stack yields identical results in both modules.
:::

:::proof "closure-target-agreement" (uses := "closure-target-resolved")
Identify the declaration and host function at each retained
index. An imported call depends on that single host slot, even
when it fails.
:::

:::theorem "closure-target-compiled" (parent := "execution") (uses := "closure-origin-family, closure-origin-physical, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_scheduleIndices_unique, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_schedule_checked_compilation, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pap_schedule_compilation_equations") (autoDeps := false)
Any witness to the scheduled indices gives the exact ordinary code
produced by checked compilation. Host resolution succeeds for the
same symbolic module.
:::

:::proof "closure-target-compiled" (uses := "closure-origin-physicalgap, closure-origin-physicalvalid")
The call lookups determine all fixed slots and every entry of the
update list. Use uniqueness to identify the accepted code.
:::

:::theorem "closure-target-initial" (parent := "execution") (uses := "closure-target-physical, closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ordinary_initialStore_eq_filtered_updated, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ordinary_initialStore_functionIds_ne_filtered") (autoDeps := false)
Filtering changes two parts of the initial store. The ordinary
dispatch table also names the entry function, and the ordinary
function id list has four additional elements. All other fields
agree.
:::

:::proof "closure-target-initial" (uses := "closure-target-suffix, closure-target-tables, closure-origin-tables")
Compute both initial stores. The function id list ranges over
imports and internal functions, so the two lengths differ.
:::


# Transporting the execution trace
%%%
tag := "projection-trace-transport"
%%%

:::theorem "closure-target-allocateid" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.allocateClosure_eq_of_closureTargetId_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.partialApplyStep_redispatch_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureTargetId_append_of_ok") (autoDeps := false)
Appending dispatch entries preserves previously resolved target
ids. Partial application therefore allocates the same bytes,
including the target id, when the dispatch table grows. The
function id list can change independently.
:::

:::proof "closure-target-allocateid" (uses := "closure-origin-applystep")
Follow name resolution through the original prefix. The allocator
only consults dispatch to obtain the target id.
:::

:::theorem "closure-target-metadata" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureDispatchLookup_ext_of_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.readClosureMetadata_of_dispatchLookup_ext, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.readClosureMetadata_of_dispatchPrefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projectClosureCapture_of_dispatchLookup_ext") (autoDeps := false)
If all previously defined lookups agree, each successful closure
metadata read still succeeds with the same result. This also
preserves a successful projection from a live closure.
:::

:::proof "closure-target-metadata"
Use the target id in the stored header to recover the same name.
Descriptors and capture bytes remain unchanged.
:::

:::theorem "closure-target-matchlift" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureMatches_redispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.takeClosureApplication_redispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureMatchesStep_return_inv, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureMatchesStep_redispatch") (autoDeps := false)
Preserving the metadata reads suffices to replay a successful
matcher, including the consuming branch that saves an application.
:::

:::proof "closure-target-matchlift"
Invert the match. The hit reads the same captures and performs
the same release or decrement. A miss never consumes the object.
:::

:::theorem "closure-target-fieldlift" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureProjStep_return_eq_clearFailure_and_transfer, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureProjStep_trap_transfer_of_closureApplication_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureProjStep_return_redispatch") (autoDeps := false)
Stores with the same saved application give the same projection
result or the same failure for equal arguments, independent of the
heap, dispatch table and function ids.
:::

:::proof "closure-target-fieldlift"
Evaluate the projection from the snapshot. It clears an earlier
failure, then returns the selected lane or records the new fault.
:::

:::theorem "closure-target-countlift" (parent := "execution") (uses := "closure-target-physical, closure-target-runs, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.incrementStep_return_closureDispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.decrementStep_return_closureDispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.countRuns_filteredPhysical_lift_redispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_count_step") (autoDeps := false)
A count step commutes with changing dispatch and function ids.
A filtered update sequence transfers to any caller implementing
the indicated single steps on the changed stores.
:::

:::proof "closure-target-countlift" (uses := "closure-target-retainedslots, closure-target-countframe")
Recover each concrete update from the successful import call.
The checked updates use the heap and descriptors. Apply the
single-step premise in order, preserving repeated calls.
:::

:::definition "closure-target-relocate" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.relocateStore") (autoDeps := false)
Relocation replaces the dispatch table and function ids. It
keeps the whole runtime, saved application, globals, failure
state and external implementation.
:::

:::theorem "closure-target-extend" (parent := "execution") (uses := "closure-target-trace, closure-target-relocate, closure-target-physical, closure-target-tape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ProjectionTrace.extend") (autoDeps := false)
A successful filtered projection trace remains a trace
after appending any dispatch entries and replacing the list of
function ids. The final store changes by the same relocation.
:::

:::proof "closure-target-extend" (uses := "closure-target-allocateid, closure-target-metadata, closure-target-matchlift, closure-target-fieldlift, closure-target-countlift, closure-origin-applystep, closure-origin-allocfacts")
The successful capture itself supplies the target ID. Replay the
allocation with this ID, then lift the count sequence. The count
steps retain dispatch, so the lookup extension still applies to
both matches. Read the captured word from the saved application.
:::

:::theorem "closure-target-replay" (parent := "execution") (uses := "closure-target-trace, closure-target-physical, closure-target-tape, closure-origin-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ProjectionTrace.ordinary") (autoDeps := false)
A filtered trace determines execution of the ordinary caller
from the same store. Only the retained prefix of the ordinary
host environment matters.
:::

:::proof "closure-target-replay" (uses := "closure-target-agreement, closure-target-suffix, closure-target-domain, closure-target-callslots, closure-target-ordinary, closure-target-body, closure-target-transfercounts")
Transfer every visited call and the sequence of count updates.
Apply the common body calculation with the ordinary callee index
and the longer fallback.
:::

:::theorem "closure-target-equivalence" (parent := "execution") (uses := "closure-target-pair, closure-target-relocate, closure-origin-trial") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_equivalence") (autoDeps := false)
Both compiler paths return the exact same word at fuel four and
above and exhaust below four. For all tag pairs and both sharing
choices the final stores agree after relocation, including all
linear memory and the saved application. Even the shorter host
environment suffices to run the ordinary caller.
:::

:::proof "closure-target-equivalence" (uses := "closure-target-accepted, closure-target-compiled, closure-target-agreement, closure-target-initial, closure-target-prepare, closure-target-identity, closure-target-extend, closure-target-replay, closure-target-ordinary, closure-target-suffix")
Choose the modules before the inputs. Prepare the same two words
in both initial stores, lift the filtered trace to the ordinary
tables and replay it. The return relation observes unchanged
runtime data. No bound on the number of imports is needed for
the interpreter.
:::


# Which tests survive filtering?
%%%
tag := "pap-filtered-rows"
%%%

:::definition "closure-target-rowtest" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.keepRow") (autoDeps := false)
Inspect a two-instruction guard ending in a closure match. Keep the
row when the tested name occurs in the selected array. Reject any
other form of guard.
:::

:::theorem "closure-target-rowfilter" (parent := "execution") (uses := "closure-target-rowtest, closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.keepRow_matcher, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.keepRow_of_mem_compileClosureCandidatesForTarget, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidateRows_filtered_eq_filter_keepRow") (autoDeps := false)
Filtering the declarations before generating candidate rows has
exactly the same effect as filtering the rows by the tested name.
Order and multiplicity agree, even with repeated names.
:::

:::proof "closure-target-rowfilter" (uses := "closure-target-guard")
Every row generated for one declaration tests its name. Keep or
drop the entire block, then distribute the filter over concatenation.
:::

:::theorem "closure-target-rowcode" (parent := "execution") (uses := "closure-target-rows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filteredClosureCandidateRows_eq_filteredCases_map_source, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.instructions_compileClosureDispatch_filteredCases") (autoDeps := false)
Suppose the executable cases project to the ordinary rows and the
row filter picks exactly the filtered expansion. With both local
indices resolved, adapting the filtered dispatch yields the chain of
retained cases followed by the same result load.
:::

:::proof "closure-target-rowcode"
Commute projection with filtering by evaluating the guard of each
case. Apply the instruction adaptation rule to the resulting list.
:::

:::theorem "closure-target-rowexact" (parent := "execution") (uses := "closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileClosureCandidateAt_eq_some_of_mem_target_matcher, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_branch_mem_compileClosureCandidatesForTarget_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.targetRow_branch_unique_of_matcher") (autoDeps := false)
Fix a declaration, its parameter kinds and a capture count. A branch
with this matcher exists exactly for a nonempty argument list that
fits the remaining parameters and is Lean-compatible with their kinds,
provided the result check also succeeds. A partial application needs
an object-like result. Saturation needs a compatible declaration
result. For this declaration and count the branch is unique.
:::

:::proof "closure-target-rowexact" (uses := "closure-target-guard, closure-origin-admission")
Read the count back from the matcher. Reconstruct the candidate at
that index in each of the two allowed cases. Determinism of candidate
construction fixes the branch.
:::

:::theorem "closure-target-rowunder" (parent := "execution") (uses := "closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.underapplied_row_mem_iff") (autoDeps := false)
For a strict underapplication with nonempty arguments, the complete
row is determined by argument compatibility and an object-like
result. It loads the saved fields, evaluates the arguments, allocates
the longer partial application and stores it in the result local.
:::

:::proof "closure-target-rowunder" (uses := "closure-target-guard")
Invert membership and identify the count and parameter kinds. Use
the strict inequality to reduce the candidate compiler to its
partial application branch in both directions.
:::

:::theorem "closure-target-rowexcess" (parent := "execution") (uses := "closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidateRow_bounds_of_mem_list, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidateRow_not_mem_of_overapplication_list, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidates_all_unmatched_of_overapplication_list") (autoDeps := false)
Every emitted row has space for its arguments. If the live closure
and the application together exceed its arity, every executable test
in a chain for those argument kinds misses.
:::

:::proof "closure-target-rowexcess" (uses := "closure-target-guard")
A successful test at a related address fixes the arity and capture
count. The row bound at these indices contradicts overapplication.
:::

:::theorem "closure-target-rowmatch" (parent := "execution") (uses := "closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidate_matched_ne_zero_iff_sourceMatcher, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_closureCandidate_matched_ne_zero_iff_of_decls, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_closureCandidate_matched_ne_zero_iff") (autoDeps := false)
At a related live closure, an executable test succeeds exactly when
its guard names that closure with its arity and capture count. Hence
a list representing a declaration expansion contains a hit exactly
when some declaration emits that guard.
:::

:::proof "closure-target-rowmatch"
Compute the match using the shared dispatch and descriptor tables.
Pass through the projection of executable cases and membership in
the concatenated rows in both directions.
:::

:::theorem "closure-target-rowselection" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidates_filter_selection_of_refines, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidates_find?_filter_eq_of_refines") (autoDeps := false)
If the live name is retained, both chains miss together or select
the same first matching case. In the latter case the shorter prefix
is exactly the retained part of the original failed prefix.
:::

:::proof "closure-target-rowselection"
Work from the head. Any positive match must test the live name and
therefore survives. A failed head can be removed or retained without
changing the first success.
:::


# Execution up to the selected body
%%%
tag := "pap-dispatch-paths"
%%%

:::definition "closure-target-frames" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dispatchFrames") (autoDeps := false)
The first test saves the caller's continuation. Every subsequent
test saves an empty continuation above it. With zero tests the
continuation stays on the running tape.
:::

:::definition "closure-target-comparison" (parent := "execution") (uses := "closure-target-frames") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.DispatchComparison") (autoDeps := false)
Compare two finite executions from the same store and locals. Both
take three structured transitions per test, and the second executes
at most as many tests. A hit reaches a common selected body and
store. A miss reaches the unreachable instruction in the initial store.
The enclosing labels record the tests taken by each execution.
:::

:::theorem "closure-target-misspath" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredWasmResolvedClosureCandidateChainAllMissFinitePath") (autoDeps := false)
If every candidate misses, a resolved chain reaches the unreachable
instruction after exactly three structured transitions per candidate.
This includes the empty chain.
:::

:::proof "closure-target-misspath"
Execute the load, matcher call and conditional for each failed test.
The first label saves the suffix and the remaining labels save empty
tapes. None of the failed tests changes the store.
:::

:::theorem "closure-target-hitcost" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.list_length_eq_filter_add_filter_not, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papClosureDispatchHitPrefixStepCount_eq_filtered_add_dropped, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papClosureDispatchHitPrefixStepCount_lt_iff") (autoDeps := false)
Dropping failed tests before a selected case saves three transitions
per removed test on the way into its body. The saving is strict
exactly when at least one such predecessor is removed.
:::

:::proof "closure-target-hitcost"
Partition the failed prefix into the retained and discarded tests.
Compare the two prefix lengths after counting the common hit.
:::

:::theorem "closure-target-hitpath" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papClosureDispatchSimultaneousHitPrefixFinitePaths") (autoDeps := false)
Given a failed prefix and a successful next test, the original
chain and the chain with filtered prefix and suffix enter the same
body in the same store with the computed step difference.
:::

:::proof "closure-target-hitpath" (uses := "closure-target-hitcost")
Run the selection rule twice. Filtering preserves failure of every
predecessor. Count the enclosing labels separately for each run.
:::

:::theorem "closure-target-resumecost" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resolvedClosureCandidateChain_resumeFinitePath, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resolvedClosureCandidateChain_filtered_costComparison") (autoDeps := false)
Suppose the selected body falls through with the same locals, store
and stack in the same number of steps under both label stacks.
Resuming the caller then saves four structured transitions per
removed predecessor. The two body executions are explicit premises.
:::

:::proof "closure-target-resumecost" (uses := "closure-target-hitcost")
Compose entry, body and label exit. Each failed predecessor also
contributes one label to exit on the way back to the caller.
:::

:::theorem "closure-target-compare" (parent := "execution") (uses := "closure-target-comparison") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compare_dispatch") (autoDeps := false)
For a retained live closure in a related store, the two resolved
chains satisfy the comparison whenever the hit criterion describes
existence of a positive test. The selected case is the first hit in
the original list.
:::

:::proof "closure-target-compare" (uses := "closure-target-rowselection, closure-target-hitpath, closure-target-misspath")
Split on the common selection. Use the miss path twice if no case
matches. Otherwise compare the two prefixes up to the chosen body.
:::


# At a reachable application
%%%
tag := "pap-reached-dispatch"
%%%

:::theorem "closure-target-focused" (parent := "execution") (uses := "closure-origin-site, core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dispatch_focus") (autoDeps := false)
At an aligned, focused variable application in the ordinary context,
suppose two source steps stage an invocation and transfer control.
These steps determine a live address, the local indices, the compiled
and adapted code, and the source closure consumption. The result
does not require saturation.
:::

:::proof "closure-target-focused" (uses := "closure-origin-stage, closure-origin-invocation, closure-origin-site")
Split the adapted let at its result store. Invert staging and
invocation, recover the compiled site and read the closure address
from the related local.
:::

:::theorem "closure-target-ingress" (parent := "execution") (uses := "closure-target-candidates, closure-origin-host, named-source-entry, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.stateOrigin_targets_of_execSteps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.takeClosure_of_closureHeap_targets") (autoDeps := false)
Start a supported program in an empty runtime with enough arguments
and a host that injects no closures. At any reached state a successful
closure take identifies a retained declaration of the right arity
with strictly fewer captures than parameters.
:::

:::proof "closure-target-ingress" (uses := "closure-target-coverage, closure-origin-coverage, closure-origin-core, external_resumption, closure-origin-take")
Propagate origin along the execution using coverage of the scanned
sites. Invert the take and find the declaration in the filtered array.
:::

:::theorem "closure-target-adaptcases" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureMatchesCall_of_pipeline, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.saturatedClosureCandidateAdapterResolver_of_pipeline") (autoDeps := false)
Successful adaptation and host resolution provide the matcher call
contracts and a resolver for the candidate rows at a compiled site.
:::

:::proof "closure-target-adaptcases"
Identify each imported matcher in the resolved environment. Apply
the compiler's static candidate rule using the independence of
argument code from surrounding labels.
:::

:::theorem "closure-target-executable" (parent := "execution") (uses := "closure-origin-site") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureDispatch_executableCandidates_of_adaptedDispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureDispatch_executableCandidates_of_compiled") (autoDeps := false)
With a candidate resolver, related live cell, aligned tables and
capacity for retaining shared captures, a successful source take
determines executable cases. Their projected rows are the generated
ones and their chain followed by the result load is the adapted code.
:::

:::proof "closure-target-executable" (uses := "closure-origin-instructions")
Apply the resolver to the site. Execute its adapter cases in the
related store and use determinism of instruction adaptation.
:::

:::definition "closure-target-selectedsite" (parent := "execution") (uses := "closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.selectSite, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.selectContext") (autoDeps := false)
Choose a new candidate table for a call site. An absent filter restores
the whole declaration list. A list of names keeps the matching rows in
declaration order. Local lookup, compiled arguments and evaluated values
stay fixed.
:::

:::theorem "closure-target-sitecode" (parent := "execution") (uses := "closure-target-selectedsite") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileLetValue_selectSite") (autoDeps := false)
Compiling the original let value with that table yields
dispatch on the same argument code and kinds.
:::

:::proof "closure-target-sitecode"
Unfold compilation using the restricted site's lookup and
nonempty argument list.
:::

:::definition "closure-target-transport" (parent := "execution") (uses := "closure-target-selectedsite") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.selectResolution, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.unselectResolution") (autoDeps := false)
Transport a resolution from the ordinary context when the filter
covers all live closure names. In the other direction forget the
restriction using membership in the original declaration array.
:::

:::theorem "closure-target-siteresolution" (parent := "execution") (uses := "closure-target-selectedsite") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resolution_iff_selectSite, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resolution_iff_selectSite_of_closureOrigin") (autoDeps := false)
With coverage of live names, resolution exists in the restricted
context exactly when it exists in the ordinary one. The heap origin
invariant supplies this coverage.
:::

:::proof "closure-target-siteresolution" (uses := "closure-target-transport")
Transport the witness in each direction. For a live closure read
membership from its origin.
:::

:::theorem "closure-target-reached" (parent := "execution") (uses := "closure-target-candidates, closure-target-selectedsite, closure-target-comparison, closure-origin-host, named-source-entry, finite_machine_steps, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.reachable_dispatch") (autoDeps := false)
At a reachable focused application, replace the ordinary dispatch
by the one selected from the program's partial applications. Assume
source support, enough initial arguments, a host that injects no
closures, local alignment, successful adaptation and resolution,
related tables and room for the captures at the location identified
by the invocation and its successful source take. If two source
steps stage and perform the invocation, resolution is preserved in
both directions. In the same Wasm module both tapes enter the same
first matching body and store or both reach the unreachable instruction.
The filtered execution takes no more tests. This comparison stops
before executing the selected body or the unreachable instruction.
:::

:::proof "closure-target-reached" (uses := "closure-target-focused, closure-target-ingress, closure-origin-capacity, closure-target-adaptcases, closure-target-executable, closure-target-rowfilter, closure-target-rowcode, closure-target-rowmatch, closure-target-siteresolution, closure-target-sitecode, closure-target-compare")
Recover the call from the two source steps and retain its name by
origin. Bound reference counts including repeated captures. Resolve
the ordinary cases and identify the filtered tape by ordered row
filtering. The live matcher criterion and the two finite paths give
the comparison with the same result load and continuation.
:::


# Does the live closure have a branch?
%%%
tag := "pap-live-matcher"
%%%

:::theorem "closure-target-livekinds" (parent := "execution") (uses := "closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.takeClosure_decl_and_paramKinds_of_wasmSupported") (autoDeps := false)
Taking a closure in a supported program under the origin invariant
identifies a retained declaration and a parameter row of the closure's
arity. The capture count lies strictly below that arity.
:::

:::proof "closure-target-livekinds" (uses := "closure-target-ingress, closure-origin-parameters")
Recover the declaration from its live cell. Support gives the
parameter classification with the correct length.
:::

:::theorem "closure-target-liveguard" (parent := "execution") (uses := "closure-target-candidates, closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_candidates_rows_iff_allDecls_of_takeClosure, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_branch_mem_candidates_iff_allDecls_of_takeClosure") (autoDeps := false)
For that live matcher, each specific branch occurs in the filtered
table exactly when it occurs in the full one. In particular either
both tables have a branch or neither does.
:::

:::proof "closure-target-liveguard" (uses := "closure-target-ingress, closure-target-keep")
The successful take supplies a retained name. Apply row membership
to the guard for this name, arity and capture count.
:::

:::theorem "closure-target-liveslice" (parent := "execution") (uses := "closure-target-candidates, closure-origin-matcher, named-source-entry, finite_machine_steps, closure-origin-host") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_branch_mem_allDecls_iff_of_takeClosure, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_branch_mem_candidates_iff_of_takeClosure, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_branch_hit_of_execSteps_takeClosure") (autoDeps := false)
With unique names, test the actual declaration at the actual
capture count. For a reached closure with known parameter kinds,
existence of a hit in either expansion is equivalent to a nonempty
argument row fitting the remaining parameters, compatibility with
that slice and the appropriate result check. The result check
distinguishes partial application from saturation.
:::

:::proof "closure-target-liveslice" (uses := "closure-target-ingress, closure-target-rowexact, closure-target-liveguard")
Use origin along the execution. A successful take gives the live name
and capture count. An emitting declaration with this name must be
the declaration found by lookup. Apply the single-declaration
criterion there, then transfer membership between expansions.
:::

:::theorem "closure-target-exactbranch" (parent := "execution") (uses := "closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.saturated_row_mem_target, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.mem_selected_candidates_iff_saturated") (autoDeps := false)
A resolved saturated call has a branch that loads the saved fields,
evaluates the arguments, calls the declaration and stores its result.
With unique names every branch in the selected table carrying this
guard is exactly that instruction list.
:::

:::proof "closure-target-exactbranch" (uses := "closure-origin-admission, closure-target-guard, closure-target-rowexact")
Refinement gives compatibility at the saturated count. Generate
that candidate and use uniqueness of the owner and of the row at
the chosen count.
:::

:::theorem "closure-target-firstcase" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papResume_selected_properties_of_find?, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papResume_selected_exists_filtered") (autoDeps := false)
At the related live address a resolved saturated call has a first
successful case in its generated expansion. It returns one and has
the resolved function, arity and capture count. Filtering by a set
containing this function selects that same case.
:::

:::proof "closure-target-firstcase" (uses := "closure-target-rowselection, closure-origin-first")
Split the generated chain at the first positive test. The preceding
zeros rule out an earlier selection. The chosen name survives.
:::

:::theorem "closure-target-stuck" (parent := "execution") (uses := "closure-target-comparison") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredWasm_unreachable_no_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredWasm_unreachable_finitePath_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dispatchComparison_miss_irreducible_paths") (autoDeps := false)
On a common miss both paths end at configurations that have no
successor in the structured semantics. Neither has halted with
values. Any finite path starting there has length zero.
:::

:::proof "closure-target-stuck"
Execution of the unreachable instruction cannot fall through. None
of the other step rules applies at that instruction. Use the miss
clause of the comparison, including the zero-test case.
:::


# Which branch does each module enter?
%%%
tag := "pap-typed-dispatch"
%%%

The {bpref "closure-target-reached"}[comparison in one module] permits a
common miss. To rule that out, follow the arguments into the environment
the source callee actually received. To change modules, identify the
function by name and read its numeric indices separately on each side.

There is a reason to check the source premise here. The FIR interpreter
can bind an unused parameter to a value of the wrong kind. The
{bpref "shared-box-controls"}[mismatched projection] still returns its
capture. In the pinned Lean compiler, `ExplicitBoxing` redirects a partial
application to a boxed version when required. In `Tests/CapturedClosureEntry.lean`
the original projection takes two `UInt64` arguments, the closure points
to its boxed wrapper, and the caller boxes the second argument. This
example motivates the premise. Its validity for every final LCNF program
remains open.

:::theorem "closure-target-typedargs" (parent := "execution") (uses := "precise-local-semantics, semantic-binding-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.arguments_of_typed_entry") (autoDeps := false)
Assume a compiled call site with a typed caller environment. Suppose
binding captures followed by supplied arguments to distinct parameters
succeeds, and each resulting binding has its classified parameter kind.
The supplied argument kinds are compatible with exactly the parameter
suffix following the captures.
:::

:::proof "closure-target-typedargs" (uses := "named-entry-arguments, semantic-value-at-abi, closure-origin-evalargs")
Read argument $`i` in the caller. With $`k` captures the binding at
parameter $`k+i` contains the same value. Two kinds of that value are
compatible. This covers erased operands and does not require either
annotation to refine the other.
:::

:::definition "closure-target-directrow" (parent := "execution") (uses := "closure-origin-matcher") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.directRow") (autoDeps := false)
The saturated row tests the function name, arity and capture count.
Its body projects the saved fields, reads the arguments, calls that
declaration and stores the result.
:::

:::theorem "closure-target-typedbranch" (parent := "execution") (uses := "closure-target-directrow, closure-target-candidates, closure-origin-payload, precise-local-semantics, semantic-binding-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.typed_saturated_branch") (autoDeps := false)
Start from a payload with origin for the scanned names and a binding
of the captures followed by the supplied values to the callee environment.
Assume the typed caller and callee bindings above, distinct parameter
identifiers, a known parameter row, and object-family kinds for the
callee result and the receiving local. The selected declaration is
retained and emits the direct row at the actual capture count.
:::

:::proof "closure-target-typedbranch" (uses := "closure-target-order, closure-target-typedargs, closure-target-guard")
Origin recovers the retained name and arity. The binding fixes
the argument count. Use the suffix compatibility and the result kinds to construct
the candidate at that count.
:::

:::definition "closure-target-directbody" (parent := "execution") (uses := "concrete-runtime-relation, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Matched, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.EntersDirectBody") (autoDeps := false)
For each successfully lowered, adapted and host-resolved module,
assume the numeric dispatch for this site, a related store with the
module's tables installed, the mapped closure and local slots, and
no pending failure. Its header resolves through the installed table.
The successful match saves the captured values and relates the
resulting store to the source after taking the closure application.
A finite structured path enters the body containing the adapted operands,
the internal function call and the result store. The path accommodates
arbitrary caller operands, further instructions and enclosing frames.
:::

:::theorem "closure-target-relocated" (parent := "execution") (uses := "closure-target-directbody, closure-target-selectedsite, closure-target-scan, precise-local-semantics, semantic-binding-at-abi, closure-origin-room, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.typed_dispatch") (autoDeps := false)
Fix the source take, internal declaration and typed parameter binding.
Assume unique declaration names and room to retain every captured alias.
For any lowering with {bpref "closure-origin-sites"}[site coverage], the
adapted dispatch enters the direct body for the same declaration and
capture split. Ordinary lowering and filtering by the scan are two
instances. Each may use a different header ID, matcher import, function
index and number of failed tests.
:::

:::proof "closure-target-relocated" (uses := "closure-target-typedbranch, closure-origin-capacity, closure-target-adaptcases, closure-target-executable, closure-target-rowmatch, closure-target-rowselection, closure-target-rowexact, closure-target-coverage")
The declaration belongs to the full table. With a filter,
{bpref "closure-target-coverage"}[coverage] keeps its name. Construct
the executable candidate list in that module. The generated
row rules out an all-zero list. The first successful matcher identifies
the live declaration. Unique names and uniqueness at this capture
count determine its body. Invert adaptation to recover the import
and internal call, then execute the failed tests and the successful
one. The host refinement for that same hit identifies its store and
snapshot. The remaining instructions sit in the saved labels.
:::

This result assumes a related store on each side. It stops before
the capture reads execute. The {bpref "pap-source-compiled"}[named transfer]
below constructs these stores. For receiver arguments drawn from the
new box or erased slots it also enters the adapted function.
The callee return and continuation remain separate tasks. The test `Tests/RelocatedEntry.lean` exercises the
whole return on a shared box with a saved release and unbox.

# Where do the callback's argument types come from?
%%%
tag := "pap-source-callback"
%%%

The {bpref "closure-target-relocated"}[dispatch theorem for covering filters]
asks for the type of every binding in the callee. A successful call
alone cannot supply that information. Change the type of an unused
parameter and the source can still return its first argument.

Consider one route through the machine. The enclosing function boxes
a number and partially applies a projection to it. A named function
receives the closure, boxes another number and calls the closure.
The local type of either box can be `tobject`, which also admits
tagged values. The boxed projection needs two heap references.
What establishes that stronger fact is the operation that made each box.

:::definition "pap-source-operands" (parent := "execution") (uses := "core_step_function, source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandProducer, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandHeap") (autoDeps := false)
At each let, evaluate the actual operation, bind its result and
continue. The newest binding takes precedence. Classify a box by
the value the interpreter produced. The same source type can give
a tagged immediate or a heap reference on different inputs.

Both prefixes allow immediate constructors, small natural literals,
machine literals and boxes. The caller may also allocate constructors
with storage. In the receiver the physical replay below accounts for
scalar allocations only.
:::

:::theorem "pap-source-values" (parent := "execution") (uses := "pap-source-operands, precise-local-semantics, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandProducer.effect, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.extend, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.values, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandProducer.allocation, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.asPreparation, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.trace") (autoDeps := false)
The producer steps extend a typed environment and give a source
execution with one step per let. Successful argument evaluation
therefore yields values of the expected kinds whenever the inferred
kinds refine them in order.
:::

:::proof "pap-source-values"
Invert the evaluation. Each producer either returns an immediate
without changing the runtime or allocates one fresh cell. Extend
the environment one binding at a time and read the arguments there.
A void formal still requires an erased source value even if lowering
would discard the original operand.
:::

:::definition "pap-source-capture" (parent := "execution") (uses := "pap-source-operands, semantic-value-at-abi, core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.SourceEntry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.SourceEntry.locals, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.bound, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.LivePap") (autoDeps := false)
Begin at an internal declaration with typed inputs and an actual
parameter bind. After the producer steps a partial application
supplies a proper prefix of the target's effective parameter row.
Check the raw operands against that prefix. Track one live cell
by its address, function name, arity and captured values. Its address
must lie below the next allocation.
:::

:::theorem "pap-source-allocate" (parent := "execution") (uses := "pap-source-capture, precise-local-semantics, core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.SourceEntry.caller, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.allocate") (autoDeps := false)
The input bind types the enclosing environment. The partial application
steps to its continuation with the new reference bound, the closure
live at the allocation address and its captures typed at the prefix.
This includes zero captures.
:::

:::proof "pap-source-allocate" (uses := "precise-call-entry, pap-source-values")
Read the enclosing parameters at their effective kinds. Apply the
operand rule and use the evaluated length to justify allocation.
The new cell is first in the heap, so its lookup needs no condition
on older cells.
:::

:::definition "pap-source-hop" (parent := "execution") (uses := "pap-source-capture, core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Pass, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.parameter, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.entry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Retention") (autoDeps := false)
Pass this reference directly or retain it first. A named call passes
the variable at a specified argument position. The receiver is
internal, has distinct parameter identifiers and binds the whole
evaluated row. Check all named arguments against the receiver's
effective kinds, including the new reference.
:::

:::theorem "pap-source-forward" (parent := "execution") (uses := "pap-source-hop, pap-source-operands, named-entry-internal, precise-local-semantics") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.LivePap.prepare, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.LivePap.retain, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.caller, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.transfer, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Pass.heap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Retention.transfer, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.frame") (autoDeps := false)
The named entry has a typed environment. Further producer steps
that leave the selected parameter unshadowed preserve its lookup
and the exact live payload. There is a source execution from the
enclosing entry to this point.
:::

:::proof "pap-source-forward" (uses := "pap-source-allocate, pap-source-values, named-entry-arguments, closure-origin-entry, precise-call-entry, closure-origin-evalargs")
Read the argument at its original position, then read back the same
position after binding the receiver's parameters. The retain changes
only metadata. Each later allocation is above the recorded address.
Combine the source steps and carry the captured prefix forward.
:::

:::definition "pap-source-callback" (parent := "execution") (uses := "named-entry-internal") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.CallbackSource, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeReceiver") (autoDeps := false)
The callback starts in the body of the selected declaration. Its
parameters bind the actual argument row, and the receiver has saved
a bind frame. Resuming installs the returned value in the receiver's
environment, restores its join points and continues with the runtime
left by the callback.
:::

:::theorem "pap-source-enter" (parent := "execution") (uses := "pap-source-hop, pap-source-operands, named-entry-internal, semantic-value-at-abi, pap-source-callback") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.LivePap.take, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.enter") (autoDeps := false)
Supply a nonempty row whose kinds refine the remaining formals.
Suppose the indirect call through the selected parameter pushes
its bind frame and enters code without adding another frame.
The callback receives the captures first and the supplied values
second. The whole row has the declaration's effective kinds and
binds to the observed environment. The take yields the runtime at
that same code entry, even when it destroys the closure.
:::

:::proof "pap-source-enter" (uses := "pap-source-forward, pap-source-values, closure-origin-invocation, closure-origin-saturation, closure-origin-take")
Identify the payload by the live cell immediately before the take.
The last owner may release the cell. The unchanged frame stack
rules out excess application. Read the suffix at the call site and
join the two slices at the capture count.
:::

:::theorem "pap-source-site" (parent := "execution") (uses := "pap-source-capture, closure-origin-payload, closure-target-scan") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.occurrence, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.pointwise") (autoDeps := false)
The captured payload has origin for the scanned names, even with
unrelated live closures on the incoming heap.
:::

:::proof "pap-source-site" (uses := "closure-target-coverage, closure-origin-sites")
Lift the partial application through each producer let to the enclosing
declaration. Its body witnesses membership in the scan. The source lookup
and the number of evaluated arguments supply the remaining facts.
:::

:::theorem "pap-source-dispatch" (parent := "execution") (tags := "conditional") (uses := "pap-source-hop, pap-source-operands, named-entry-internal, closure-target-directbody, closure-target-selectedsite, closure-target-scan, precise-local-semantics, pap-source-callback, closure-origin-room, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.source_dispatch") (autoDeps := false)
At this source call assume a matching compiled site, typed caller
locals, unique declaration names and distinct callback parameters.
Require object-like result kinds at the declaration and call site.
Then the source reaches the observed entry with the entire argument
row typed at the callback's formal kinds. Keep the binding and the
take fixed as the lowering changes. Require site coverage and
{bpref "closure-origin-room"}[space to retain the captures]. Given its
adapted code and related store, each module enters the direct body
for the same function and capture count.
:::

:::proof "pap-source-dispatch" (uses := "pap-source-enter, pap-source-site, precise-call-entry, closure-origin-kind, closure-target-relocated")
Recover origin at the allocating site and identify the payload at the
take. Use the successful bind to type the actual callback environment.
Distinct parameter names make the type lookup at each index exact.
This supplies every callee binding required by the dispatch theorem.
:::

In `Tests/PapSource.lean` the closure is the second argument of the
named call. An erased slot precedes the captured box. The test also
puts a competing same-arity closure first and checks both shared and
last-owner consumption. Separate executions check a return value and
a saved stack suffix. The theorem ends at entry. It does not build
either store, establish that a call must succeed, or prove a return.
Host-provided closures and longer chains require other arguments.

## Which closure reaches a shared helper?

In `Tests/CapturedClosureEntry.lean` two callers share the same compiled
`grow` and `applyU`. One passes `right` with one of three positions fixed.
The other passes `skip` with three of five positions fixed, including
two erased proofs. Each leaves two arguments for `grow` and one for
`applyU`. One returns the final argument and the other returns the first.
The helper can share an arity check. Execution still needs the particular
target and its captures.

:::theorem "pap-source-shape" (parent := "execution") (uses := "pap-source-hop, pap-source-operands, closure-remaining-arity") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.findClosureShape?_seedClosureShapes_getElem, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.transferShape, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.readyFlow") (autoDeps := false)
At a named call, initialize parameter shapes from the actual arguments.
The selected parameter receives the allocation's exact descriptor.
Suppose the receiver body passes the local check with just that parameter
known, using any descriptor of equal remaining arity. After producer
steps that leave the parameter unshadowed, its lookup still gives the
original descriptor and the residual body passes the check.
:::

:::proof "pap-source-shape" (uses := "unified-reuse-closure-pap-shape, closure-flow-arity")
Follow the allocated binder at the selected argument position.
Distinct parameter names keep later bindings from overwriting that
slot. The actual table extends the single binding in remaining arity.
Transport the body check, then remove each producer's destination
from the table as the producer runs.
:::

:::theorem "pap-source-take" (parent := "execution") (uses := "pap-source-hop, pap-source-operands, core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.applyReceiver, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pushIndirect") (autoDeps := false)
The receiver may retain the closure after evaluating its local
bindings. At a nonempty application through the unshadowed parameter,
the actual operand reads determine the push of the bind frame.
A successful take yields the original function, arity and captures.
:::

:::proof "pap-source-take" (uses := "pap-source-forward, pap-source-enter")
Transport the live cell and the parameter lookup through the call.
Read the payload before taking the reference, even when the take
kills the cell. The lookup and argument evaluation determine the
machine step.
:::

:::theorem "pap-source-underapply" (parent := "execution") (tags := "conditional") (uses := "pap-source-hop, pap-source-operands, closure-remaining-arity, core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.underapply_of_flow") (autoDeps := false)
Under the receiver check above, supply a nonempty evaluated row shorter
than the remaining arity. Given a successful take, the machine reaches
the continuation with a fresh live closure. Its captures append the new
values to the original row. The destination has the corresponding
extended shape and the continuation passes the local check.
:::

:::proof "pap-source-underapply" (uses := "pap-source-shape, pap-source-take, unified-reuse-closure-flow-step")
Identify the checked receiver with the actual parameter. Strict
application updates its fixed count. The machine invokes the partial
application, allocates the enlarged closure and binds the result.
The heap cell and the new descriptor record the same length.
:::

:::theorem "pap-source-flow-dispatch" (parent := "execution") (tags := "conditional") (uses := "pap-source-hop, pap-source-operands, closure-remaining-arity, pap-source-callback, closure-target-directbody, closure-target-selectedsite, closure-target-scan, precise-local-semantics, closure-origin-room, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.source_dispatch_of_flow") (autoDeps := false)
In the saturated dispatch setting, assume an internal callback, a
successful take and the local receiver check above. The classified
arguments must refine the whole remaining parameter row. Then the source
enters the callback with typed arguments. The continuation passes the
check with the destination shape cleared. The same conditional dispatch
conclusions hold for every covering filter.
:::

:::proof "pap-source-flow-dispatch" (uses := "pap-source-shape, pap-source-take, unified-reuse-closure-flow-step, pap-source-values, closure-origin-entry, pap-source-dispatch")
The actual row length and the checked arity bound give exact saturation.
Use the recovered payload and declaration lookup to construct both
source steps. Apply the dispatch result at the resulting callback entry.
:::

These arguments concern one incoming call. A separately exported helper
could receive other inputs. Ordinary lowering can succeed even when
the whole-program check, which starts each body with an empty table,
rejects a use of a closure parameter.

## Which store reaches dispatch?

:::theorem "pap-source-origin" (parent := "execution") (tags := "conditional") (uses := "pap-source-hop, pap-source-operands, closure-origin-payload, closure-target-scan") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.pending_origin") (autoDeps := false)
For a stronger invariant, assume validation succeeds, incoming live closures have origin
for the scanned names, and the enclosing function starts with empty
joins and frames. Then all live closures still have origin immediately
after the receiver pushes the indirect call. This includes older cells.
:::

:::proof "pap-source-origin" (uses := "closure-origin-coverage, closure-target-coverage, closure-origin-core, pap-source-forward")
Use the declaration checks supplied by validation and coverage of the
scanned sites. Propagate origin along the internal steps, including the
last push. No whole-program closure flow check is required.
:::

:::definition "pap-source-stores" (parent := "execution") (uses := "pap-source-hop, concrete-runtime-relation, closure-target-directbody") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.replayBoxes, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.PhysicalBoxes, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.RepresentableBoxes, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ReceiverStores, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.DispatchFrom") (autoDeps := false)
Record receiver allocations as pairs of source types and values, newest
first. Replay them oldest first. Each module must realize this list by
successful physical boxes of matching non-tagging scalars, starting from
its own related runtime at the named call. Dispatch still requires that
the numeric closure local reads the address in that module. The
match records the same source application and a possibly extended
witness after the boxes.
:::

:::theorem "pap-source-boxes" (parent := "execution") (tags := "conditional") (uses := "pap-source-stores, pap-source-operands") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.boxes, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.PhysicalBoxes.refines, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.PhysicalBoxes.of_budget, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.EntersDirectBody.after_boxes") (autoDeps := false)
A receiver prefix changes the source runtime only by such allocations.
When the physical boxes succeed, they extend the refinement witness
and supply the store relation needed by the direct entry path.
For representable inputs a fixed byte reservation per scalar suffices
to construct the physical boxes and leave a specified reserve.
:::

:::proof "pap-source-boxes" (uses := "pap-source-values, concrete-runtime-relation")
Immediate results leave the runtime unchanged. Each allocating
box adds a cell. A physical replay requires a non-tagging scalar
for each such allocation. Use its frontier to pay for the next box
and compose the witness extensions. This preserves the older closure
address and both lookup tables.
:::

:::definition "pap-source-retain" (parent := "execution") (uses := "pap-source-hop, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.RetainRoom, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.PhysicalPass") (autoDeps := false)
Pass the fresh reference directly, or execute the corresponding host
increment. A count of one plus the increment must fit in a 32-bit word.
:::

:::theorem "pap-source-resources" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ClosureResources, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureAddress, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.closureAddress_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ClosureResources.allocate, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ClosureResources.ofAllocated") (autoDeps := false)
Check that the arity fits a header word, both selected IDs resolve
and the heap has room for the layout and a specified reserve. At a
valid frontier these conditions suffice to allocate any well-typed
row of the prescribed length shorter than the arity. The address is
the aligned input cursor. Conversely, success with the reserve left
over implies the input checks.
:::

:::proof "pap-source-resources" (uses := "closure-origin-allocfacts, unified-reuse-closure-allocation-budget")
Use the {bpref "unified-reuse-closure-allocation-budget"}[allocation budget]
with the two selected IDs. Recover the address from the allocation
extent. In reverse, the heap classification excludes a zero cursor
and alignment can only advance it.
:::

:::theorem "pap-source-allocation" (parent := "execution") (tags := "conditional") (uses := "pap-source-retain, pap-source-stores, physical-argument-row, pap-source-resources") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.allocate_store") (autoDeps := false)
Start with related runtimes at the partial application. Assume a related
capture row, matching module tables,
retain room and the input resource checks. Allocation succeeds on
the decoded lanes, leaving the requested reserve. The host returns
the mapped address for every result annotation.
After the optional retain, the resulting runtime represents the
source runtime at the named call. The extended witness maps the new
closure location to the address just returned.
:::

:::proof "pap-source-allocation" (uses := "physical-argument-row, concrete-runtime-relation, pap-source-resources, unified-reuse-closure-table-inverse")
Decode the related arguments to recover their lengths and lane types.
Apply the {bpref "pap-source-resources"}[resource bound] to these lanes.
The checked IDs look up the original entries. Apply partial application
refinement at the heap object kind. The host operation ignores the
annotation, so this execution works for every annotation. This does
not give the address a tagged representation. Use the fresh mapping
for the optional increment.
Keep the resulting runtime relation for the receiver.
:::

:::theorem "pap-source-receiver" (parent := "execution") (tags := "conditional") (uses := "pap-source-stores, pap-source-hop, pap-source-operands, named-entry-internal, closure-origin-room, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.receiver_dispatch") (autoDeps := false)
Keep the source, typing, module and capacity conditions of the named
call. No condition on other live closures is needed. There is one
source allocation list for all covering filters. Each direct
body is reached given its own receiver stores, adapted instructions,
tables and local bindings.
:::

:::proof "pap-source-receiver" (uses := "pap-source-dispatch, pap-source-boxes")
Apply the source dispatch theorem using the single captured payload.
The named call and the indirect push preserve the runtime. Transfer
each numeric path across the receiver allocations independently.
:::

## From capture operands to the selected arm

:::definition "pap-source-immediate" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.immediateWrites") (autoDeps := false)
Check the actual instructions for a sequence of assignments. Each
pair pushes a constant or calls the import for a small storage-free
constructor, then writes an in-bounds local. Protect two live slots.
The same unprotected slot may be written more than once.
:::

:::definition "pap-source-i64" (parent := "execution") (uses := "source-runtime-model") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.I64Argument") (autoDeps := false)
A named argument carries a given Wasm i64 if its evaluated value is
a UInt64 or a USize with those bits. The distinction between the two
source types still matters to a box operation.
:::

:::definition "pap-source-numeric" (parent := "execution") (uses := "pap-source-i64, pap-source-immediate, pap-source-hop, pap-source-retain, pap-source-resources, pap-source-stores, physical-argument-row, closure-target-selectedsite, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.PassCode, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.receiverBox, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.HopStart, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.HopRows, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.HopRows.hop, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.addr, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.ReceiverCall, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.code, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.receiverPrefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.framesAtDispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.LoadedArm, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.Dispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.PrefixDispatch, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.reserve") (autoDeps := false)
Start immediately before the caller reads the captures. Fix the
adapted module, resolved hosts, caller, tables and related frame.
The remaining rows depend on this invocation. They identify the
instructions, indices and a position carrying the {bpref "pap-source-i64"}[required bits]
in the evaluated named arguments. Use the capture instructions emitted by
partial application. At a void position they can differ from raw
argument reads. The closure goes through a named call, directly or
after a retain.
The receiver boxes one UInt64 from a separate input and writes the
result in a slot distinct from the closure parameter. Allow {bpref "pap-source-immediate"}[immediate assignments]
on either side. Protect the closure throughout, the scalar before
the box and the newly written pointer afterwards.
Check the two selected IDs, arity and initial space for the closure
and box. The receiver call requires an internal function and matching
arity. We derive both facts for a lowering with unique names. The goal is a path
from that caller frame through the selected arm's capture loads.
Keep the store, witness, stack, bindings and remaining instructions
together so a continuation starts at that same point.
:::

:::theorem "pap-source-steps" (parent := "execution") (tags := "conditional") (uses := "pap-source-numeric, finite_machine_steps, pap-source-stores") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.readsAfterSet, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.importSet, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.PhysicalPass.path, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.enterReceiver, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.boxPrefix") (autoDeps := false)
Binding the closure preserves readability of the named arguments.
Resolved host calls execute the allocation, optional increment and
receiver box under the corresponding host results. The internal call
saves the caller and binds the argument row in order. Writing the box
preserves the closure parameter and records the address returned by
the physical allocation at the destination local.
:::

:::proof "pap-source-steps" (uses := "pap-source-retain, concrete-runtime-relation")
Separate reads of the updated slot from all other reads. Use the
resolved import contracts for each host operation. Reverse the stack
arguments on entry and use distinct indices for the final local write.
:::

:::theorem "pap-source-writes" (parent := "execution") (tags := "conditional") (uses := "pap-source-immediate, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.immediateWrites_path") (autoDeps := false)
In an adapted module with resolved hosts and a clear failure channel,
the checked assignments preserve the store, operand stack, frame size
and both protected reads. The exact step count is the instruction count.
:::

:::proof "pap-source-writes" (uses := "pap-source-steps")
Execute two instructions at a time. A constant leaves the store alone.
For a nullary constructor, use the {bpref "pap-source-steps"}[import and store step].
The tag fits in an immediate word, so encoding it leaves the heap
unchanged. The destination check preserves both reads for the induction.
:::

The largest immediate tag is 2,147,483,647. Its successor can still run successfully,
but the runtime allocates a promoted tag. In the named example that
single change raises total allocation from 128 to 168 bytes.
The proof of unchanged storage stops at the smaller tag.

:::theorem "pap-source-canonical" (parent := "execution") (uses := "source-runtime-model, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.papOperands_typed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.voidOperands_typed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.declarationArguments_normalized") (autoDeps := false)
Suppose the fixed operands evaluate successfully, the resulting values
have the effective types of the leading parameters, and partial argument
compilation succeeds. Some ordinary argument row then has those same
values and produces exactly the emitted instructions and capture kinds.
For a full named call the same normalization of void positions gives
the emitted instructions, one per argument.
:::

:::proof "pap-source-canonical" (uses := "closure-origin-evalargs, unified-reuse-closure-pap-operands-void")
Pair each fixed operand with its evaluated value and formal parameter.
A void parameter has erased kind, so typing forces that value to be
erased. Apply the {bpref "unified-reuse-closure-pap-operands-void"}[normalization theorem]
at precisely these positions.
:::

For example, the caller can capture a variable of void type. Raw argument
compilation reads a local. The partial application instead writes a zero
lane. The proof uses the value of that variable to justify the replacement.
A live box at a void position would fail this typing premise.

:::theorem "pap-source-forwarded" (parent := "execution") (uses := "pap-source-hop, physical-argument-row, concrete-state-relation, pap-source-i64") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.forwarded") (autoDeps := false)
Given related caller locals and an in-bounds slot for the fresh
binding, the adapted named arguments read that slot at the closure
position. All reads are possible even before writing the pointer.
A position carries the requested i64 exactly when the instruction
there reads a different slot containing that word.
:::

:::proof "pap-source-forwarded" (uses := "pap-source-canonical, pap-source-forward, physical-value-relation")
A void position evaluates to an erased value. The fresh heap
reference therefore survives normalization. For every variable,
invert the successful lookup after binding. Either the old local
already exists or the instruction reads the slot about to be written.
In the first case the value relation identifies the physical lane.
In the second the new value is a heap pointer, even if the old slot
held an i64.
:::

:::theorem "pap-source-receiver-index" (parent := "execution") (uses := "pap-source-numeric") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.internal_call_index, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.receiverCall") (autoDeps := false)
For a lowering of a program with unique declaration names, the
named call selects an internal receiver and its argument count is
exactly the receiver's parameter count.
:::

:::proof "pap-source-receiver-index" (uses := "closure-target-loweredrow, pap-source-canonical, pap-source-parameters")
Rule out an import for this internal declaration. Use the
{bpref "closure-target-loweredrow"}[lowered parameter row] at the
resolved index. The source bind fixes the count and normalization
preserves it, including void slots.
:::

:::theorem "pap-source-local-bound" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.adapted_local_in_bounds") (autoDeps := false)
Every top-level local read or write in an adapted function names
a slot within its parameter and local arrays.
:::

:::proof "pap-source-local-bound"
Successful adaptation includes Talos validation. Its local check
visits every instruction. Embed the operation in that traversal and
use the check for the corresponding read or write.
:::

:::theorem "pap-source-prefix" (parent := "execution") (tags := "conditional") (uses := "pap-source-numeric, pap-source-stores, pap-source-retain, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.BoxedLocal, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.reach") (autoDeps := false)
The receiver's actual store instruction supplies its
{bpref "pap-source-local-bound"}[slot bound].
Given room for the retain, execution reaches the dispatch after the receiver
assignments with a related store, the mapped pointer in the chosen parameter,
an empty operand stack and the caller frame saved. The witness extends
the one at the start of the prefix. A further extension relates the
new local to the location allocated by the source box. The receiver
keeps its frame size. The saved caller contains the newly bound pointer
and the actual argument row above its original stack. Count every
instruction through the call, three for the box and two per assignment.

Any address space reserved in addition to the closure and receiver
box remains available. Compute the closure size from the source row,
including erased positions. The retain and immediate writes cost no
allocation space.
:::

:::proof "pap-source-prefix" (uses := "pap-source-writes, pap-source-allocation, pap-source-steps, pap-source-boxes, physical-argument-row, pap-source-allocate, pap-source-canonical, pap-source-forwarded, pap-source-local-bound")
Use the capture types from the source allocation and the
{bpref "pap-source-canonical"}[canonical row] to read the actual
operands from the initial frame. Use the {bpref "pap-source-allocation"}[allocation theorem] to obtain the host results. Execute
these operations. Use the {bpref "pap-source-forwarded"}[forwarding proof]
to read the named arguments after binding the pointer. The scalar
slot and its separation from the pointer follow from the evaluated row.
The retain preserves the allocation cursor and clears the failure
channel. Execute the {bpref "pap-source-writes"}[checked writes] on either
side of the box. Apply the box budget and
use the very same physical allocation for the store proof, the
numeric write and the readback of the fresh word.
:::

:::theorem "pap-source-loads" (parent := "execution") (tags := "conditional") (uses := "semantic-value-at-abi, physical-argument-row, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.assembleCaptures") (autoDeps := false)
Given a related application, the saved closure address in the local,
a clear failure channel and typed captures, the adapted field reads
assemble a row representing the captured prefix of the parameter list.
The code contains no internal call.
:::

:::proof "pap-source-loads" (uses := "pap-source-snapshot")
Induct on the number of fields, beginning with an empty row. Append a
constant zero for an erased field. Otherwise the adapter identifies
the projection import. Use the saved lane at this index and the host
contract to execute the projection without changing the store.
:::

## Which arguments reach the callback?

:::theorem "pap-source-fresh" (parent := "execution") (uses := "pap-source-operands") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.object_range, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.lookupCell, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.findCell?_below, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.referenceOrigin, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.preserveLive, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.liveLookup") (autoDeps := false)
An object bound by the producer lets points into their allocation
interval. Each location from the old cursor up to, but excluding,
the new one holds a live cell with reference count one. Lookups
outside the interval are unchanged. A heap reference in the final
environment either came from an unshadowed input or points into
this interval.
:::

:::proof "pap-source-fresh" (uses := "pap-source-values")
Induct on the lets. An immediate result leaves the heap unchanged.
An allocation binds the old cursor and advances it by one. Look up
the newest binding first. Even on a raw heap with repeated keys,
the first matching cell at a newly allocated address is fresh.
:::

:::definition "pap-source-supplied" (parent := "execution") (uses := "pap-source-numeric, pap-source-operands") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.readsBoxInputs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.BoxOperands") (autoDeps := false)
Check that every variable among the arguments names a receiver-produced
object and resolves to the local written by the box. Erased arguments
need no local. The corresponding physical program reads the destination
or pushes zero, in source order. Repeated reads are allowed.
:::

:::theorem "pap-source-reads" (parent := "execution") (tags := "conditional") (uses := "pap-source-supplied, physical-argument-row") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.readsBoxInputs.singleton_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.readsBoxInputs.operands, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.BoxOperands.reads") (autoDeps := false)
Suppose the receiver allocates exactly one box. Its binding still has
object kind and resolves to the box destination. Evaluating the arguments
with just this binding succeeds exactly when evaluation in the full
environment gives the same values and the slot check passes.

Given the slot check and successful adaptation of the site's argument
code, the instructions read the fresh box or push erased zeros. A related
word in that local suffices for the whole physical row.
:::

:::proof "pap-source-reads" (uses := "pap-source-fresh, closure-target-ordreads, closure-origin-evalargs")
The allocation interval has one element, which fixes the value of the box
binding. Walk the arguments in order. Another variable is absent from
the single binding and cannot resolve to the same slot. Erased arguments
succeed in either environment. Align the resulting values with the
adapted instructions and read the destination at each occurrence.
:::

:::theorem "pap-source-parameters" (parent := "execution") (uses := "physical-argument-row, concrete-state-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.parameterIndex, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.read_param, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.envOfParams, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.parameterNames") (autoDeps := false)
Let the symbolic parameter row pair distinct source identifiers with
their formal kinds. Bind the semantic arguments and initialize Wasm
locals from the related physical row. Every successful lookup in the
source environment now has a related value in its assigned local.
:::

:::proof "pap-source-parameters" (uses := "closure-origin-position, named-entry-arity, concrete-runtime-relation")
The two rows have the same length, so pairing them preserves the
parameter names in order. Recover the identifier and its argument
at one index. Its local index stays fixed even when more locals
follow the parameters. Resolve the physical argument there and
read it from the initial locals. Erased lanes keep their positions.
:::

:::theorem "pap-source-callentry" (parent := "execution") (tags := "conditional") (uses := "physical-argument-row, semantic-value-at-abi, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.CallbackEntry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.enterCallback") (autoDeps := false)
Given a successful lowering and adaptation, identify the callback
by function lookup under unique declaration and parameter names and a
known source signature. Start with a path that loaded the captures.
If the supplied reads are ready and both physical rows are related,
typing the full source row at the formal kinds suffices to enter the
adapted body. The cost increases by one step per supplied instruction
and one for the call. Preserve the caller's suffix and outer frames.
:::

:::proof "pap-source-callentry" (uses := "closure-target-loweredrow, closure-target-callframe, concrete-runtime-relation, pap-source-parameters")
Join the physical rows in source order and use the full semantic row
to recover the formal kinds. The lengths now give the exact arity.
Execute the remaining reads, then pop the reversed row into the
callee's parameters and save the caller's continuation. The same
row supplies the {bpref "pap-source-parameters"}[local relation] for
any environment bound from these arguments.
:::

:::definition "pap-source-ready" (parent := "execution") (uses := "pap-source-numeric, pap-source-supplied, pap-source-callentry, concrete-state-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.CallbackReady, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.CallbackState, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.mapped, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.withState, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.callerFrame") (autoDeps := false)
At the capture boundary the destination still holds the fresh word
under the witness for the matched store. When the slot check passes,
require the supplied operand relation and the full path into the body.
The callback postcondition refers to the function and locals reached
by that path. At a source entry it asks for the
{bpref "concrete-state-relation"}[state relation] at this witness.
We retain the mapping of the closure's location to its original
address and the budget for the caller at this very heap. The mapping
alone says nothing about liveness.
:::

:::theorem "pap-source-live-box" (parent := "execution") (uses := "pap-source-numeric, pap-source-stores") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.boxAfterTake, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.receiverBoxLive") (autoDeps := false)
A successful closure take preserves the payload of every live ordinary
scalar box and cannot lower its reference count. In particular, the
receiver's new UInt64 box stays live with a positive count.
:::

:::proof "pap-source-live-box" (uses := "unified-reuse-closure-take-frame, closure-origin-take")
The tracked cell is a box. The take found a closure, so it used another
location. Apply the frame property at the box. Retaining captures can
increase the count, so we keep the lower bound.
:::

:::definition "pap-source-initial-room" (parent := "execution") (uses := "source-runtime-model, unified-reuse-closure-retain-demand, pap-source-operands") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.InitialCaptureRoom, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.inheritedOperands") (autoDeps := false)
At caller entry, read the variables used by the capture and omit
those shadowed by the producer lets. Count each occurrence, even if
two different names refer to the same cell. For live cells below
the entry frontier the matcher proof asks for one spare increment
on persistent cells and the full multiplicity on ordinary cells.

This uniform condition is conservative. An exclusive take transfers
the captures without incrementing them. Repeated references can
therefore violate this bound even when the exclusive take succeeds.
:::

:::theorem "pap-source-older-cell" (parent := "execution") (uses := "pap-source-hop, pap-source-stores") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.olderCell") (autoDeps := false)
Allocating and optionally retaining the closure, then boxing the
receiver input, leaves every cell below the original frontier unchanged.
:::

:::proof "pap-source-older-cell"
The first allocation and its optional increment touch only the
original frontier. The receiver allocates at the next location.
:::

:::theorem "pap-source-capture-room" (parent := "execution") (uses := "pap-source-numeric, pap-source-initial-room, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.captureRoom, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.inheritedCount, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.InitialCaptureRoom.inherited_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.InitialCaptureRoom.prepare_iff") (autoDeps := false)
For a represented caller, the entry check supplies the matcher's
capture bound. With representable arity the entry check and the
check just before partial application are equivalent.
:::

:::proof "pap-source-capture-room" (uses := "closure-origin-older, pap-source-older-cell, pap-source-fresh")
An old address has exactly as many occurrences in the evaluated
capture row as in the inherited inputs. Its cell is unchanged.
Every {bpref "pap-source-fresh"}[fresh cell] starts at one. Even
if all the operands alias that cell, its count after retaining
them is bounded by the arity, since the application is partial.
Neither group can alias the closure about to be allocated.
:::

:::theorem "pap-source-compiled" (parent := "execution") (tags := "conditional") (uses := "pap-source-numeric, pap-source-hop, pap-source-operands, pap-source-retain, pap-source-ready, closure-target-selectedsite, finite_machine_steps, pap-source-callback, pap-source-initial-room, closure-origin-sites") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.DispatchFrom.prepend, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.EntersDirectBody.prepend, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compiled_dispatch") (autoDeps := false)
For a typed named transfer with observed saturated source entry and
the matching single UInt64 allocation, choose any covering filter and
its compiled prefix.
Check the {bpref "pap-source-initial-room"}[capture counts] at caller entry. A separate bound pays for any increment on the
closure itself.
The module reaches the direct arm for the same callback and loads its
captures. Each match attempt costs three steps. Each adapted load
instruction costs one. When the receiver slot check passes, the path
extends through the supplied reads and internal call.
At the first instruction the store and locals are related to the
actual source runtime and environment. The source witness also
identifies the saved bind frame and the exact take that produced
the callback heap. The final witness still maps the
closure location to the address used for allocation. The successful
matcher preserves the heap cursor, so the caller's remaining address
space is still available when the callback starts. The
{bpref "pap-source-live-box"}[fresh box stays live] even when the
closure itself dies.
The next section continues from
these related states when the callback returns a parameter.
The earlier route from receiver stores alone still reaches the
capture boundary without that check.
:::

:::proof "pap-source-compiled" (uses := "pap-source-prefix, pap-source-dispatch, pap-source-allocate, pap-source-loads, pap-source-reads, pap-source-callentry, pap-source-receiver-index, pap-source-live-box, pap-source-capture-room")
Use each represented caller to establish the
{bpref "pap-source-capture-room"}[capture bound] for its own dispatch.
Use {bpref "pap-source-receiver-index"}[receiver lookup] in each lowering.
The separate prefix rule also accepts direct evidence of an internal
call and its arity. Use the parameter order to locate the closure.
Choose the witness
created by the receiver's box before dispatch. Its extension across
the match preserves the new local, even when the closure dies.
Load the captures from the saved application. The single source
allocation identifies the remaining reads. Use the source entry's
argument types and the adapted function in each module to finish
the path. Determinism of the take identifies the runtime. The match
leaves the failure channel clear, and the parameter binding relates
all initial locals that the source can read.
The saved frames include the result write and dispatch
labels above the original caller. Witness extension through the
receiver and the take preserves the address mapping.
:::

## From a source call to a compiled callback

The observed-step theorem starts with two successful source steps.
We can also construct them. First separate the question of taking
the closure from the question of supplying a complete argument row.
Then connect the application to the receiver that lowering produced.

:::theorem "pap-source-saturation" (parent := "execution") (uses := "pap-source-hop, pap-source-operands, pap-source-callback, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.invokeTyped, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.invokeSaturated") (autoDeps := false)
After the receiver's local bindings and an optional retain, suppose
the take succeeds. Read a nonempty row whose kinds refine exactly
the remaining formals of an internal callback. The machine pushes
the bind frame and enters that callback in two steps. Its parameters
receive the captured values followed by the supplied ones. The
whole row has the declaration's effective kinds.
:::

:::proof "pap-source-saturation" (uses := "pap-source-take, pap-source-values, pap-source-allocate, named-entry-internal")
Recover the closure and its payload before the take. The length of
the refined suffix forces saturation. Bind the complete row and
enter the identified body with the saved frame still on top.
:::

:::definition "pap-source-compatibility" (parent := "execution") (uses := "pap-source-capture, pap-source-hop, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.OnPositiveRetain, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.SharedCapturesLive, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.localKindsRefine") (autoDeps := false)
A positive retain of the fresh closure requires its captured heap
objects to be live for the shared take. Direct transfer and an
increment by zero need no such scan.

For each name visible in both the producer row and the compiled
body, require the first kind in the producer row to refine the
first kind in the body. An allocated box can inhabit a general
object slot. The converse would admit tagged values in a heap slot.
:::

:::theorem "pap-source-inputs" (parent := "execution") (uses := "pap-source-compatibility, pap-source-operands, pap-source-hop") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.live_of_inputs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.take_of_live, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.clearOfHygiene") (autoDeps := false)
For a positive increment, check liveness only for captured input
references whose names survive the producer bindings. Without that
increment the input check is empty. This suffices to take the closure
after the receiver evaluates its operands. Hygiene of the receiver
keeps its closure parameter visible.
:::

:::proof "pap-source-inputs" (uses := "pap-source-forward, pap-source-fresh, closure-origin-take")
A captured reference is either inherited or freshly allocated.
Producer steps preserve the live cells. Read the exact parent count
and split into the exclusive and shared cases. Only the shared take
needs to retain the live captures. Unique binders prevent a producer
from hiding the selected parameter.
:::

:::theorem "pap-source-classified" (parent := "execution") (uses := "pap-source-compatibility, pap-source-operands, precise-local-semantics") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.classified_of_evalArgs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.typedLocals, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.bindingIndex") (autoDeps := false)
Successful argument reads give an inferred row in the receiver.
Under the directional local check, every lookup in its actual
environment has the kind required by the body.
:::

:::proof "pap-source-classified" (uses := "pap-source-forward, pap-source-values")
Each bound parameter has an effective kind. Extend that domain
through the successful lets. Match the first visible binding in
each row and widen only in the direction allowed by the check.
:::

:::theorem "pap-source-evaluated" (parent := "execution") (tags := "conditional") (uses := "pap-source-compatibility, pap-source-initial-room, pap-source-retain, pap-source-numeric, pap-source-ready, pap-source-callback") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.dispatch_of_evaluated") (autoDeps := false)
Take a hygienic receiver with a matching site and unique declaration
names. Require distinct callback parameters, an internal callback,
object-like result kinds and the two directional kind checks. Assume
live captures for a shared take, the reference-count budgets and the
single UInt64 allocation effect.

The source reaches a specific callback state. For every covering
filter and matching physical prefix, dispatch reaches the selected
arm for that same state. The supplied-operand check is still required
to turn the loaded arm into an entry path. The theorem does not
construct a physical invocation for an arbitrary caller.
:::

:::proof "pap-source-evaluated" (uses := "pap-source-inputs, pap-source-classified, pap-source-saturation, pap-source-compiled")
Derive the take, parameter lookup and inferred operand kinds.
Use the {bpref "pap-source-saturation"}[two steps] to instantiate
the {bpref "pap-source-compiled"}[observed-step theorem]. Fix the
source state before choosing the filter, store or caller stack.
:::

## What comes back from a projection?

Suppose the callback simply returns one of its parameters. The source
interpreter looks up a name. The adapted function reads a numbered
local. We need the same value on both paths, even if entering the
callback consumed the last reference to the closure.

:::theorem "pap-source-return-bind" (parent := "execution") (uses := "core_step_function") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.return_to_bind") (autoDeps := false)
A variable return with a successful lookup and a pending let binding
takes two internal steps. The continuation sees the saved environment
extended by that value, the saved join points and the remaining stack.
:::

:::proof "pap-source-return-bind"
The return yields the value. The next step pops exactly the bind frame.
:::

:::theorem "pap-source-project-source" (parent := "execution") (uses := "pap-source-callback") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.CallbackSource.project") (autoDeps := false)
When the returned name occurs among the parameters, the callback
yields its bound value and resumes the receiver in two internal steps.
:::

:::proof "pap-source-project-source" (uses := "named-entry-binding-domain, pap-source-return-bind")
Use the domain of the successful binding to obtain the lookup.
The first step yields its value. The second consumes the saved frame.
:::

:::definition "pap-source-lowering-context" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.loweredContext") (autoDeps := false)
Use the program's cached names and the symbolic function's parameters
followed by its locals. A filter restricts the closure candidates in
declaration order.
:::

:::theorem "pap-source-lowered" (parent := "execution") (uses := "pap-source-lowering-context") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowered_member, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowered_layout") (autoDeps := false)
In a uniquely named program, a symbolic function in the lowered
module with the name of a looked-up declaration comes from that
declaration. Recover the parameter bindings, the body compiled in
this exact context and the result row when its effective kind is known.
The compiler collects the body locals and refines their kinds for
named calls. Reading the two reversed lists in declaration order
gives the function’s parameters and locals. A bare return adds no locals.
:::

:::proof "pap-source-lowered"
Trace membership back through the lowering pass. Name uniqueness
identifies the declaration. Invert its successful parameter, local and
body compilation. The target filter only changes candidate selection.
:::

:::theorem "pap-source-adapted-body" (parent := "execution") (uses := "pap-source-lowering-context") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.adapted_body") (autoDeps := false)
In a uniquely named program, select an internal declaration and
its symbolic function by name. After successful lowering and
adaptation, the Wasm function at the same index has the adapted
source body followed by the adapter's terminal instructions.
:::

:::proof "pap-source-adapted-body" (uses := "pap-source-lowered")
Recover the symbolic body from its declaration. Adaptation maps
functions in order. Identify the selected row and split off its
terminal instructions.
:::

:::theorem "pap-source-caller-code" (parent := "execution") (uses := "pap-source-numeric") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.adaptedPap, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Pass.adapted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.adaptedCall, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.captureCode, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.namedCode, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.callerCode") (autoDeps := false)
Suppose the actual adapted code begins at the partial application.
Read the partial argument instructions and the import from the
adapter. Resolve the closure local and recover the precise result kind.
The code starts with the specified capture, optional retain and named
call. Next come the store to the named result slot and the adapted
continuation, with the same enclosing labels.
:::

:::proof "pap-source-caller-code" (uses := "closure-inc-inversion")
Split the two let bindings. A compiled increment already supplies
the lookup of its operand. The
forwarded argument rules out a nullary cached call. Deterministic
argument compilation, import resolution and local lookup identify
the instructions and slots.
:::

:::theorem "pap-source-project-code" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_local_read, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_instructions") (autoDeps := false)
Successful compilation of a local return witnesses a binder kind
and emits a read followed by a return. Adaptation resolves the read. The index is the one found in the symbolic
function bindings.
:::

:::proof "pap-source-project-code"
Invert the local lookup in the source compiler, then the numeric
lookup in the adapter. Both must succeed.
:::

:::theorem "pap-source-receiver-body" (parent := "execution") (uses := "pap-source-numeric, pap-source-lowering-context") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.receiverOrigin") (autoDeps := false)
Suppose the named hop uses the lowered module of a program with
unique declaration names. At the call index, recover the symbolic
receiver, its parameter names in source order and the adaptation of
its body. The numeric body also includes the adapter’s terminal suffix.
:::

:::proof "pap-source-receiver-body" (uses := "closure-target-loweredrow, pap-source-adapted-body, pap-source-parameters")
The call resolves internally. Subtract the preserved import count,
then use the same index in both function arrays. The parameter kinds
have the same length as the source parameter row.
:::

:::theorem "pap-source-box-slot" (parent := "execution") (uses := "pap-source-hop") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.distinctBoxSlot") (autoDeps := false)
In the recovered parameter order, a box binder with a different name
from the forwarded parameter resolves to a different slot.
:::

:::proof "pap-source-box-slot" (uses := "pap-source-parameters")
Locate the parameter by its index. Two distinct names cannot have
the same first matching position in the ordered bindings.
:::

:::theorem "pap-source-box-code" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.unaryRuntimeLet") (autoDeps := false)
If the compiler implements a let by reading a local and invoking a
unary runtime operation, the adapter determines both slots and the
import index. The target begins with that read, call and store.
Its remaining instructions adapt the source continuation.
:::

:::proof "pap-source-box-code"
Invert the adapted let and identify the single read and runtime
call. Reuse this rule for the boxes in the caller and receiver.
:::

:::theorem "pap-source-box-prologue" (parent := "execution") (uses := "concrete-runtime-relation, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.boxUInt64Prologue") (autoDeps := false)
In an aligned caller, box a UInt64 read from an existing binding.
Given the import, destination and space for this box plus a reserve,
the read, call and store take three steps. The new locals and heap
match the source allocation. The reserve remains available with any
instruction suffix, operand stack and enclosing frames.
:::

:::proof "pap-source-box-prologue" (uses := "pap-source-steps")
The operand relation identifies the 64-bit word. Allocate at the
heap frontier and extend the witness. The destination fits the frame,
so the local store preserves its size and the operand stack.
:::

:::theorem "pap-source-realize" (parent := "execution") (tags := "conditional") (uses := "pap-source-numeric, pap-source-lowering-context") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.localLayoutAligned_of_localKinds, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.CodeAdapted.box_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.receiverBox, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.fieldCount, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.realize, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.Capture.allocationBytes") (autoDeps := false)
For either lowering of a uniquely named program, start with an
adapted caller at the partial application and an aligned invocation. The named receiver starts by boxing a
UInt64 from its parameters. Assume space for the closure and that
box, an arity representable in Wasm32 and at most two to the power
32 imports.

Recover a physical hop for this very invocation. The caller code ends
the prefix at the named call, with its result store and continuation
identified. The receiver body starts with the resolved box sequence
followed by the adaptation of its remaining code and the terminal
suffix. This identifies the two continuations without executing them.
:::

:::proof "pap-source-realize" (uses := "pap-source-caller-code, pap-source-receiver-body, pap-source-parameters, unified-reuse-closure-pap-ids")
Invert the caller's partial application, optional increment and named
call. The argument row fixes the allocation size, including erased
slots. Read the two closure IDs from the installed module tables.
The named index selects the receiver. Its bound parameter identifies
the scalar argument and the adapter resolves the box import and local
destination.
:::

:::theorem "pap-source-adapted-site" (parent := "execution") (uses := "pap-source-hop, pap-source-operands, pap-source-lowering-context, closure-origin-site") (lean := "FirBlueprint.Targets.UnifiedFragment.collectedBinderKinds, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowered_alignment, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.alignment, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.adaptedSite") (autoDeps := false)
In a successful lowering with unique names, locate the receiver
by name and require its binders to be hygienic. Follow its producer
steps to a nonempty indirect application of the closure parameter.
Given the operand reads and adapted residual let, recover the call
site with the original address and the evaluated arguments.
:::

:::proof "pap-source-adapted-site" (uses := "pap-source-lowered, pap-source-forward, pap-source-inputs")
The compiler's parameter row and collected binders align the
receiver body. Carry that alignment through each evaluated let.
Invert the adapted indirect let at the remaining control and read
the closure from the still visible parameter.
:::

:::theorem "pap-source-dispatch-code" (parent := "execution") (uses := "unified-reuse-closure-compiled-site") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dispatchCode, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dispatchReturning") (autoDeps := false)
At a saturated closure site, split the numeric let into the adapted
dispatch, the store to the selected binder slot and the continuation.
If the continuation returns a local, recover its read index too.
It may differ from the store index.
:::

:::proof "pap-source-dispatch-code" (uses := "closure-origin-instructions, pap-source-project-code")
Identify the dispatch by successful compilation of the site. The
store and the return resolve their own identifiers in the same ordered
bindings. Returning the new binder gives the same index twice.
:::

:::definition "pap-source-explicit" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ExplicitReturn") (autoDeps := false)
A source continuation has an explicit final return when every
successful compilation ends with a return instruction.
:::

:::theorem "pap-source-explicit-last" (parent := "execution") (uses := "pap-source-explicit") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ExplicitReturn.ret, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ExplicitReturn.bind, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ExplicitReturn.inc, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ExplicitReturn.last, FirBlueprint.Targets.functionTerminalOfFinalReturn") (autoDeps := false)
A direct return has this property. Both lets and increments preserve it. In a
uniquely named program the corresponding lowered function ends in
an explicit return. The adapter needs no extra terminal marker.
:::

:::proof "pap-source-explicit-last" (uses := "pap-source-project-code, pap-source-lowered, closure-inc-inversion")
Compilation reads the returned variable and emits a return. Each
let prefixes its own instructions to a successfully compiled tail.
The {bpref "closure-inc-inversion"}[increment rule] recovers that tail
even when the increment emits no instructions.
Apply the property to the recovered symbolic body. The adapter
recognizes the final return when choosing the terminal suffix.
:::

:::theorem "pap-source-project-steps" (parent := "execution") (uses := "finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_returning") (autoDeps := false)
An indexed read followed by an explicit return takes two steps to
reach the returning state. The existing stack and frames survive.
:::

:::proof "pap-source-project-steps"
The read pushes the selected word. Beginning a return discards the
remaining instructions and keeps the word above the old stack.
:::

:::theorem "pap-source-project-bound" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.adapted_read_in_bounds") (autoDeps := false)
If a sequence in an adapted function ends with a local read, the
resolved index fits that function's parameters and locals. This works
even when the symbolic function used to resolve the read is supplied
separately.
:::

:::proof "pap-source-project-bound" (uses := "pap-source-local-bound")
Split off the final symbolic read. Its resolved index occurs in the
adapted body, so the general slot bound applies.
:::

:::theorem "pap-source-project-check" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.addDeclarationParams_names_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.checked_projection") (autoDeps := false)
Compiler insertion gives parameters with distinct names. For an
adapted function with distinct local names, a single result and a
body that reads and returns a local, the local's kind passes the
compiler's compatibility test for that result.
:::

:::proof "pap-source-project-check"
Insertion replaces an older binding of the same name. With distinct
names, the validator's index agrees with list lookup. The adapter
validated this function, so the stack at its return passed the
symbolic result check.
:::

:::theorem "pap-source-project-parameter" (parent := "execution") (uses := "concrete-state-relation, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projected_parameter") (autoDeps := false)
At a related entry with the generated parameter row, a lowered
projection returns a parameter. Recover its name, its exact kind in
the row, compatibility with the function result and semantic typing
of the binding at that parameter kind.
:::

:::proof "pap-source-project-parameter" (uses := "pap-source-lowered, pap-source-project-code, pap-source-project-check")
A bare return introduces no locals. The compiler's successful read
therefore selects a parameter. The checked return gives compatibility
and the related local supplies semantic typing.
:::

:::theorem "pap-source-project-word" (parent := "execution") (uses := "concrete-state-relation, semantic-value-at-abi") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowered_projection") (autoDeps := false)
If a source lookup succeeds in a projecting callback, related locals
supply the word returned by its adapted body. At each ABI kind the
word represents the value exactly when the value belongs to that kind.
:::

:::proof "pap-source-project-word" (uses := "pap-source-lowered, pap-source-project-code")
Recover the compiled body and the local read. The environment
relation identifies its index and word. A semantic kind judgment
allows the same representation to be read at that kind.
:::

:::theorem "pap-source-project-bind" (parent := "execution") (uses := "pap-source-callentry, concrete-state-relation, semantic-value-at-abi, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.CallbackEntry.project") (autoDeps := false)
Given a related callback entry, a successful source lookup in a
projection body and room in the saved receiver, four steps return
the word to the receiver and write its result slot. The store and
runtime relation survive.
:::

:::proof "pap-source-project-bind" (uses := "pap-source-project-word, pap-source-project-steps, closure-target-callframe")
Read the projected word, begin the return, restore the saved call
frame and perform the local write. Reading that slot now recovers
the same word.
:::

:::theorem "pap-source-project" (parent := "execution") (tags := "conditional") (uses := "pap-source-ready, pap-source-callback, pap-source-numeric, pap-source-supplied, semantic-value-at-abi, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.Dispatch.project") (autoDeps := false)
Take either dispatch path with the source callback state, matching
lowered instructions and successful supplied-operand check. If the
body returns a variable, it names a parameter. The source reaches the
saved binding. Wasm writes the related word and reaches the receiver's
reload. For an object-family result this word represents the value at
the broad object kind, using the witness after the take.
The pre-write locals still identify the receiver box under that same
witness. The path records the actual result write. Any extra fact
requested about the dispatch witness and heap holds at this exit.
:::

:::proof "pap-source-project" (uses := "pap-source-project-source, pap-source-project-bound, pap-source-project-bind, pap-source-project-parameter, closure-origin-typed")
Use the compiler lookup to justify the source projection. Combine
the binder type with return compatibility to recover the broad
object kind. A heap-only use needs more evidence about this value.
Validation justifies the result index because dispatch ends in a reload.
Once the result is saved, leave one label per failed match and the
label of the selected arm. The receiver's caller remains on the stack.
:::

## Which caller locals survive?

The receiver can return its result immediately. The caller need not
do so. To resume its code, we need to know what happened to the other
locals while the two calls were running.

:::theorem "pap-source-producer" (parent := "execution") (uses := "pap-source-hop, pap-source-operands, pap-source-callback, precise-local-semantics") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.originEnv") (autoDeps := false)
At a bound callback entry, classify the supplied operands and keep the
original capture kinds. The environment satisfies the parameter row
formed from these two lists, even if the signature accepts a wider
kind. For example, a heap box can pass through a parameter which also
accepts immediate values.
:::

:::proof "pap-source-producer" (uses := "pap-source-values")
Type both operand lists at their own kinds and concatenate them.
The successful parameter binding fixes the length. Inserting kinds
and values in the same order makes their lookups agree, even when
a name repeats.
:::

:::definition "pap-source-restored" (parent := "execution") (uses := "pap-source-hop") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.restored") (autoDeps := false)
Resume the caller at its continuation, with the returned value bound
in its saved environment. Keep the runtime after the callback.
:::

:::theorem "pap-source-saved" (parent := "execution") (uses := "pap-source-operands, pap-source-hop") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.OperandSteps.preserved, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NamedHop.savedCaller") (autoDeps := false)
The producer lets preserve the program and stack. In the receiver
the first pending binding therefore remembers the caller's environment,
continuation and join points, above its original stack.
:::

:::proof "pap-source-saved"
Induct over the producer lets on either side of the call.
Neither allocating the closure nor retaining a reference pushes a frame.
:::

:::theorem "pap-source-survivor" (parent := "execution") (uses := "physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.survivingLocal") (autoDeps := false)
A source binding and its matching Wasm word survive a write through
a different name. The word keeps its relation at the current witness.
:::

:::proof "pap-source-survivor"
The lookup skips the new binding. The two resolved names occupy
different positions, so the local write preserves the selected word.
:::

:::theorem "pap-source-distinct-words" (parent := "execution") (uses := "physical-value-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.differentHeapWords") (autoDeps := false)
Two heap values at different locations have different physical words
under one well-formed witness, even when their payloads agree.
:::

:::proof "pap-source-distinct-words"
Recover the mapped address for each heap value. Equal words would
give equal addresses and hence equal locations by injectivity.
:::

:::theorem "pap-source-tail-yield" (parent := "execution") (uses := "finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.tail_yield") (autoDeps := false)
From the receiver reload, returning a selected local takes four Wasm
steps. The selected word is ready for the next frame. All frames survive.
:::

:::proof "pap-source-tail-yield" (uses := "pap-source-project-steps, closure-target-exitlabels")
Reload and store the callback result, then read the selected slot
and return its word. The two slots can coincide.
:::

:::theorem "pap-source-parent-header" (parent := "execution") (uses := "pap-source-ready, pap-source-capture, pap-source-stores, concrete-state-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.headerAfterTake") (autoDeps := false)
Consider a successful take after the named receiver boxes its argument.
Suppose the store at that point represents the resulting runtime and
the witness still maps the closure to its original address. The number
of remaining references is exactly the number held in excess of one
before the call. If zero, reading the physical header reports the dead
object at that address. Otherwise the closure still carries its original
payload, and the header reports the remaining count.
:::

:::proof "pap-source-parent-header" (uses := "pap-source-older-cell, closure-origin-older, unified-reuse-closure-count-zero, unified-reuse-closure-shared-count, closure-live-header")
Each captured heap argument precedes the allocation frontier, so
retaining the captures cannot increment the newly created closure.
Read its count after the receiver allocates its box. Apply the exact
take rule and use the heap relation for a freed or live cell.
:::

:::definition "pap-source-sharing" (parent := "execution") (uses := "source-runtime-model, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.sharingBit, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.SharingAt") (autoDeps := false)
A sharing observation after a take consists of a source answer
and the answer of the concrete host operation on every related
representation of the child in that same heap.
:::

:::theorem "pap-source-sharing-after-take" (parent := "execution") (uses := "pap-source-sharing, source-runtime-model, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.isShared_after_take") (autoDeps := false)
Consider a successful take and a distinct live captured object
with a positive count unless persistent. The child tests shared
if it was persistent, already had multiple references, or the take
retained it. Consuming the last owner of the closure need not make
the child exclusive.
:::

:::proof "pap-source-sharing-after-take" (uses := "unified-reuse-closure-take-frame, closure-origin-take")
Read the two counts before the take. When the parent is shared
and nonpersistent, even one occurrence adds a reference to an
ordinary child. Otherwise its count is unchanged. Use the related
heap for the host answer. This predicts an observation at entry.
It does not assert that the callback executes a sharing test.
:::

In `Tests/CapturedClosureEntry.lean` the `Owned` cases use final LCNF
from Lean. During elaboration, `namedTransfer?` follows the actual
argument, `firstCall?` finds a saturated call and `predict?` computes
the sharing bit from the source counts before the take. These are
sample checks. Separate Talos runs trace the counts in ordinary and
filtered modules. Compare the two receivers that call twice. Both take
the closure's last reference on the second call. The captured pair has
one reference if the first call returned a new pair, and two if its
result still aliases the capture.

:::theorem "pap-source-resume-caller" (parent := "execution") (tags := "conditional") (uses := "pap-source-numeric, pap-source-ready, pap-source-restored, pap-source-operands, physical-value-relation, concrete-state-relation, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.NumericHop.tailFocus") (autoDeps := false)
Suppose the receiver returns a local after the indirect call.
Identify its value in the source environment extended by the callback
result. Locate both the stored word and the selected word in Wasm.
Use the saved frames, the related runtime with no pending failure,
the extended witness with the original closure address and the
selected read. Require aligned caller dimensions, a closure slot
that accepts a heap reference and a result word related at the kind
of its resolved slot. After two source and six target steps the
caller is ready to execute the adapted continuation. If the result
binder leaves the closure name unshadowed, its local still contains
the original address.
:::

:::proof "pap-source-resume-caller" (uses := "pap-source-saved, pap-source-return-bind, pap-source-tail-yield")
Transport the original environment across the witness extension
and bind the allocated address. The write preserves local array lengths.
This reconstructs the saved caller at the return. The general bind
frame rule then writes the result and restores the caller's environment,
join points and code. Resolve the unshadowed binding in the restored
frame. Its address can remain in a local after its last owner was
consumed. The header result above distinguishes these cases.
:::

:::theorem "pap-source-project-tail" (parent := "execution") (tags := "conditional") (uses := "pap-source-callback, finite_machine_steps") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.finish_caller, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.returning_projection, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.tail_returns") (autoDeps := false)
When receiver and caller both return their new binding, the source
needs six steps from callback entry to finish with an empty outer
stack. From the receiver reload the corresponding Wasm tails take
eight steps to reach the outer returning state. Wasm permits arbitrary
outer frames and stack suffixes.
:::

:::proof "pap-source-project-tail" (uses := "source-run-prefix, pap-source-return-bind, pap-source-tail-yield, pap-source-project-steps, closure-target-callframe")
Run the internal prefix with any external implementation and restore
both bindings. On Wasm the caller follows its store with a load and
return. This short path needs no relation for the other locals.
:::

The proof in `Tests/PapSource.lean` uses hand-written LCNF. It composes
{bpref "pap-source-compiled"}[entry] with
{bpref "pap-source-project"}[resumption] and
{bpref "pap-source-resume-caller"}[the restored caller]. Its final
return uses the general rule for a related code position. For every
UInt64 input the interpreter returns either the captured box or
the fresh receiver box, as specified by the return variable.
The same proof handles a direct transfer and an increment by one
before the named call. In both
lowerings, running the exported `main` with sufficient fuel preserves
the caller's stack suffix and returns a pointer. A
{bpref "closure-origin-boxread"}[live box read] recovers the input.
The test takes the {bpref "pap-source-adapted-body"}[actual function body]
and splits the {bpref "pap-source-caller-code"}[caller instructions]
after the initial box. It uses the {bpref "pap-source-producer"}[operand kind]
to recover the heap pointer. The {bpref "pap-source-receiver-body"}[receiver] uses the same
{bpref "pap-source-box-code"}[box rule] as the caller. We recover
the {bpref "pap-source-dispatch-code"}[dispatch and selected return]
from the site without taking a slice of the numeric body. Both
functions have {bpref "pap-source-explicit-last"}[explicit returns].
The {bpref "pap-source-realize"}[lowering proof] recovers the capture
and named argument instructions and the allocation, call and box indices.
Evaluating with {bpref "pap-source-reads"}[only the fresh binding]
supplies both the source arguments and the check on their slots.
The test still computes the export, import bound, first box index and
local layout for each lowering.

The {bpref "pap-source-box-slot"}[box write] preserves the closure.
The callback's result binder in turn preserves the
{bpref "pap-source-survivor"}[receiver local]. The two boxes carry
the same number. Their {bpref "pap-source-distinct-words"}[distinct addresses]
show which one the receiver passed to the caller. For the captured
box, the caller's original cell survives allocation and the optional
increment. Apply the {bpref "pap-source-live-box"}[box rule] at the
actual take to read its payload even when its count has increased.

The mixed input test reorders two arguments with different i64
values. The receiver boxes the UInt64 and returns the USize after
the callback. Both modules preserve the stack suffix and expose
the expected box payload.

A second program returns a box that the caller kept to itself.
The projected box contains a different payload. With a shared or a
consumed closure, all three lowering modes return the caller's own box.
This check includes a tagged partial application. It observes a host
execution without claiming a tagged value relation for the closure.

The padded example has two imports for the same target and arity.
Only the call in the caller identifies the capture descriptor used
by this execution. The test checks that descriptor in both modules.

# From a callee run to a call
%%%
tag := "pap-call-return"
%%%

:::theorem "closure-target-lift" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredWasmStep_no_successor_of_halted, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.finitePath_structuredWasmStep_append_frames") (autoDeps := false)
A finite structured path whose final control has not halted admits
the same number of transitions with any fixed frames appended below
both endpoint stacks.
:::

:::proof "closure-target-lift"
A halted state has no successor, so every intermediate state is
also nonterminal in this sense. Inspect each step. Only the two
top-level halt rules require the entire frame stack to be empty.
:::

:::theorem "closure-target-halt" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.finitePath_running_to_halted_inv") (autoDeps := false)
A path from running code to a top-level halt has a last transition.
Immediately before it the machine has either fallen through with the
final values or is returning those values explicitly. Both cases
have empty frame stacks.
:::

:::proof "closure-target-halt"
Remove the last step of the finite path and invert the two possible
rules that produce halted control.
:::

:::theorem "closure-target-callframe" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papResume_enterCall_step, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papResume_leaveCall_localSet_saved_path, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papResume_returnCall_localSet_saved_path") (autoDeps := false)
Entering an internal function pops the reversed arguments and saves
the caller's remaining stack. For a single result, either form of
return followed by a local store takes two steps. The caller receives
the first result word and recovers its own operand stack.
:::

:::proof "closure-target-callframe"
Split the operands at the parameter count. On return the call
frame retains one word, regardless of the callee's remaining stack.
The local store removes it.
:::

:::theorem "closure-target-projectionsteps" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.functionEntry_eq_toLocals, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredProjection_ret_path, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredProjection_fallthrough_path, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredProjection_functionEntry_ret_path, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredProjection_functionEntry_fallthrough_path") (autoDeps := false)
An indexed parameter read followed by an explicit return reaches
halt in three steps. A read followed by fallthrough takes two.
Function entry recovers the arguments in declaration order from
their reversed stack prefix.
:::

:::proof "closure-target-projectionsteps" (uses := "pap-source-project-steps")
Reduce the parameter lookup in the initialized locals, execute
the read, then follow the applicable control rules. Explicit return
discards any remaining instructions.
:::

:::theorem "closure-target-callstore" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.call_and_store") (autoDeps := false)
For a known internal function with the correct arity and one result,
suppose a standalone execution halts with a value at the head of the
stack. The corresponding call and result store take exactly two
more transitions and restore the caller's stack.
:::

:::proof "closure-target-callstore" (uses := "closure-target-projectionsteps, closure-target-halt, closure-target-lift, closure-target-callframe")
Enter the call, identify the final halt and lift the preceding
path under the call frame. Replace the halt by return to the
caller. Entry and the result store account for the difference.
:::

:::theorem "closure-target-exitlabels" (parent := "execution") (uses := "closure-target-frames") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredWasmLeaveDispatchFramesFinitePath, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredWasmReloadRestoredLocalFinitePath, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structuredWasmLeaveDispatchFramesAndReloadFinitePath") (autoDeps := false)
Leaving a nonempty nest of matcher labels takes one transition per
test. The enclosing let reloads the stored word and writes it back
in two more steps without changing the locals.
:::

:::proof "closure-target-exitlabels" (uses := "closure-target-writefuel")
Pop the replicated empty continuations down to the saved suffix.
A successful local read followed by writing the same word restores
that local, and the operand stack returns to its former height.
:::

:::definition "closure-target-testcount" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.testedCount") (autoDeps := false)
Count candidates through the first successful test, including the
success itself. With no success count the entire list.
:::

:::theorem "closure-target-savings" (parent := "execution") (uses := "closure-target-testcount, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.testedCount_append_cons_of_prefix_zero, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.testedCount_eq_length_of_all_zero, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidates_testedCount_eq_filter_add_dropped_of_refines") (autoDeps := false)
When the live function is retained, the difference in test counts
equals the number of discarded tests among the rows visited in the
original chain. This applies to misses as well as hits.
:::

:::proof "closure-target-savings" (uses := "closure-target-rowselection, closure-target-hitcost")
Split at the first success if one exists. Count the rejected rows
in the preceding prefix. When every test fails, partition the
entire list instead.
:::

:::theorem "closure-target-paths" (parent := "execution") (uses := "closure-target-testcount") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resume_paths") (autoDeps := false)
Suppose a selected case falls through in one execution with no
outer frames and its result local contains a word. Both the original
chain and the chain retaining this case reach the caller's continuation
with the same locals and store. Each run takes the body length in
steps, four transitions per visited test and two for the enclosing let.
:::

:::proof "closure-target-paths" (uses := "closure-target-lift, closure-target-resumecost, closure-target-exitlabels, closure-target-savings")
Lift the single body execution under each nest of conditionals.
Compose the two paths through label exit and reload the result slot.
Use the failed prefix to compute the two test counts.
:::


# Returning through both dispatch chains
%%%
tag := "pap-dispatch-return"
%%%

:::definition "closure-target-induction" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.StructuredCallee") (autoDeps := false)
The induction hypothesis covers the selected callee after closure
consumption. It relates the source result to the returned word at the
caller's result kind and provides witness transport, runtime refinement
and one structured path from function entry to halt. It can pass a
further postcondition to the caller.
:::

:::theorem "closure-target-adaptorigin" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.adapted_internal_function, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.symbolicIndex") (autoDeps := false)
Subtract the import count from a successful function lookup. The
result indexes a symbolic definition of that name. If adaptation
succeeds, it also indexes the corresponding numeric function.
:::

:::proof "closure-target-adaptorigin"
Invert the first matching index. Transport its array entry through
the adapter's function map and add the preserved import count.
:::

:::theorem "closure-target-loweredrow" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowered_internal_function") (autoDeps := false)
For a uniquely named program, take a declaration with distinct
parameter names and known parameter kinds.
After either lowering and adaptation, a successful function lookup
recovers the exact ordered parameter bindings and numeric function.
Its arity counts erased parameters too. When the effective result kind
is known, the symbolic function returns that kind and the numeric
function returns one value.
:::

:::proof "closure-target-loweredrow" (uses := "closure-target-adaptorigin, pap-source-lowered")
Recover the source of the selected symbolic definition. Uniqueness
identifies the declaration. Invert lowering once to recover its name,
parameter fold and any known result. The fold pairs the parameter identifiers
with their classified kinds. Adaptation preserves both lengths.
:::

:::theorem "closure-target-adaptindex" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.saturatedClosure_targetFunction_of_adapt") (autoDeps := false)
A declaration call with no competing import and a known symbolic
row shape resolves after adaptation to an internal function with the
expected parameter count and one result.
:::

:::proof "closure-target-adaptindex" (uses := "closure-target-adaptorigin")
Separate the import prefix from the function array, then transport
the successful function lookup and the two lengths through adaptation.
:::

:::theorem "closure-target-internal" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.saturatedClosure_targetFunction_of_lowerWithClosureTargetFilter, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.saturatedClosure_targetFunction_of_lowerSupported, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.saturatedClosure_targetFunction_of_lowerSupportedWithClosureTargets, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.saturatedClosure_targetFunction_of_supportedFunction") (autoDeps := false)
For a resolved call with unique program names, successful checked
lowering and adaptation supply the index and signature facts for
the numeric declaration call. This holds for ordinary and explicitly
filtered lowering. A supported function supplies the ordinary case.
:::

:::proof "closure-target-internal" (uses := "closure-target-loweredrow")
Recover the lowerer's declaration rows and show that the code
declaration has no competing import. Validation gives parameter
uniqueness. Compute the parameter and result lengths on its row.
:::

:::theorem "closure-target-assemblepath" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papResumeAssembly_withFrames") (autoDeps := false)
At the selected case, given the related application snapshot,
allocation alignment and local bindings, the adapted argument prefix
takes one transition per instruction. It places the captured and new
arguments in reverse order above the caller's operands, leaving the
direct call and result store.
:::

:::proof "closure-target-assemblepath"
Identify the candidate body from its exact matcher. Apply the
structured argument assembly rule to its adapted prefix, retaining
the continuation and arbitrary surrounding frames.
:::

:::theorem "closure-target-wpread" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_body_read") (autoDeps := false)
For a declaration returning a variable, the exact return
postcondition fixes the physical local read and forces the final
store to equal the initial store.
:::

:::proof "closure-target-wpread" (uses := "pap-source-project-code")
Invert compilation and adaptation to expose the indexed read and
return. The weakest precondition excludes a failed read and identifies
the returned word. The function's terminal suffix remains arbitrary.
:::

:::theorem "closure-target-wpcallee" (parent := "execution") (uses := "closure-target-induction, closure-origin-callee") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_structured_of_wp") (autoDeps := false)
A projection satisfying the earlier callee hypothesis also supplies
the structured callee run, with the same postcondition.
:::

:::proof "closure-target-wpcallee" (uses := "closure-target-wpread, closure-target-projectionsteps")
The numeric lookup identifies the function. Read its argument from
the exact postcondition and execute the three projection steps.
Transport the source result between the coherent contexts.
:::

:::definition "closure-target-returnpair" (parent := "execution") (uses := "closure-target-testcount, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.DispatchReturn") (autoDeps := false)
Compare the ordinary and filtered tapes for a let in a common
module. Both must resume any caller suffix with the same result
write, store and locals related to the source result. Require
agreement on the first hit and four fewer transitions per removed
test in the visited prefix.
:::

:::theorem "closure-target-resumed" (parent := "execution") (uses := "closure-target-returnpair, closure-target-induction, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.structured_dispatch") (autoDeps := false)
For an ordinary supported caller with a resolved saturated application,
retain the live function. Assume the aligned runtime and tables, the
caller's local layout, room for the resolved captures after decrementing
the parent and a successful source take. One callee hypothesis gives the
complete comparison through return and the caller's let write. All
indices refer to the same module.
:::

:::proof "closure-target-resumed" (uses := "closure-origin-address, closure-origin-capacity, closure-origin-enumeration, closure-target-firstcase, closure-origin-consumed, closure-target-assemblepath, closure-target-internal, closure-origin-bindings, closure-target-callstore, closure-origin-instructions, closure-target-rowfilter, closure-target-rowcode, closure-target-sitecode, closure-target-savings, closure-target-paths, closure-origin-resume, closure-origin-write")
Enumerate the generated cases and locate the first hit. Its store
contains the application snapshot after the take. Assemble the
physical arguments and recover the actual internal function. Use
the callee result once and lift its call and write under both
dispatch prefixes. Transfer the result relation to the updated
caller and count the removed tests.
:::

:::theorem "closure-target-resumedprojection" (parent := "execution") (uses := "closure-target-returnpair, closure-target-candidates, closure-origin-safe, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_dispatch_return") (autoDeps := false)
When the resolved callee is a safe parameter projection
and the heap satisfies origin, the computed filter suffices. Require
a positive count or persistence, plus live heap captures for a shared
ordinary closure. Assume the state, alignment and room conditions. Both callers return to the
continuation with the projected value. The source runtime after
the take is also the runtime after the call.
:::

:::proof "closure-target-resumedprojection" (uses := "closure-origin-callee-weaken, closure-origin-ready, closure-origin-projection, closure-target-wpcallee, closure-target-resumed")
Use ownership and liveness to justify consumption. Origin keeps
the target name. Weaken the projection postcondition to the facts
needed for resumption and reuse the single structured execution.
:::


# How many tests can disappear?
%%%
tag := "pap-earlier"
%%%

:::definition "closure-target-earlier" (parent := "execution") (uses := "closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeFilteredProgram") (autoDeps := false)
Put the caller first, then any list of renamed binary projections,
then the selected projection. Keep the caller's reference-count
schedule unchanged.
:::

:::theorem "closure-target-earliernames" (parent := "execution") (uses := "closure-target-earlier, closure-target-scan, closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.targets_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.candidates_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.namesUnique_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.findDecl?_main_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.findDecl?_project_resumeFilteredProgram") (autoDeps := false)
Only the caller contributes a partial application site. If no
intervening declaration is named project, the scan retains just
the final projection. Fresh distinct names for the intervening
declarations give unique program names.
:::

:::proof "closure-target-earliernames"
Compute the scan on the caller, fold over the intervening return
bodies, then filter the declaration list. Evaluate both named
lookups in the same order.
:::

:::theorem "closure-target-earliersupport" (parent := "execution") (uses := "closure-target-earlier") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.wasmSupported_resumeFilteredProgram") (autoDeps := false)
Provided no added name shadows project, these programs satisfy
Wasm support for every schedule. This is a static check with no
claim that an arbitrary sequence of updates succeeds.
:::

:::proof "closure-target-earliersupport" (uses := "closure-target-earliernames, closure-origin-results")
Check the projections directly. For the caller, reuse hygiene and
reuse-capacity validation. Identify the captured declaration,
propagate its shape through the updates and check the application.
:::

:::definition "closure-target-earlierrows" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairCandidateRowFixed0, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairCandidateRowFixed1, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pairCandidateRowsFor, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.matchesClosureRow") (autoDeps := false)
For a binary projection of tagged objects the zero-capture row
creates a partial application. The one-capture row invokes the
declaration. Test each guard against a specified function, arity
and capture count.
:::

:::definition "closure-target-earlierprefix" (parent := "execution") (uses := "closure-target-earlierrows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.renamedProjectDecl, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.entryFirstPrefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projectFilteredPrefix") (autoDeps := false)
The expected failed prefix contains both rows of the caller and
each intervening declaration, then the partial application row of
project. Only that last row precedes the hit after filtering.
:::

:::theorem "closure-target-earlieremit" (parent := "execution") (uses := "closure-target-earlierrows, closure-target-earlierprefix, closure-target-rowtest") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileClosureCandidatesForTarget_renamedProject, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileClosureCandidatesForTarget_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileClosureCandidatesForTarget_entry, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.extraRenamedProjects_candidateRows, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.extraRenamedProjects_row_properties") (autoDeps := false)
Each preceding binary declaration emits exactly two rows at this
call. For added projections with a different name, both fail the
test for the live closure and both are discarded.
:::

:::proof "closure-target-earlieremit" (uses := "closure-origin-results")
Compute the parameter kinds and effective result of each
declaration. Expand the two legal capture counts. Concatenation
adds two rows per declaration.
:::

:::theorem "closure-target-earliercost" (parent := "execution") (uses := "closure-target-earlier, closure-target-earlierprefix") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeFilteredProgram_unfiltered_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeFilteredProgram_filtered_savings") (autoDeps := false)
With n added projections whose names differ from project, the
ordinary chain has 2n + 3 failed tests before the first hit. The
filtered chain has one. The saving is exactly 2n + 2 tests.
:::

:::proof "closure-target-earliercost" (uses := "closure-target-earliernames, closure-target-earlieremit, closure-target-rowfilter")
Concatenate the caller's two rows, the intervening rows and the
final pair. Compute the first matching position before and after
discarding rows by name.
:::


# How much interpreter fuel does dispatch require?
%%%
tag := "pap-fuel"
%%%

:::definition "closure-target-threshold" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ExecThreshold") (autoDeps := false)
An exact threshold specifies the interpreter outcome at every
fuel. At and above the threshold it is the stated outcome.
Below it the interpreter reports fuel exhaustion.
:::

:::theorem "closure-target-matchrun" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidate_run_matcher, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidate_nextStore_eq_of_matched_zero") (autoDeps := false)
A resolved matcher calls its host import at any fuel, including
zero, and leaves the rest of the operand stack intact. A failed
match preserves the store when its failure field was clear.
:::

:::proof "closure-target-matchrun"
Look up the host contract at the import index. The signature
consumes one word and produces one word. A zero match clears
only the failure field.
:::

:::theorem "closure-target-continueexec" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_append") (autoDeps := false)
A prefix and its continuation run with the same fuel. Only
fallthrough passes the new store and locals to the continuation.
:::

:::proof "closure-target-continueexec"
Induct on the prefix and inspect the first instruction's result.
:::

:::theorem "closure-target-nomatchfuel" (parent := "execution") (uses := "closure-target-threshold") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_all_miss") (autoDeps := false)
If the closure local holds the mapped address, the hosts meet
their contracts and the failure field is clear, a chain of n misses
traps at exactly n + 1 fuel. No following code executes.
:::

:::proof "closure-target-nomatchfuel" (uses := "closure-target-matchrun, closure-target-continueexec")
The final unreachable instruction requires one unit. Each failed
test preserves the store and enters the next conditional one
level deeper. Both exhaustion and the trap propagate out.
:::

:::theorem "closure-target-matchfuel" (parent := "execution") (uses := "closure-target-threshold, closure-target-testcount") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_first_match") (autoDeps := false)
Under the same lookup and host conditions, suppose the first
match returns one. If its body falls through with unchanged
operand stack at threshold b, the chain does so at b plus the
number of tests through that match.
:::

:::proof "closure-target-matchfuel" (uses := "closure-target-matchrun, closure-target-savings")
Evaluate the successful conditional and restore its operand stack.
Induct back through the failed prefix. Each enclosing conditional
adds one to the threshold, irrespective of the skipped suffix.
:::


# The budget inside the selected branch
%%%
tag := "pap-fuel-operands"
%%%

:::definition "closure-target-operand" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.TargetArgInstruction") (autoDeps := false)
Relate an erased argument to a zero constant and a variable to
the local read selected by the caller's bindings.
:::

:::theorem "closure-target-ordreads" (parent := "execution") (uses := "closure-target-operand") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.constructorArgs_target_forall₂, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.constructorArgs_target_mem_shape, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.constructorArgs_target_length, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.constructorArgs_target_per_position") (autoDeps := false)
An adapted argument row has exactly one such instruction per
source argument, in order. The symbolic code, ABI kinds and
physical code all have the same length as the argument list.
:::

:::proof "closure-target-ordreads"
Induct on compilation of the row. Invert adaptation of each
singleton, then read the resulting relation at each position.
:::

:::theorem "closure-target-capreads" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCaptureRows_adapted_mem_capture_instruction") (autoDeps := false)
In a supported function every adapted capture row uses only
zero constants, local reads and calls to imports.
:::

:::proof "closure-target-capreads"
Split adaptation at field boundaries. Erased fields produce zero.
For an actual projection the runtime operation resolves inside
the import table.
:::

:::theorem "closure-target-allreads" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_arg_reads") (autoDeps := false)
Alignment and the live application snapshot confine the whole
argument prefix to these three kinds of instruction.
:::

:::proof "closure-target-allreads" (uses := "closure-target-capreads, closure-target-ordreads")
Split the generated code into captures and ordinary arguments.
The snapshot supplies the capture kinds and the site supplies
the compiled ordinary arguments.
:::

:::theorem "closure-target-readfuel" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_succ_fallthrough_of_argReads, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_closureArgumentAssembly_withValues_append, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_closureArgumentAssembly_append") (autoDeps := false)
A successful read sequence of these three kinds falls through
identically at every positive fuel. An assembled argument row
therefore pushes its words in reverse order above any stack
and passes control to any continuation.
:::

:::proof "closure-target-readfuel" (uses := "closure-target-continueexec")
Imported calls inspect no recursive function body. Compare
each instruction at two positive budgets and use the finite
execution supplied by argument assembly.
:::

:::theorem "closure-target-writefuel" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.locals_set?_eq_self_of_get, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.locals_values_of_set?") (autoDeps := false)
A checked local write preserves the operand stack. Writing
back the word just read leaves the entire local state unchanged.
:::

:::proof "closure-target-writefuel"
Distinguish parameters from the remaining locals and use the
index of the successful read in the corresponding list.
:::

:::theorem "closure-target-callfuel" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_call_localSet_of_run_success, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_call_localSet_of_run_outOfFuel") (autoDeps := false)
At fuel f + 1 a call followed by a local store uses the callee's
result at fuel f. It propagates exhaustion or stores the returned
word above an unchanged caller stack when the write succeeds.
:::

:::proof "closure-target-callfuel" (uses := "closure-target-writefuel")
Unfold the call. Move the checked write across the temporary
operand stack and pop the returned word.
:::

:::theorem "closure-target-reloadfuel" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_reload_local_append, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_chain_reload_local_append") (autoDeps := false)
At positive fuel the compiler's result reload and the enclosing
let write cancel when the result local is readable, including
after a prefix that falls through.
:::

:::proof "closure-target-reloadfuel" (uses := "closure-target-continueexec, closure-target-writefuel")
Read the local, write back the same word and compose the two
instructions with the prefix and continuation.
:::

:::theorem "closure-target-returnlocal" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.run_return_local, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.run_localGet_zero") (autoDeps := false)
Consider any internal function with one result and a body that reads
a local and returns immediately. With the correct argument count and
a successful read, it returns the value above any caller suffix at
positive fuel. A leading local read exhausts at zero fuel even for an
arbitrary stack. The store is unchanged.
:::

:::proof "closure-target-returnlocal"
Separate the parameters from the caller suffix. The first instruction
requires positive fuel. The return consumes the retrieved value and
skips all later instructions.
:::

:::theorem "closure-target-projectfuel" (parent := "execution") (uses := "concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_run_succ, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_run_zero") (autoDeps := false)
An internal projection satisfying the declaration body contract
returns its physical word at every positive fuel and exhausts at
zero. Any caller stack suffix is preserved.
:::

:::proof "closure-target-projectfuel" (uses := "closure-target-wpread, closure-target-returnlocal")
Use the local read identified by the body proof. Split off the
function arguments and execute the read followed by return.
The return skips the terminal suffix.
:::

:::theorem "closure-target-branchfuel" (parent := "execution") (uses := "closure-target-threshold, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_body_threshold") (autoDeps := false)
A selected projection body with assembled operands of the
specified shape and a valid destination falls through at exactly
two units of fuel.
:::

:::proof "closure-target-branchfuel" (uses := "closure-target-readfuel, closure-target-projectfuel, closure-target-callfuel")
The argument prefix needs only positive fuel. One unit reaches
the internal call with zero remaining, and two units suffice to
return and write the result. At zero even the first instruction
cannot run.
:::

:::theorem "closure-target-resumefuel" (parent := "execution") (uses := "closure-target-threshold") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exec_threshold_resume") (autoDeps := false)
A chain with a positive fallthrough threshold and a readable
result local resumes arbitrary code at the original fuel once
that threshold is reached. Below it the continuation is skipped
and execution exhausts.
:::

:::proof "closure-target-resumefuel" (uses := "closure-target-continueexec, closure-target-reloadfuel")
Split at the chain boundary. On fallthrough cancel the reload
and write. Otherwise propagate exhaustion.
:::


# Reading the budget from the compiler
%%%
tag := "pap-fuel-rank"
%%%

:::theorem "closure-target-rowrank" (parent := "execution") (uses := "closure-target-testcount, closure-target-earlierrows, closure-target-rowtest, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidates_testedCount_eq_min_findIdx_matchesClosureRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidates_filter_map_source, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.closureCandidates_filter_testedCount_eq_min_findIdx_matchesClosureRow") (autoDeps := false)
For a related live closure, count tests by locating the first
matching source row and adding one, capped by the list length.
The same formula applies after filtering the source rows by name.
:::

:::proof "closure-target-rowrank" (uses := "closure-target-rowmatch")
The operation at each candidate matches precisely when its
symbolic matcher names the live function, arity and capture count.
Induct over the list and commute projection with filtering.
:::

:::definition "closure-target-rowbudget" (parent := "execution") (uses := "closure-target-earlierrows") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projectionDepth") (autoDeps := false)
For a successful projection add two to the capped first-match
count. This budget can be computed on symbolic rows alone.
An all-miss trap has a separate threshold.
:::

:::definition "closure-target-fuelpair" (parent := "execution") (uses := "closure-target-rowbudget, closure-target-testcount, closure-target-rowtest, concrete-runtime-relation") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.DispatchFuel") (autoDeps := false)
Compare two compiled call sites inside one adapted module.
Each resumes the same continuation from the same related state
when given its own budget. The difference counts removed tests
before the first match. The budgets cover dispatch and the
enclosing write, excluding the continuation's own requirements.
:::

:::theorem "closure-target-fuelprojection" (parent := "execution") (uses := "closure-target-fuelpair, closure-target-candidates, closure-origin-safe, closure-origin-room") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_dispatch_fuel") (autoDeps := false)
For a resolved saturated projection the ordinary call and the
call restricted to scanned names satisfy this comparison. Assume
a supported caller, related and aligned state, closure origin,
correct local layout, a positive count or persistence, room for
the resolved captures and a safe projection. Only a shared ordinary
closure needs live captures for the take.
:::

:::proof "closure-target-fuelprojection" (uses := "closure-origin-ready, closure-origin-projection, closure-origin-address, closure-origin-capacity, closure-origin-enumeration, closure-target-firstcase, closure-origin-consumed, closure-target-allreads, closure-target-branchfuel, closure-target-writefuel, closure-target-matchfuel, closure-origin-instructions, closure-target-rowfilter, closure-target-rowcode, closure-target-sitecode, closure-target-savings, closure-target-rowrank, closure-origin-resume, closure-target-resumefuel, closure-origin-write, closure-origin-bindings")
Origin retains the live name. Identify the same first success
in both chains and use the application snapshot to assemble its
operands. The projection proof supplies the source result and
the internal function body. Lift its two-unit threshold through
each prefix and read the counts off the generated rows.
:::


# Earlier declarations and exact costs
%%%
tag := "pap-fuel-earlier"
%%%

:::theorem "closure-target-extendsteps" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.execSteps_program_transfer") (autoDeps := false)
Changing the program while preserving every successful
declaration lookup preserves any finite sequence of nonterminal
machine steps. Only the program field changes.
:::

:::proof "closure-target-extendsteps"
Inspect the operations that consult declarations, including
closure invocation. Transfer the resulting step or external
request and induct along the execution.
:::

:::theorem "closure-target-earliersource" (parent := "execution") (uses := "closure-target-earlier, closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeFilteredProgram_steps, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeFilteredProgram_runProgram_done_obs_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeFilteredProgram_runProgram_outOfFuel_of_lt, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeFilteredProgram_runProgram_exact_fuel") (autoDeps := false)
Adding projections that do not shadow project leaves the
source answer and fuel threshold unchanged. For n balanced
count operations and arbitrary tagged inputs, execution returns
the selected input at n + 8 fuel and exhausts below it.
:::

:::proof "closure-target-earliersource" (uses := "closure-target-earliernames, closure-target-extendsteps, closure-target-sourcefuel, source-run-prefix, source-run-fuel-threshold, source-run-resume")
Transfer the original trace using lookup agreement. The final
return is unchanged. Transport each shorter prefix to identify
the machine state at exhaustion.
:::

:::theorem "closure-target-earlierdispatch" (parent := "execution") (uses := "closure-target-earlier, closure-target-earlierprefix, closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileClosureDispatch_resumeFilteredProgram_unfiltered, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileClosureDispatch_resumeFilteredProgram_projectFilter, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileClosureDispatch_resumeFilteredProgram_filtered") (autoDeps := false)
Ordinary dispatch compiles to the full earlier prefix followed
by the hit and a result reload. Scanning selects the singleton
name filter and leaves one failed row before the hit.
:::

:::proof "closure-target-earlierdispatch" (uses := "closure-target-earliercost, closure-target-earliernames")
Expand dispatch into its generated rows. Substitute the exact
row decomposition for each candidate array.
:::

:::theorem "closure-target-earlierlet" (parent := "execution") (uses := "closure-target-earlier, closure-target-earlierprefix, closure-origin-example") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileLetValue_applyPair_resumeFilteredProgram_unfiltered, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileLetValue_applyPair_resumeFilteredProgram_filtered") (autoDeps := false)
These are also the exact compiled let values at the pair
application when the closure local is bound and the supplied
argument has the tagged object kind.
:::

:::proof "closure-target-earlierlet" (uses := "closure-origin-pair-application, closure-target-earlierdispatch")
Compile the closure lookup and singleton argument, then apply
the two dispatch equations.
:::

:::definition "closure-target-earlierctx" (parent := "execution") (uses := "closure-target-earlier, closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeEntryContext, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeEntryRow") (autoDeps := false)
The entry context records two parameters, the closure and the
result local. Its expected function allocates the closure, performs
the count updates, dispatches and returns the saved result.
:::

:::theorem "closure-target-earlierbindings" (parent := "execution") (uses := "closure-target-earlierctx") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.addDeclarationParams_entry_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.refineNamedCallLocalKinds_body_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeEntryContext_localKinds_c_p") (autoDeps := false)
The parameter pass and named-call refinement yield exactly the
specified local kinds in the extended program when project is
unshadowed.
:::

:::proof "closure-target-earlierbindings" (uses := "closure-target-earliernames")
Check the entry parameters and traverse the count prefix.
The application through a variable needs no named-call update.
:::

:::theorem "closure-target-earlierentry" (parent := "execution") (uses := "closure-target-earlierctx") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileCode_entry_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.compileCodeCore_entry_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowerDeclWithClosureCandidates_entry_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowerDecl_entry_resumeFilteredProgram") (autoDeps := false)
Entry compilation and declaration lowering produce the specified
row for arbitrary cache names and candidate arrays, including
ordinary lowering.
:::

:::proof "closure-target-earlierentry" (uses := "closure-target-earlierbindings, closure-target-earlierlet, closure-origin-tape")
Compile allocation, the count prefix, the application and return.
Insert the computed bindings into the declaration compiler.
:::

:::theorem "closure-target-earlierdepth" (parent := "execution") (uses := "closure-target-earlier, closure-target-earlierprefix, closure-target-rowbudget, closure-origin-expected, closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resume_lowered_depths") (autoDeps := false)
With n earlier projections and no shadowing of project, the
two lowered entries differ only in their candidate chain.
The budgets for the live one-capture projection are 2n + 6
and 4. This computes a local cost before module validation.
:::

:::proof "closure-target-earlierdepth" (uses := "closure-target-earlierentry, closure-target-earlierdispatch, closure-target-earliercost")
Substitute the two actual dispatch chains into the lowered
entry. The full chain tests both rows of the caller and each
earlier projection, then both target rows. The filtered chain
tests just the target rows. Add two for the selected body.
:::


# When the caller comes first
%%%
tag := "pap-padding"
%%%

:::definition "closure-target-padmodule" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedModule") (autoDeps := false)
Move the caller to the front of the filtered module. Insert
renamed binary projections between it and the target. Export
all functions in declaration order and retain the runtime tables.
:::

:::theorem "closure-target-padvalidate" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.validateSupported_of_wasmSupported") (autoDeps := false)
Every supported source program passes executable validation.
:::

:::proof "closure-target-padvalidate"
Apply the support test at each declaration. Code declarations
also inherit the reuse capacity check from the program.
:::

:::theorem "closure-target-padlowerrows" (parent := "execution") (uses := "closure-target-earlier, closure-target-pair, closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.renamedProject_lowered_with_candidates, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.project_lowered_with_candidates, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeFilteredProgram_entry_lowered_filtered, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resumeFilteredProgram_decls_lowered") (autoDeps := false)
With no intervening declaration named project, the filtered
caller lowers to its original two-branch row. Each projection
lowers to a local read and return, preserving the declaration
name. Lowering the array preserves its order.
:::

:::proof "closure-target-padlowerrows" (uses := "closure-target-earlierdepth")
Use the exact entry equation. Compile the selected parameter
under the two bindings and induct over the added declarations.
:::

:::theorem "closure-target-padops" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectRuntimeOps_entry_pad_eq_single, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectRuntimeOps_projectRow_cons, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.collectRuntimeOps_entry_pad_eq") (autoDeps := false)
Return projections before or after an arbitrary caller contribute
no operations. Moving them and adding further such projections
preserves the collected runtime operations in order.
:::

:::proof "closure-target-padops"
The collector may start with a different capacity. Relate its
states by equality of the ordered array and agreement on set
membership. A local read and return preserve both.
:::

:::theorem "closure-target-padimports" (parent := "execution") (uses := "closure-target-earlier, closure-target-pair, closure-target-candidates") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.cachedDeclarationNames_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.externalImports_filterMapM_of_all_code, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.externalImports_filterMapM_resumeFilteredProgram, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.lowerSupportedWithClosureTargets_resumeFilteredProgram_of_functions") (autoDeps := false)
The extended source needs neither cached declarations nor
external imports. Given validation, the lowered function array
and agreement on collected operations with the filtered pair,
the supported lowerer reuses all its runtime tables.
:::

:::proof "closure-target-padimports" (uses := "closure-target-count")
The count operations and direct returns introduce no cache
references. Traverse the code declarations and use the existing
ABI check on the common operation list.
:::

:::theorem "closure-target-padlower" (parent := "execution") (uses := "closure-target-earlier, closure-target-padmodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_lower") (autoDeps := false)
Without shadowing project, lowering the extended source against
its scanned target names yields precisely the predicted module.
:::

:::proof "closure-target-padlower" (uses := "closure-target-earliersupport, closure-target-padvalidate, closure-target-padlowerrows, closure-target-padops, closure-target-padimports")
Combine source validation, declaration lowering and the ordered
collector equality. No uniqueness check is needed at this step.
:::

:::theorem "closure-target-padshape" (parent := "execution") (uses := "closure-target-padmodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPairModule_functionNames_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPairModule_shape") (autoDeps := false)
Suppose the new names are distinct and avoid main and project.
The extended module passes symbolic shape validation.
:::

:::proof "closure-target-padshape" (uses := "closure-target-padops, closure-target-keys, closure-target-prefixcheck, closure-target-tables")
Check the combined name list and every export. Reuse the import
keys, slot order and descriptor facts for the unchanged runtime
operations.
:::

:::theorem "closure-target-padcaller" (parent := "execution") (uses := "closure-target-padmodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.validatePairRow_of_checkIndex, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.validatePairRow_of_checkIndex_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPairModule_checkIndex_callSignature?_runtime, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPairModule_checkIndex_callSignature?_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.validatePairRow_padded") (autoDeps := false)
The filtered caller passes function validation in the new
module as long as project is unshadowed. Only the signature
lookups used by the caller have to be preserved.
:::

:::proof "closure-target-padcaller" (uses := "closure-target-declarations, closure-target-signatures, closure-target-flow")
The declaration index still finds the target and the imports
supply the same runtime signatures. Check capture, counts,
dispatch and the final return in that context.
:::

:::theorem "closure-target-padprojects" (parent := "execution") (uses := "closure-origin-expected") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.validateFunction_projectRow_renamed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.validateFunction_projectRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.arrayForM_validateFunction_cons_padTail") (autoDeps := false)
Each renamed projection validates in any symbolic module. A
validated leading function can be followed by the intervening
projections and the final target without a function check failure.
:::

:::proof "closure-target-padprojects"
The two locals are distinct and both have the required object
kind. Each return reads one of these locals and falls through
nowhere. Traverse the suffix with this check.
:::

:::theorem "closure-target-padvalid" (parent := "execution") (uses := "closure-target-padmodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_valid") (autoDeps := false)
Distinct new names avoiding main and project suffice for
validation of the entire symbolic module.
:::

:::proof "closure-target-padvalid" (uses := "closure-target-padshape, closure-target-padcaller, closure-target-padprojects")
Combine the shape and function checks. There are no lazy
cache initializers to validate.
:::


# Relocating the internal call
%%%
tag := "pap-relocation"
%%%

:::definition "closure-target-padphysical" (parent := "execution") (uses := "closure-target-padmodule, closure-target-branchtape, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedBody, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedProjection, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical") (autoDeps := false)
In the predicted physical module the caller is the first internal
function. With n added projections, its target index is the import
count plus n + 1. Each projection reads one of the two arguments.
The export table uses the adapter's lookup by declaration name.
:::

:::theorem "closure-target-padindex" (parent := "execution") (uses := "closure-target-padmodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papPad_findImportTarget?_declaration, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papPad_functions_findIdx?_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papPad_findFunctionTarget?_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.papPad_callIndex_project") (autoDeps := false)
In the absence of project shadowing the call resolves at precisely
that index. No runtime import can intercept the declaration call.
:::

:::proof "closure-target-padindex"
Invert lookup in the runtime import array. Check the last
function's name and rule out all earlier indices.
:::

:::theorem "closure-target-padnumeric" (parent := "execution") (uses := "closure-target-pair, closure-target-branchtape, closure-origin-indices") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.instructions_pairDispatch_of_callIndices_module, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.instructions_pairDispatch_of_imports, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.filtered_numeric_of_imports") (autoDeps := false)
For any module retaining the imports, the resolved target
index alone determines the adapted caller body. It changes
only the direct call inside the saturated branch.
:::

:::proof "closure-target-padnumeric" (uses := "closure-target-updates")
Adapt the capture and count sequence using the retained slots.
Assemble both branches with the supplied target index and
append the local write and return.
:::

:::theorem "closure-target-padadaptrows" (parent := "execution") (uses := "closure-target-padmodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.adapt_renamed_projectRow, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.adapt_padFunctions, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.globalDecls_padModule") (autoDeps := false)
Given the adapted caller body, adaptation of the full array
preserves the caller followed by the renamed projections and
the final target. No globals are generated.
:::

:::proof "closure-target-padadaptrows" (uses := "closure-target-adapted")
Apply the caller adaptation rule. Each remaining function reads
a known parameter and needs no terminal suffix. Induct on the
suffix and expand the empty cache.
:::

:::theorem "closure-target-padfunctions" (parent := "execution") (uses := "closure-target-padphysical, closure-target-padmodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_functions") (autoDeps := false)
When the target name is fresh the adapter produces exactly the
predicted function list, with the direct call at its new index.
:::

:::proof "closure-target-padfunctions" (uses := "closure-target-padindex, closure-target-padnumeric, closure-target-padadaptrows")
Insert the relocated declaration lookup into the numeric caller
equation and adapt the remaining functions in order.
:::

:::theorem "closure-target-padexports" (parent := "execution") (uses := "closure-target-padmodule") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pad_adapted_exports_cons, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pad_findExport_main, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pad_adapted_exports_eq_zipIdx, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.pad_adapted_exports_eq") (autoDeps := false)
The first public export resolves main to the import count. If
names are fresh and distinct, the entire export list pairs names
in order with successive function indices.
:::

:::proof "closure-target-padexports"
The caller is first even if a later name prints the same way.
For the full table use uniqueness of symbolic names to show that
lookup returns each function's position before printing the name.
:::

:::theorem "closure-target-padbridge" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.adapt_ok_bridge, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.resolveHosts_eq_of_imports_eq") (autoDeps := false)
Successful adaptation implies both validation judgments and
determines the functions and module fields constructed from
the source. Validated symbolic modules with identical imports
also resolve to identical host environments.
:::

:::proof "closure-target-padbridge"
Inspect both checks and the function traversal in the adapter.
After validation the resolver reads just the import array.
:::

:::theorem "closure-target-padaccept" (parent := "execution") (uses := "closure-target-padmodule, closure-target-padphysical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_adapt_iff") (autoDeps := false)
For fresh distinct names, adaptation succeeds exactly when the
predicted physical module validates. Every successful result has
that physical module.
:::

:::proof "closure-target-padaccept" (uses := "closure-target-padvalid, closure-target-padfunctions, closure-target-padadaptrows, closure-target-padbridge")
Substitute the validated symbolic module and adapted functions
into the compiler. Reduce the remaining branch on physical
validation, including the default fields of the actual record.
:::


# Which parts of the store move?
%%%
tag := "pap-relocation-run"
%%%

:::theorem "closure-target-padids" (parent := "execution") (uses := "closure-target-trace, closure-target-physical, named-entry-tagpair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.projection_with_ids") (autoDeps := false)
For either sharing policy on arbitrary tagged inputs, the
original filtered execution supplies a trace with any replacement
list of function identifiers. The refined return still holds.
:::

:::proof "closure-target-padids" (uses := "closure-target-prepare, closure-target-identity, closure-target-extend")
Prepare the inputs and follow the original execution. Extend
dispatch by the empty list and use the matcher operation to
recover the unchanged dispatch table in the final store.
:::

:::theorem "closure-target-padstart" (parent := "execution") (uses := "closure-target-padmodule, closure-target-padphysical, closure-target-physical") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_initial") (autoDeps := false)
The new initial store differs from the original filtered one
only in the list of function identifiers. Its length is the
import count plus the number of intervening projections plus two.
:::

:::proof "closure-target-padstart"
Expand both initial stores. The cache and host tables agree,
and all unused Wasm tables and memories have their initial values.
:::

:::theorem "closure-target-padcallee" (parent := "execution") (uses := "closure-origin-trial") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.run_projFn_at_idx, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.run_projFn_after_prefix, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.run_pad_project_callee") (autoDeps := false)
At the relocated position a binary projection exhausts at zero
fuel and returns the selected physical word at every positive
fuel. It leaves the store and the caller's stack suffix intact.
:::

:::proof "closure-target-padcallee" (uses := "closure-target-returnlocal")
Split the function list at the target. Remove the import offset
from the index, load the selected parameter and return it.
:::

:::theorem "closure-target-padmain" (parent := "execution") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.wasmModule_run_main0_return, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.wasmModule_run_main0_outOfFuel, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.wasmModule_run_main0_exact") (autoDeps := false)
For a two-input caller with two local slots in the first
internal position, an exact body threshold lifts to invocation
at the import count, with an arbitrary stack suffix.
:::

:::proof "closure-target-padmain"
Split the arguments from the suffix. Entry uses the same fuel
as the body and propagates exhaustion or the single result.
:::

:::theorem "closure-target-padreplay" (parent := "execution") (uses := "closure-target-trace, closure-target-physical, closure-target-branchtape") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.ProjectionTrace.replay") (autoDeps := false)
A filtered trace replays in any module with the same imports
and the indicated behavior at the projection call. The relocated
caller body returns at depth four and exhausts below four.
:::

:::proof "closure-target-padreplay" (uses := "closure-target-callslots, closure-target-body, closure-target-transfercounts")
Transfer host calls by import slot. Replay allocation, all
count updates, the two tests and the field read, then invoke
the relocated projection.
:::

:::theorem "closure-target-padrun" (parent := "execution") (uses := "closure-target-padphysical, closure-target-padmodule, closure-target-physical, named-entry-tagpair") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_run") (autoDeps := false)
The original and caller-first physical layouts produce the same
word for every input pair and stack suffix at fuel four and
above. Their final stores agree after replacing the function
identifiers. Both exhaust below four. This comparison concerns
the explicit layouts before deciding physical validation.
:::

:::proof "closure-target-padrun" (uses := "closure-target-padexports, closure-target-padstart, closure-target-padids, closure-target-padcallee, closure-target-padreplay, closure-target-padmain")
Start the extended trace from the predicted initial store.
Replay it using the last projection, and lift the resulting
body computation to the first exported function.
:::

:::theorem "closure-target-padresult" (parent := "execution") (uses := "closure-target-earlier, closure-target-padmodule, closure-target-padphysical, closure-target-candidates, named-entry-tagpair") (tags := "program-instance, retire-after-return") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_export") (autoDeps := false)
For balanced counts and fresh distinct names the compiler lowers
and validates the symbolic module and resolves its hosts.
Physical validation remains the condition for adaptation. Every
successful adaptation gives a single main export working for
all input tags and both sharing policies. The target threshold
is four and the source threshold is the count length plus eight.
:::

:::proof "closure-target-padresult" (uses := "closure-target-accepted, closure-target-padlower, closure-target-padvalid, closure-target-padbridge, closure-target-padaccept, closure-target-padrun, closure-target-earliersource")
Fix the compiler indices before choosing inputs. Resolve the
unchanged imports and identify the physical module of any
accepted compilation. Combine the two execution laws with the
same source observation and physical return relation.
:::

:::definition "closure-target-padprinted" (parent := "contracts") (uses := "closure-target-padexports") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPrintedExports") (autoDeps := false)
Record the printed Wasm export names produced by adapting a padded
filtered module: `"main"`, the printed names of the intervening
declarations in declaration order, and `"project"`.
:::

:::theorem "closure-target-padinterface" (parent := "execution") (uses := "closure-target-padprinted, closure-target-padphysical, closure-target-padexports") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_funcSig?_internal, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_funcSig?_project, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_funcSig?_counts, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_proj_sigs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_export_names, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_exports_funcSig?_isSome, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_checkInterface_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_checkInterface_iff") (autoDeps := false)
Every internal function in `paddedPhysical` has signature
`[i32, i32] -> [i32]`, and every imported runtime slot matches its
scheduled signature. Under distinct symbolic names disjoint from
`` `main `` and `` `project ``, every export index resolves and
physical interface validation succeeds if and only if
`paddedPrintedExports` has no duplicates, failing with
`"duplicate export name"` otherwise.
:::

:::proof "closure-target-padinterface" (uses := "closure-target-padexports")
Index into the caller and projection list for each internal signature
and reuse the import signature lemmas for the runtime slots. Use the
positional export table to confirm every `funcIdx` resolves, leaving
the duplicate-name test on `paddedPrintedExports`.
:::

:::theorem "closure-target-padbodyvalid" (parent := "execution") (uses := "closure-target-padphysical, closure-target-padinterface") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_entry_refs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_refs, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedBody_checkBranchDepth, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_branchDepth, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_entry_types, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_checkFuncStraight") (autoDeps := false)
Instruction references, branch-depth checking, and straight-line
operand-stack typing succeed unconditionally for every function in
`paddedPhysical`, independent of the export names.
:::

:::proof "closure-target-padbodyvalid" (uses := "closure-target-padinterface")
Discharge the relocated caller body from the fixed projection import
signatures, count import signatures, and relocated target slot
`imports.size + (extras.length + 1)`. Every intervening and final
projection body reuses the generic binary projection validation lemmas.
:::

:::theorem "closure-target-padaccepted" (parent := "execution") (uses := "closure-target-padresult, closure-target-padprinted, closure-target-padinterface, closure-target-padbodyvalid, closure-target-padaccept") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_validate_eq, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.paddedPhysical_validate_iff, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_adapt_iff_printed_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_adapt_of_printed_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_adapt_rejects_duplicate_printed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_export_accepted") (autoDeps := false)
Under symbolic name distinctness (disjoint from `` `main `` and
`` `project ``), physical validation of `paddedPhysical` and Talos
adaptation of `paddedModule` succeed if and only if
`paddedPrintedExports` is duplicate-free. When printed export
uniqueness holds, all four compiler stages succeed and discharge the
open validation premise of `padded_export`; when it fails, symbolic
validation still succeeds while physical validation and `FirTalos.adapt`
reject the module with `"duplicate export name"`.
:::

:::proof "closure-target-padaccepted" (uses := "closure-target-padresult, closure-target-padinterface, closure-target-padbodyvalid, closure-target-padaccept")
Combine `paddedPhysical_checkInterface_eq` with the unconditional body
validation theorems inside `validate_function_module`, then compose
with `padded_adapt_iff` and `padded_export`.
:::

:::theorem "closure-target-padcontrols" (parent := "execution") (uses := "closure-target-padaccepted, closure-target-padlower") (tags := "program-instance, retain-control") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.positiveExtras, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.positiveExtras_printed_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.positive_printed_export_control, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dupNameA, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dupNameB, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.duplicatePrintedExtras, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dupNameA_ne_dupNameB, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dupNameA_printed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.dupNameB_printed, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.duplicatePrintedExtras_not_nodup, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.duplicate_printed_export_rejection_control, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.padded_adapt_not_of_name_nodup_only") (autoDeps := false)
Positive and duplicate-printed-name controls separate symbolic and
physical acceptance for every balanced schedule. Two distinct helper
names printing as `"helper0"` and `"helper1"` pass full adaptation,
whereas two distinct macro-scoped names printing identically as
`"a.b._hyg.0"` pass lowering and symbolic validation yet are rejected
by Talos validation and `FirTalos.adapt` with `"duplicate export name"`.
Thus symbolic `Name` distinctness alone does not imply adaptation.
:::

:::proof "closure-target-padcontrols" (uses := "closure-target-padaccepted, closure-target-padlower")
Evaluate the printed names in the kernel and instantiate
`padded_adapt_of_printed_nodup` on `positiveExtras` and
`padded_adapt_rejects_duplicate_printed` on `duplicatePrintedExtras`.
:::

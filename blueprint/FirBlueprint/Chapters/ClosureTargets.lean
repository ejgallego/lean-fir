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

:::theorem "closure-target-width" (parent := "execution") (uses := "closure-target-pair") (lean := "FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_balanced_schedule_separating_filtered_width, FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets.exists_invocation_separating_filtered_import_width") (autoDeps := false)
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

import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Contracts.SuccessfulExport
import FirBlueprint.Targets.Admission
import FirBlueprint.Targets.NatAdd
import FirBlueprint.Targets.NatAddAdmission
import FirBlueprint.Targets.NatFragmentNamed
import FirBlueprint.Targets.NatFragmentEntryLaw
import FirBlueprint.Targets.NatFragmentBudget
import FirBlueprint.Targets.NatFragmentRooted
import FirBlueprint.Targets.NatFragmentStrict
import FirBlueprint.Targets.NatFragmentVacuity
import FirBlueprint.Targets.NatFragmentProviderEntry
import FirBlueprint.Targets.RootedSpineZero
import FirBlueprint.Targets.ExternalSiteCurrent
import FirBlueprint.Contracts.NatFragmentSupport
import FirBlueprint.Targets.NatFragment
import FirTalos.ConcreteRootedTerminal
import FirTalos.ConcreteFaultCorrectness
import FirTalos.ConcreteFinalLcnfTyping
import FirTalos.ConcreteSupportedPipeline
import FirTalos.ConcreteReturnOnlyPipeline
import FirTalos.ConcreteRegionEntry
import FirTalos.ConcretePublicationValidation

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Formal reference catalog (W6)" =>
%%%
tag := "w6-formal-catalog"
%%%

The {ref "compiler-argument"}[compiler argument] develops the first-reading
account from a concrete call to the successful-return guarantee. This catalog
records its contracts, checked Lean associations and open obligations. The
{ref "w6-source-boundary"}[catalog key] explains how to read the associations,
dependencies and status alongside the separate proof and trust evidence.

:::author "w6" (name := "FIR W6 proof lane")
:::
:::author "root" (name := "FIR integration owner")
:::

:::group "contracts"
Observable contracts
:::
:::group "compiler"
Compiler facts
:::
:::group "construction"
Heap construction
:::
:::group "execution"
Execution
:::
:::group "frontier"
Open obligations
:::

# Successful returns and the selected instance

:::definition "lcnf-hygiene-check" (parent := "contracts") (uses := "lcnf_phase_program") (lean := "Fir.LeanIR.ImpureHygiene.exprScoped, Fir.LeanIR.ImpureHygiene.declHygienic") (autoDeps := false)
For a list $`\Gamma` of free-variable identifiers and a Lean expression $`e`,
`exprScoped Γ e` collects the free variables of $`e` and checks that every
reported identifier belongs to $`\Gamma`.

For an impure declaration, `declHygienic` checks that its parameter and body
binder names are unique, its parameter and result type expressions are scoped
beneath the parameters, and its code is lexically scoped. The expression check
uses Lean's `collectFVars`; the code-scope and binder traversals are separate
FIR functions. Knowing what the checker computes is distinct from having
kernel equations with which to prove its result on a particular declaration.
:::

:::definition "declaration-support-check" (parent := "contracts") (uses := "lcnf_phase_program, lcnf-hygiene-check, abi-kinds-and-carriers") (lean := "Fir.Wasm.supportedDecl, Fir.Wasm.validateSupportedDecl, Fir.Wasm.validateSupported, Fir.Wasm.lowerSupported") (autoDeps := false)
The compiler checks each declaration before lowering. Declaration
support checks parameter identifiers and types, the result type
and the operations of a code body. Code declarations also pass
a separate reuse-capacity check. A successful lowering therefore
supplies local facts for any declaration selected by name.
:::

:::definition "closure-flow-check" (parent := "contracts") (uses := "lcnf_phase_program, abi-kinds-and-carriers") (lean := "Fir.Wasm.closureFlowSafeProgram") (autoDeps := false)
The closure-flow check starts every code body with an empty
shape table. It can reject a call through an incoming parameter
even when a specific caller supplies a valid closure. The full
supported export records this program-wide condition. The
{bpref "named-entry-row"}[initial frame] can be constructed from a
generated row and the evidence for the actual invocation.
:::

:::definition "wasm-support-check" (parent := "contracts") (uses := "declaration-support-check, closure-flow-check") (lean := "Fir.Wasm.WasmSupported, Fir.Wasm.supportedProgram") (autoDeps := false)
`WasmSupported p` means `supportedProgram p = true`. This Boolean check combines
support for every declaration, closure-flow safety and reuse-capacity safety.
Declaration support includes hygiene, distinct parameter identifiers, a known
result type, successful parameter classification and supported body operations.
It is a static compiler check; it does not itself assert successful lowering,
adaptation or source/target execution.
:::

:::definition "compiler-cache-name-table" (parent := "compiler") (uses := "lcnf_phase_program") (lean := "Fir.Wasm.cachedDeclarationNames") (autoDeps := false)
`cachedDeclarationNames p` traverses the code declarations of $`p`, collecting
names at explicit named-call sites with an empty argument array and avoiding
duplicates. Lowering retains this table in its contexts and in the symbolic
module's initializer field. This compile-time table differs from the source
runtime's current cache contents.

The implementation currently traverses code through the partial function
`collectCachedCallsCode`. A proof about a particular table therefore needs an
available equation for that traversal; the code's apparent absence of call
sites is not itself a Lean proof that the table is empty.
:::

:::definition "symbolic-module-validation" (parent := "contracts") (uses := "abi-kinds-and-carriers") (lean := "Fir.Wasm.validateModule, Fir.Wasm.checkInstruction, Fir.Wasm.checkInstructions, Fir.Wasm.collectLabels, Fir.Wasm.collectLabelsInstruction, Fir.Wasm.Module.lazyCacheInitializersValid") (autoDeps := false)
Write $`\operatorname{Valid}_{\mathrm{sym}}(M)` for the equation
`validateModule M = .ok ()`. This is acceptance by FIR's executable symbolic
validator. It checks module identities and references, initializer signatures,
and the operand-stack behavior of each function.

The instruction checker takes a module/function context, local and label
bindings, and an optional operand stack. A present stack lists semantic ABI
kinds, with the top last; `none` denotes unreachable fallthrough.
`checkInstruction` checks one instruction and `checkInstructions` checks a
sequence. A successful result records the optional fallthrough stack and
branches that still escape the sequence. Function validation requires no
escaping branch and, when fallthrough is reachable, a stack compatible with
the declared results. Before checking the stack, function validation requires
distinct local and label identifiers; `collectLabels` and
`collectLabelsInstruction` gather the labels occurring in nested instructions.

The public initializer summary `lazyCacheInitializersValid M` requires distinct
initializer names, each resolving to a nullary function with one result.
Successful module validation implies this summary. It does not by itself
prove source/target semantic preservation or acceptance by the separate Talos
validator. The symbolic instruction checkers and label collectors are now
total Lean definitions, with kernel-visible branch equations, public
instruction-list nil/cons rules and a label-collection flat-map rule. The
{bpref "symbolic-validator-straight-line-equations"}[straight-line equations]
record the clauses used below. The distinct compiler cache-name collector
remains partial, as described above.
:::

:::definition "supported-function-package" (parent := "contracts") (uses := "lcnf_phase_program, abi-kinds-and-carriers") (lean := "FirTalos.Concrete.ConcreteSupportedFunction") (autoDeps := false)
Fix a final impure program, context/code, symbolic module/function, adapted
module and resolved hosts. `ConcreteSupportedFunction` is static evidence:

* the program is supported with unique names, the context selects that program,
  and its local-kind row is exactly the selected function's binding row;
* successful production lowering selects the indexed symbolic function and an
  actual source declaration with this code body and the same function name;
* a selected effective result ABI occurs in the symbolic result row and is
  the declaration's effective result kind; local reads agree with numeric slots;
* adaptation and host resolution succeed, import/host counts agree, and runtime
  and external-call alignments hold;
* an indexed nonimport target function is found, its body is the adapted
  compiler core followed by the validation terminal suffix, and it has exactly
  one result.

The package contains these compiler/body equations and identities, not a
future execution or a current-step admission law.
:::

:::definition "supported-export-package" (parent := "contracts") (uses := "supported-function-package") (lean := "FirTalos.Concrete.ConcreteSupportedExport") (autoDeps := false)
For the same fixed compilation data and an export name,
`ConcreteSupportedExport` extends the supported-function package with exactly
one field: looking up that export in the adapted Wasm module returns the
package's target function index. Its result ABI is the effective ABI retained
by that function package, not an independently chosen classification.
:::

:::definition "generated-declaration-row" (parent := "contracts") (uses := "lcnf_phase_program, abi-kinds-and-carriers") (lean := "FirTalos.Concrete.ConcreteGeneratedDeclaration, FirTalos.Concrete.ConcreteGeneratedInternalDeclaration") (autoDeps := false)
Fix an impure program $`p`, declaration $`d` with code $`c`, compilation context
$`C`, symbolic module $`M` with function $`F`, and adapted module $`T`.
A *generated declaration row* records how this particular source body becomes
a target function. `ConcreteGeneratedDeclaration` retains the body-adaptation
relation, local-layout alignment and target terminal suffix. It also records
the position $`i` of $`F` in $`M`, its selected result kind, and the adapted
function at index $`j = |M.\mathrm{imports}| + i` in $`T`.

`ConcreteGeneratedInternalDeclaration` also connects this row to $`d` in $`p`.
It records the declaration lookup and body, the context's program and cache
table, and the parameter/local layout produced by
{name Fir.Wasm.addDeclarationParams}`addDeclarationParams`.
In particular, parameter identifiers are unique, the context's local kinds
match that layout, and the symbolic parameter row is the reversed parameter
local array. It retains the effective result kind and the internal call index.

These equations let an entry proof use the locals of the function that was
actually compiled. Module-wide support, validation and host alignment come
from a {bpref "supported-function-package"}[supported-function package]; an
execution theorem must still establish the behavior of the selected body.
:::

:::definition "concrete-export-termination" (parent := "contracts") (lean := "FirTalos.Concrete.ConcreteExportTerminatesWith") (autoDeps := false)
Fix host environment, Wasm module, export name, initial store, physical argument
list and postcondition on final stores/results. `ConcreteExportTerminatesWith`
means that some function index is the module's lookup result for that export
and satisfies `Wasm.TerminatesWith` from those data and that postcondition.

Here Talos's `TerminatesWith` means there is a threshold $`N` such that every
runner fuel at least $`N` produces a successful value list and store satisfying
the postcondition. This definition selects a named executable function; it is
not defined through structured small steps or `FinitePath`. A separate
adequacy theorem connects a derived structured execution to this judgment.
:::

:::definition "return-post" (parent := "contracts") (lean := "FirTalos.Concrete.RefinedReturnPost") (autoDeps := true) (uses := "physical-value-relation, concrete-runtime-relation")
A successful target return represents the exact source value at the specified
ABI kind. One refinement witness relates the live heap, globals, world and
ordered external trace, with no target runtime failure and the precise return
stack. The ABI is chosen by the export; existentially choosing a convenient
kind would weaken the contract.
:::

:::definition "lcnf-entry-condition" (parent := "contracts") (lean := "FirBlueprint.Contracts.LCNFEntryCondition") (autoDeps := false) (uses := "supported-export-package, concrete-state-relation, retained-reuse-facts")
For a fixed supported export and source external implementation, the entry
condition is the encoded parameter count together with the existing
`ConcreteReuseCapacityCacheAbiFrame`. This relates the source environment and
runtime to the initial target store and locals derived from the encoded
parameters. It carries value/heap representation and ownership, retained reuse
capacity and byte budget, installed primitive-handler laws, cache/global
agreement and closure-ABI/table facts. These are the existing frame's premises;
the new predicate does not prove them. It contains no compiler current-step
admission or future target execution. The source starts at the selected code
body through `sourceCodeState`; a
{bpref "named-source-entry"}[named-call entry] needs its separate
connecting argument.
:::

:::definition "successful-export-property" (parent := "contracts") (lean := "FirBlueprint.Contracts.P_success") (uses := "return-post, lcnf-entry-condition, supported-export-package, concrete-export-termination, executable_evaluation, finite-runtime, address-space") (autoDeps := false)
For the supported program/package/export $`p,M,e` and its fixed result ABI
$`A`, every related allowed invocation and successful finite source evaluation
must yield actual target export termination with {bpref "return-post"}[] and
exact source observation identity. The {ref "w6-notation"}[full property]
spells out the entry/cache/arity and external/resource conditions, quantified
arguments and observation-facing existential runtime conclusion.

The formal predicate fixes the supported export, an actual external
specification and its implementation. It quantifies the external, finite-runtime,
address-space and cache conditions, all entry data satisfying
{bpref "lcnf-entry-condition"}[], and every successful source evaluation.
For each scalar kind a {bpref "successful-export-refuted"}[generated reader]
violates this property. The {bpref "reader-criterion"}[exact criterion]
isolates the missing input condition for these readers.
The {bpref "nat-rooted-success"}[canonical Nat theorem] is vacuous.
The {bpref "nat-uniform-incompatible"}[entry and uniform resource
premises] cannot hold together. For a usable theorem, see the
{bpref "nat-body-paid"}[guarded body theorem] with its own budget.
The {bpref "nat-body-boundary"}[converse at actual free space]
additionally requires agreement on generated import failures.
A complete status on this definition means that the property has been defined;
it does not prove it for a program or close the
{bpref "compiler-return-preservation"}[intended public theorem].

:::

:::theorem "successful-export-from-admission" (parent := "execution") (uses := "successful-export-property, admission-interface") (lean := "FirBlueprint.Contracts.P_success_of_currentStepAdmission") (autoDeps := false)
For any fixed supported export, actual external specification and implementation,
uniform compiler current-step admission implies `P_success` for those data.
The property's external, resource, cache and entry conditions remain universally
quantified. This is the existing checked repackaging theorem; it constructs no
admission or new preservation result.
:::

:::proof "successful-export-from-admission" (uses := "conditional-return")
Introduce the property's conditions and successful evaluation, then apply the
production conditional-return consumer with its admission, address, cache,
arity and frame premises. The proof already exists in the contracts module.
:::

The fixed Stored instance and general compiler theorem remain open; those
compiler-owned facts still need proof.

## First whole-program instance

:::theorem "stored-export-instance" (parent := "execution") (owner := "w6") (tags := "open, statement-review") (priority := "high") (uses := "successful-export-property")
For the actual captured final impure program with selected entry
`Zip.Wasm.compressStored`, prove $`\FirSuccess{p_{\mathrm{stored}}}`
after its production supported-export assembly. The source nomination is
lean-zip `273d0d6cd9cab77c7f3489b0b0b1f6e543315d21` with zip-common
`4425bab1f9522307d77e8d485bc536149ba31c36`. The compiled module and result ABI
must be those supplied by the selected export.

This rough instance theorem remains open. It quantifies every related admitted
input, entry runtime and successful finite source evaluation, with the same
observation and return postcondition as the general target. Source primitive
laws, installed implementation conformance and finite resources remain explicit
execution contracts. A finite smoke corpus supplies separate validation evidence.
The {ref "retained-example-boundary"}[concrete account] identifies existing
source application and initializer theorems, plus the further bridges needed
for a released-byte roundtrip.
:::
:::proof "stored-export-instance" (uses := "conditional-return")
The current independent route checks the actual captured declarations/body,
export/ABI and lowering/adaptation equations, then constructs the program's
semantic admission and maintained-invariant facts. Concrete initializer blocks
already derive source/target paths and caller preservation; complete operation
coverage, intermediate provenance and heap-miss admission still need proof.
Supply the resulting admission to the existing conditional return consumer.
Its current interface quantifies every supported function and recursively
validated current outcome of this program; proving only the initializer's
reached states does not discharge that uniform law. Static validator acceptance
alone cannot supply these semantic premises.

A future route may specialize a corrected successor to
{bpref "validated-return"}[] and discharge this program's premises. That planned route
does not form a current proof dependency. The statement, quantified input scope
and retained conditions must stay the same when its proof route changes.
:::

## Reading this catalog
%%%
tag := "w6-source-boundary"
number := false
htmlSplit := .never
%%%

A checked Lean association describes a declaration in the loaded package; a
cited source review can explain a result outside that environment without
adding an association. A conditional theorem retains its hypotheses, while a
separate obligation constructs or discharges those hypotheses. Graph arrows
record mathematical dependencies, either inferred from Lean or explicitly
authored, for checked nodes as well as open obligations. Editorial tags do not
change computed status. Status does not replace the {ref "proof-trust"}[trust
account] or integration evidence; the
{ref "documentation-migration"}[source-reading account] collects the reviewed
revisions and their evidence boundaries.

# Contract and operation catalog

:::definition "fault-post" (parent := "contracts") (lean := "FirTalos.Concrete.RefinedFaultPost") (autoDeps := true)
A target trap represents the source's structured semantic fault under a common
heap/runtime witness. An unrelated target memory trap or ABI mismatch does not
satisfy this contract merely because both executions stopped.
:::

:::definition "concrete-prefix-observation" (parent := "contracts") (uses := "refinement-witness, concrete-value-relation, source-runtime-model") (lean := "FirTalos.Concrete.SourcePrefixObservation, FirTalos.Concrete.ConcretePrefixObservation, FirTalos.Concrete.ConcretePrefixObservationRel") (autoDeps := false)
A source prefix observation is its runtime world and ordered source event
array; a concrete prefix observation is the concrete runtime's world and
event array. `ConcretePrefixObservationRel` holds when there exists one
refinement witness under which their worlds are equal and `ConcreteTraceRel`
relates the concrete trace to the source trace. This observes no terminal
return value or final heap separately.
:::

:::definition "resumable-target-interface" (parent := "contracts") (lean := "FirTalos.Concrete.ConcreteResumableMachine") (autoDeps := false)
A `ConcreteResumableMachine` supplies a state type, a binary step relation and
a projection from each state to a concrete-host Wasm store. It is an abstract
interface, with no built-in structured Wasm control or progress law. The
structured machine is a particular implementation of this interface.
:::

:::definition "ranked-trace-simulation" (parent := "contracts") (uses := "resumable-target-interface, concrete-prefix-observation, executable_step_function, finite-transition-path") (lean := "FirTalos.Concrete.ConcreteRankedTraceSimulation") (autoDeps := false)
Fix source external implementation $`\varepsilon` and an abstract resumable
target. `ConcreteRankedTraceSimulation` supplies a source/target state relation,
a natural-valued rank on source states, and two laws. Related states have
related prefix observations. Every successful executable source inspection
from related states has a finite target path to a related successor; if that
path has length zero, the source rank strictly decreases. The target state
is the abstract interface's state, not definitionally `StructuredWasmState`.
:::

:::definition "prefix-contract" (parent := "contracts") (uses := "ranked-trace-simulation") (lean := "FirTalos.Concrete.ConcreteFiniteTraceCorrect") (autoDeps := false)
Fix the source implementation, an abstract resumable target $`T` and initial states
$`\sigma_0,\tau_0`. `ConcreteFiniteTraceCorrect` is the existence of one
ranked trace simulation relating those states:

$$`\begin{aligned}
&\exists S:\operatorname{ConcreteRankedTraceSimulation}(\varepsilon,T),\\
&\qquad S.\mathrm{relation}(\sigma_0,\tau_0).
\end{aligned}`
:::

Its {name FirTalos.Concrete.ConcreteRankedTraceSimulation.execSteps}`finite-prefix consequence`
matches every finite successful source path with a finite target path and
related world/ordered trace. The definition does not constrain the terminal
returned value; {bpref "return-post"}[] adds that separate requirement.

:::definition "admission-interface" (parent := "contracts") (lean := "FirTalos.Concrete.ConcreteStructuredCompilerCurrentStepAdmission") (autoDeps := true) (uses := "supported-function-package, executable_step_function")
The step proof needs a semantic operation contract whenever validated source
code advances. Current-step admission supplies the representation and operation
facts together with the exact resource cost. Its uniform law covers every
supported function, recursively validated current outcome and successful source
step at that outcome. The compiler
correctness argument must construct this law from compiled code and the
maintained invariant.

:::

:::definition "invocation-budget" (parent := "contracts") (uses := "concrete-runtime-relation") (lean := "Fir.Wasm.Concrete.MemoryState.AddressSpaceBudget") (autoDeps := false)
A particular heap has room for the reserved bytes if its cursor is
positive and the cursor plus the reserve fits within the address space.
An allocating step needs a separate argument that its charge fits
this reserve. The allocator determines the actual cursor movement.
:::

:::definition "address-space" (parent := "contracts") (lean := "FirTalos.Concrete.ConcreteStructuredCurrentStepAddressSpaceSafety") (autoDeps := true)
This law compares an admitted code step's recorded cost to the active
frame's remaining bytes. It quantifies over all related frames, including
the same one with its budget reduced to zero. Consequently it
{bpref "address-space-zero"}[forces zero cost] on every admitted advancing
code step in its domain. The law also covers
{bpref "address-local-code"}[locally adapted code] outside the body.
The {bpref "box-writer-vacuity"}[generated writer]
exhibits the problem and the {bpref "box-local-preservation"}[boxing proof]
uses resources for the actual invocation. The
{bpref "box-exact-outcome"}[converse] locates the first unpaid allocation.

:::

:::definition "finite-runtime" (parent := "contracts") (lean := "FirTalos.Concrete.ConcreteStructuredCurrentStepFiniteRuntimeSafety") (autoDeps := true)
Finite reference-count header headroom and saturated-closure capture capacity
at the selected validated step. This existing execution contract is retained,
separately from allocation address-space safety.
:::

## Source invariants and the assumptions they discharge

The {ref "admission-assumption-audit"}[assumption audit] explains why proving a
conditional consumer is different from constructing its premises. These nodes
give the existing interfaces mathematical homes and keep their application
obligations separate. The {bpref "source-invariant-rooted-return"}[return bridge]
now consumes the laws. A program proof still has to construct the laws
and justify the domain at which it uses them.

:::definition "entry-frame-bundle" (parent := "contracts") (uses := "concrete-state-relation, retained-reuse-facts") (lean := "FirTalos.Concrete.ConcreteReuseCapacityCacheAbiFrame, FirTalos.Concrete.ConcreteReuseCapacityPureExternalFrame") (autoDeps := false)
The entry frame combines current source/target state representation, retained
reuse capacity, ordinary-token ownership, local alignment and a concrete
address-space budget. It also carries cache/global correspondence, closure-table
and descriptor agreement, program-indexed closure ABI alignment, and the
integer/natural/scalar refinement laws of the installed handler table.

Those last fields are universally quantified implementation laws. The bundle
is not merely an encoding predicate on a single invocation. Its current-state
facts and its implementation theorems need separate justifications.
:::

:::definition "source-state-readiness" (parent := "contracts") (uses := "supported-function-package, executable_step_function") (lean := "FirTalos.Concrete.ConcreteStructuredSourceReadyAt, FirTalos.Concrete.ConcreteStructuredSourceAdmissionSafeAt") (autoDeps := false)
At a fixed source state, readiness quantifies over the supported compiler
focuses and recursively validated outcomes compatible with that state. For a
successful current source step it supplies the source/compiler operation facts:
return representation, call provenance, external response/domain evidence or
field typing, as applicable. It contains no matching target execution.

This is stronger than a successful validator check. It remains indexed by the
compiled package and is not established merely by naming the source state.
:::

:::definition "source-invariant-laws" (parent := "contracts") (uses := "source-state-readiness, executable_step_function") (lean := "FirTalos.Concrete.ConcreteStructuredSourceInvariantLaws") (autoDeps := false)
For a source-state predicate $`I`, the laws require that $`I(\sigma)` implies
current-state readiness and that every successful executable source step
preserves $`I`. Initialization is a separate obligation. Supplying this record
is not itself a construction of either law or of an admissible entry.
:::

:::definition "hereditary-source-readiness" (parent := "contracts") (uses := "source-state-readiness, executable_evaluation") (lean := "FirTalos.Concrete.ConcreteStructuredReachablySourceReady") (autoDeps := false)
Hereditary readiness at $`\sigma` means that every state reached from $`\sigma`
by any finite sequence of successful source steps satisfies current-state
readiness, including $`\sigma` itself. Concatenating paths proves preservation.
The hard obligation is establishing it initially. Treating that fact as a new
caller-supplied entry certificate would hide the missing proof.
:::

:::definition "compilation-source-contract" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "lcnf-hygiene-check, nat-fragment-source-rules")
For a selected final impure LCNF fragment, `SourceValid` combines unique
declaration names, scoped binders and uses, semantic operation signatures and
exact call arities, and the fragment's explicit borrow/ownership rules.
Semantic types are assigned by the source rules, not inferred from ABI lanes.
The first contract is the conservative Nat subset below: borrowed operands
are read nonconsumingly, let binders are fresh, and return selects a locally
produced literal/add result. Returning a borrowed input requires a later
ownership-transfer rule. The finite `SourceProgram` predicate supplies the
fragment's shape and source rules. The
{bpref "nat-source-sound"}[operational proof] covers this subset. Extending
the contract to more general LCNF remains open. Global admission, source
execution, implementation availability and future readiness are not evidence
fields of this static judgment.
:::

:::definition "compilation-backend-domain" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "abi-kinds-and-carriers, nat-fragment-backend-profile")
For fixed backend configuration $`B`, `BackendSupported` records the supported
constructs, source-to-ABI annotations and calling conventions, closure/reuse
policy and primitive import signatures. Its first Nat instance is exactly the
{bpref "nat-fragment-backend-profile"}[structural profile below]. The
{bpref "nat-fragment-guard-coverage"}[coverage theorem] connects these
requirements and source validity to the production support check. Successful
lowering/adaptation/resolution, installed primitive correctness and run capacity
are separate facts. General count,
serialization and engine-limit clauses remain reviewed extensions; no such
numeric sufficiency check is attributed to today's `WasmSupported` predicate.
:::

:::definition "nat-fragment-source-rules" (parent := "frontier") (owner := "w6") (tags := "statement-review") (uses := "lcnf_phase_program") (lean := "FirBlueprint.Contracts.NatFragment.SourceCode, FirBlueprint.Contracts.NatFragment.SourceProgram") (autoDeps := false)
The first syntax has exactly two distinct declarations, in either order: a
two-parameter code entry and the two-parameter `Nat.add` external, both assigned semantic signature
$`(\mathbb N,\mathbb N)\to\mathbb N`. Parameters are borrowed and distinct;
every call is exactly saturated with two in-scope Nat variables, which may
coincide. Natural literal/add lets introduce fresh names. There are no joins,
branches, recursive/internal calls, closures, mutation, RC instructions or
reset/reuse. Both declarations are safe, nonrecursive and have no level
parameters in this first contract.

The three syntax/ownership rules distinguish borrowed parameters from locally
produced let results and permit return only of a locally produced result.
Borrowed-input return requires a future ownership-transfer rule. The actual captured add
returns its fresh result and satisfies this structural case. `SourceProgram`
fixes this whole-program shape; `SourceCode` formalizes the
literal/add/locally-owned-return rules independently of stored annotations.
Its body checker is a finite membership test. Production annotation hygiene
and type classification are separate static obligations. The
{bpref "nat-source-progress"}[source transition proof] follows each
interpreter phase under the addition law.
:::

:::theorem "nat-fragment-body-check" (parent := "compiler") (owner := "w6") (uses := "nat-fragment-source-rules") (lean := "FirBlueprint.Contracts.NatFragment.checkSourceCode_iff") (autoDeps := false)
For every borrowed-name scope $`P`, produced-name scope $`L` and actual impure
body $`c`, the structural body checker reflects the source rules:
$$`\operatorname{checkSourceCode}(P,L,c)=\operatorname{true}
\quad\Longleftrightarrow\quad\operatorname{SourceCode}(P,L,c).`
This is soundness and completeness for finite body membership, including
scoped operand reads, fresh lets and a locally owned return. Whole-program
declaration constraints are stated separately in `SourceProgram`. Operational
source preservation and the production Wasm guard remain separate obligations.
:::
:::proof "nat-fragment-body-check"
Induct over the checker and the independent syntax derivation in the two
directions, respectively. Rejected constructors have no source-rule case.
:::

:::definition "nat-fragment-backend-profile" (parent := "frontier") (owner := "w6") (tags := "statement-review") (uses := "abi-kinds-and-carriers") (lean := "FirBlueprint.Contracts.NatFragment.CanonicalTObjectProgram") (autoDeps := false)
For the conservative Nat subset, the backend profile requires canonical impure
`tobject` expressions on all parameters, declaration results and let binders.
The external has the retained
source metadata `all: lean_nat_add` and the binary argument/result calling
convention. Production import construction uses module `lean.extern`, item
`Nat.add` and key `.external Nat.add`; the import signature is two `tobject`
parameters and one `tobject` result.
These ABI requirements are separate from the semantic Nat signatures.
This positive profile is read from the program's syntax and annotations;
neither `WasmSupported` nor a successful pipeline equation is a field.
Natural literals use the representation-polymorphic `tobject` lane at every
size. A later precise-`tagged` extension must check the source payload range:
at $`2^{63}` source literal evaluation allocates a heap natural, which cannot
satisfy the `tagged` value relation even though today's support check accepts
that annotation. Runtime capacity remains a separate invocation condition.
Operand representation, installed-runtime laws and target execution are not
part of this static profile.
:::

:::theorem "nat-add-fragment-membership" (parent := "compiler") (owner := "w6") (uses := "nat-add-capture, nat-fragment-source-rules, nat-fragment-backend-profile") (lean := "FirBlueprint.Targets.NatFragment.natAddSourceProgram, FirBlueprint.Targets.NatFragment.natAddCanonicalTObjectProgram") (autoDeps := false)
The actual captured program $`p_+` and its selected entry $`e_+` satisfy both
`SourceProgram p₊ e₊` and `CanonicalTObjectProgram p₊`. Thus this concrete
example belongs to the finite source fragment and its independent
annotation/import profile. This membership establishes neither operational
source soundness nor the production support guard.
:::
:::proof "nat-add-fragment-membership" (uses := "nat-add-capture-shape")
Use the capture's two declarations, borrowed distinct parameters, fresh binary
addition let and locally produced return to construct the source derivation.
Read the stored canonical annotations and external metadata to construct the
separate backend profile.
:::

:::theorem "nat-fragment-support-split" (parent := "compiler") (owner := "w6") (uses := "nat-fragment-source-rules, wasm-support-check") (lean := "FirBlueprint.Contracts.NatFragment.SourceProgram.staticSafety, FirBlueprint.Contracts.NatFragment.SourceProgram.wasmSupported_iff_supportedDecls") (autoDeps := false)
For every program satisfying `SourceProgram p e`, both production
`closureFlowSafeProgram p` and `reuseCapacitySafeProgram p` return `true`.
Consequently the full guard reduces exactly to the remaining declaration check:
$$`\operatorname{WasmSupported}(p)\quad\Longleftrightarrow\quad
\operatorname{all}_{d\in p.\mathrm{decls}}
\operatorname{supportedDecl}(p,d)=\operatorname{true}.`
These results hold uniformly over the entire finite source fragment, in either
declaration order, independently of annotations or an invocation. They leave
production declaration hygiene, ABI classification and operation support in
`supportedDecl`. The {bpref "nat-fragment-guard-coverage"}[guard theorem]
establishes those checks for the canonical profile.
:::
:::proof "nat-fragment-support-split"
Induct over the literal/add/return body rules for closure-flow and reuse safety,
then lift the result through either declaration order. Substitute both safety
equations into the definition of `supportedProgram` to obtain the equivalence.
:::

:::theorem "nat-fragment-guard-coverage" (parent := "compiler") (owner := "w6") (uses := "nat-fragment-source-rules, nat-fragment-backend-profile, wasm-support-check") (lean := "FirBlueprint.Targets.NatFragment.entryProfile, FirBlueprint.Targets.NatFragment.EntryProfile.wasmSupported") (autoDeps := false)
Every program satisfying `SourceProgram` and `CanonicalTObjectProgram`
passes the production `WasmSupported` guard.
:::
:::proof "nat-fragment-guard-coverage" (uses := "nat-fragment-support-split")
Extract a common profile in either declaration order. The object rows,
hygiene, exact parameter lists and external signature establish both
declaration checks. Apply the support split.
:::

## A source invariant for the Nat fragment

The source proof below allows arbitrary stored type annotations. The
compiler proof adds the canonical annotation profile when deriving
readiness. Both proofs use the actual small-step interpreter.

:::definition "nat-source-shape" (parent := "contracts") (uses := "nat-fragment-source-rules, nat-add-contract") (lean := "FirBlueprint.Targets.NatFragment.Source.Shape, FirBlueprint.Targets.NatFragment.Source.Shape.paramsScope, FirBlueprint.Targets.NatFragment.Source.Position, FirBlueprint.Targets.NatFragment.Source.ProvidesAdd") (autoDeps := false)
A source shape records the two successful declaration lookups,
the actual body and formals, and its source judgment. A position
counts the let binders traversed to reach a suffix. The handler
law requires an exact semantic sum response on each valid addition
request, including requests with arbitrary type metadata.
:::


:::theorem "nat-source-positions" (parent := "execution") (uses := "nat-source-shape") (lean := "FirBlueprint.Targets.NatFragment.Source.shape, FirBlueprint.Targets.NatFragment.Source.Position.checked, FirBlueprint.Targets.NatFragment.Source.provides") (autoDeps := false)
Every accepted source program has a shape, each of its positions
has a valid residual body, and the validation handler satisfies the
required primitive law.
:::
:::proof "nat-source-positions" (uses := "nat-fragment-source-rules, nat-add-realization")
Use distinct names to compute the two lookups, peel one source
rule at each let, and project the checked dispatcher equation.
:::


:::definition "nat-fragment-entry-meaning" (parent := "contracts") (uses := "nat-add-input-domain, source-heap-freshness, nat-fragment-values") (lean := "FirBlueprint.Targets.NatFragment.Source.Denotes, FirBlueprint.Targets.NatFragment.Source.Realizes") (autoDeps := false)
An environment denotes a valuation when every scoped name looks up
to a value related to its natural by `NatArgument` and every found
heap location precedes the cursor. The strict relation `Realizes`
also requires distinct heap keys and a bound on all listed locations.
The former suffices for execution. The latter is preserved from a
fresh source heap.
:::


:::definition "nat-source-growth" (parent := "contracts") (uses := "nat-fragment-entry-meaning") (lean := "FirBlueprint.Targets.NatFragment.Source.Growth, FirBlueprint.Targets.NatFragment.Source.Local, FirBlueprint.Targets.NatFragment.Source.Bindings") (autoDeps := false)
A growing runtime retains every lookup below the original cursor,
including dead cells and missing entries. Each added location holds
a live, nonpersistent natural above the tagging limit, with reference
count one. Globals and world are unchanged, the old trace is a prefix,
and freshness propagates. Bindings combine denotation with this frame
and require every produced heap pointer to lie above or at the original
cursor.
:::


:::theorem "nat-source-frame" (parent := "execution") (uses := "nat-source-growth, nat-fragment-formula, nat-source-shape") (lean := "FirBlueprint.Targets.NatFragment.Source.below, FirBlueprint.Targets.NatFragment.Source.freshLiteral, FirBlueprint.Targets.NatFragment.Source.Growth.refl, FirBlueprint.Targets.NatFragment.Source.Growth.append, FirBlueprint.Targets.NatFragment.Source.literalGrowth, FirBlueprint.Targets.NatFragment.Source.addGrowth, FirBlueprint.Targets.NatFragment.Source.Growth.retain, FirBlueprint.Targets.NatFragment.Source.Growth.localLiteral, FirBlueprint.Targets.NatFragment.Source.Growth.owned, FirBlueprint.Targets.NatFragment.Source.Denotes.realizes, FirBlueprint.Targets.NatFragment.Source.Denotes.pair, FirBlueprint.Targets.NatFragment.Source.Denotes.grow, FirBlueprint.Targets.NatFragment.Source.Denotes.bind, FirBlueprint.Targets.NatFragment.Source.Bindings.grow, FirBlueprint.Targets.NatFragment.Source.Bindings.bind, FirBlueprint.Targets.NatFragment.Source.Bindings.entry") (autoDeps := false)
Literal allocation and the addition response grow the runtime.
The parameter pair initializes the bindings. Growth preserves all
scoped meanings, and binding the new value extends them. Given a fresh
initial heap, each such denoting environment satisfies `Realizes`.
:::
:::proof "nat-source-frame" (uses := "nat-add-literal-domain, nat-fragment-write")
A large literal adds just the old cursor. Split lookups there,
below it and above it. For an addition the trace gains one event.
An earlier lookup therefore survives even if both operands alias.
Freshness rules out a duplicate when adding a cell.
:::


:::definition "nat-source-invariant" (parent := "contracts") (uses := "nat-source-shape, nat-source-growth, nat-fragment-formula, nat-fragment-metered-sites") (lean := "FirBlueprint.Targets.NatFragment.Source.result, FirBlueprint.Targets.NatFragment.Source.Predicts, FirBlueprint.Targets.NatFragment.Source.Invariant, FirBlueprint.Targets.NatFragment.Source.Holds, FirBlueprint.Targets.NatFragment.Source.stage, FirBlueprint.Targets.NatFragment.Source.resume, FirBlueprint.Targets.NatFragment.Source.Shape.externalEnv, FirBlueprint.Targets.NatFragment.Source.Advances, FirBlueprint.Targets.NatFragment.Source.Complete") (autoDeps := false)
The five cases are entry, body, staged addition, resumed value and
terminal yield. The suffix valuation predicts the original result.
The staged call retains the caller bindings and the two operands.
After the response, both the external environment and the saved caller
have meanings in the new heap. The indices count remaining advances
and charges. `Holds` hides those indices and the input values without
quantifying over future executions.
:::


:::theorem "nat-source-progress" (parent := "execution") (uses := "nat-source-invariant, unified-program-meter") (lean := "FirBlueprint.Targets.NatFragment.Source.Shape.enter, FirBlueprint.Targets.NatFragment.Source.materialize, FirBlueprint.Targets.NatFragment.Source.operands, FirBlueprint.Targets.NatFragment.Source.Shape.prepare, FirBlueprint.Targets.NatFragment.Source.Shape.invoke, FirBlueprint.Targets.NatFragment.Source.Shape.analysis, FirBlueprint.Targets.NatFragment.Source.Shape.fuel, FirBlueprint.Targets.NatFragment.Source.Invariant.growth, FirBlueprint.Targets.NatFragment.Source.bodyProgress, FirBlueprint.Targets.NatFragment.Source.Invariant.progress, FirBlueprint.Targets.NatFragment.Source.Invariant.preserve") (autoDeps := false)
Under the addition law an invariant state either yields its predicted
locally produced natural or advances to another invariant state. An
advance removes one transition and exactly its measured charge.
No successful-return hypothesis is needed.
:::
:::proof "nat-source-progress" (uses := "nat-source-positions, nat-source-frame, nat-fragment-cost-analysis")
Read operands by scope, compute the actual request with the stored
declaration types, apply the handler law, then restore the saved
environment. The let pays for the sum before invocation. Resumption
grows the heap and restoration binds the result at zero further cost.
:::


:::definition "nat-source-run" (parent := "contracts") (uses := "nat-source-invariant, nat-fragment-computation") (lean := "FirBlueprint.Targets.NatFragment.Source.Sound") (autoDeps := false)
Specify the state and the split of charges at every finite prefix,
the exact return threshold and observation, and ownership of the
result. A heap result has a new address and the exact ordinary cell
for the predicted natural.
:::


:::theorem "nat-source-sound" (parent := "execution") (uses := "nat-source-run, nat-fragment-source-rules") (lean := "FirBlueprint.Targets.NatFragment.Source.Invariant.prefix, FirBlueprint.Targets.NatFragment.Source.Invariant.runToEnd, FirBlueprint.Targets.NatFragment.Source.Shape.sound, FirBlueprint.Targets.NatFragment.Source.sound") (autoDeps := false)
`SourceProgram` suffices for this source theorem. Given two natural
inputs, the lookup bound and an implementation of addition, all
prefixes satisfy the invariant and the call returns at the predicted
fuel with the predicted charge.
:::
:::proof "nat-source-sound" (uses := "nat-source-progress, source-run-fuel-threshold")
Induct on the prefix to sum spent and remaining bytes, then on
the advance count to force a terminal yield. Apply the deterministic
fuel theorem at that yield. No backend profile enters the proof.
:::


:::theorem "nat-source-providers" (parent := "execution") (uses := "nat-source-shape, nat-source-invariant, unified-program-meter") (lean := "FirBlueprint.Targets.NatFragment.Source.Invariant.sameStep, FirBlueprint.Targets.NatFragment.Source.Invariant.sameRun, FirBlueprint.Targets.NatFragment.Source.providerIndependence") (autoDeps := false)
Any two handlers satisfying the addition law give identical raw
and metered results at every fuel on these inputs. This includes
the complete suspended state on fuel exhaustion.
:::
:::proof "nat-source-providers" (uses := "nat-source-progress")
All internal transitions are independent of the handler. At the
only external transition both handlers return the prescribed response.
Induct on fuel, retaining the invariant at the common successor.
:::


:::theorem "nat-selected-row" (parent := "execution") (uses := "nat-fragment-profile, supported-function-package") (lean := "FirBlueprint.Targets.NatFragment.Source.uniqueRow, FirBlueprint.Targets.NatFragment.Source.selectedBody") (autoDeps := false)
For any supported function of the profiled program, the selected
body is the entry body, the result kind is an object and the local
kinds are the profile's bindings.
:::
:::proof "nat-selected-row" (uses := "nat-fragment-generated-row")
The two successful lowerings give the same module. Its unique
function fixes the name, hence the declaration selected by lookup.
Read the body, result kind and local slots from that declaration
and the generated row.
:::

:::theorem "nat-source-ready" (parent := "execution") (uses := "nat-source-invariant, source-state-readiness, nat-fragment-backend-profile, nat-fragment-metered-sites") (lean := "FirBlueprint.Targets.NatFragment.Source.ofProfile, FirBlueprint.Targets.NatFragment.Source.Position.covered, FirBlueprint.Targets.NatFragment.Source.readyBody, FirBlueprint.Targets.NatFragment.Source.Invariant.ready, FirBlueprint.Targets.NatFragment.Source.Invariant.admission, FirBlueprint.Targets.NatFragment.Source.Invariant.readyAt") (autoDeps := false)
For the canonical profile, an invariant state satisfies FIR's
`ConcreteStructuredSourceReadyAt` at every compatible validated
focus. The generated row also admits the exact metered charge.
:::
:::proof "nat-source-ready" (uses := "nat-selected-row, nat-fragment-call-shape, nat-source-frame")
Every supported function in this singleton function table has the
same source declaration, local rows and effective result kind.
Transport those rows along the suffix. Derive the return type,
literal support or addition call shape directly from the bindings
and the actual compiler focus.
:::


:::theorem "nat-source-laws" (parent := "execution") (uses := "nat-source-invariant, source-invariant-laws, hereditary-source-readiness, nat-fragment-source-rules, nat-fragment-backend-profile") (lean := "FirBlueprint.Targets.NatFragment.Source.laws, FirBlueprint.Targets.NatFragment.Source.bodyEntry, FirBlueprint.Targets.NatFragment.Source.Holds.reachable, FirBlueprint.Targets.NatFragment.Source.canonicalSound, FirBlueprint.Targets.NatFragment.Source.entryLaws") (autoDeps := false)
A validated compilation of each canonical Nat program has the
production `ConcreteStructuredSourceInvariantLaws` for `Holds`.
Two natural inputs and the lookup bound initialize it at named
entry and at any entry body environment containing those bindings.
Readiness at every reachable state follows.
:::
:::proof "nat-source-laws" (uses := "nat-source-progress, nat-source-ready, nat-source-sound, nat-fragment-compiler-preservation")
Use local preservation and readiness for the two law fields.
Initialize the valuation from the two parameter lookups. Run the
prefix proof to derive hereditary readiness. This typed entry
result leaves the comparison with the full `LCNFEntryCondition`
separate.
:::


:::theorem "compilation-evidence-soundness" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "compilation-source-contract, compilation-backend-domain, compiler-runtime-interface, source-invariant-laws")
For the first fragment, prove that finite structural/type/ownership evidence
establishes the independent source judgment. From typed current invocation
data and separately specified source primitive laws, construct and preserve
the source invariant and derive the readiness required by the chosen consumer.
Current let-stage readiness can require handler availability; successful-call
conformance alone does not supply it. This is a primitive law, not static
LCNF evidence. Concrete simulation additionally combines compiler validation,
current representation, installed-runtime refinement and separate resource
laws. A record containing the desired semantic theorem is not checker
evidence. The body checker's equivalence with the static rules establishes
membership. The {bpref "nat-source-sound"}[source theorem] and
{bpref "nat-source-laws"}[production laws] establish the typed Nat case.
A proof for the complete application domain must still account for
entries outside the two-natural premise.
:::
:::proof "compilation-evidence-soundness" (uses := "nat-fragment-source-rules, nat-fragment-body-check, nat-fragment-backend-profile, nat-fragment-entry-meaning")
Use syntax-directed rules for the selected Nat fragment and prove each rule's
semantic consequence. Instantiate initialization, preservation and readiness
on the actual capture. The checked {bpref "nat-add-realization"}[validation
handler law] supplies the first Nat source availability/response obligation;
it does not follow from the static evidence. Keep the separately reviewed entry-domain comparison
and exact-root return connection visible.
:::

:::theorem "source-invariant-entry" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "lcnf-entry-condition")
For the chosen program and a concretely defined current-state predicate $`I`,
derive $`I(\sigma_0)` for every entry allowed by the fixed successful-return
contract. Derive it from the explicit input representation, initialization and
reviewed implementation/resource facts; do not assume admission, hereditary
readiness or future target execution. The {bpref "nat-source-laws"}[typed Nat initialization] uses
two natural arguments. The full entry contract does not state this
condition, and even {bpref "nat-source-shadow"}[distinct heap keys]
cannot be inferred from runtime representation alone.
:::
:::proof "source-invariant-entry"
Expand the entry frame and identify the producer of each needed source fact.
If an allowed entry does not imply a needed fact, expose that gap for contract
review rather than strengthening the input domain silently.
:::

:::theorem "source-invariant-preservation" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "executable_step_function")
For that same concrete predicate $`I`, prove that $`I(\sigma)` and a successful
source step $`\sigma\FirSourceStep\sigma'` imply $`I(\sigma')`. Include the
saved callers, heap lifetime and semantic operand facts needed at later uses.
A definition quantifying over all future ready states does not discharge this
construction for the intended initial inputs.
:::
:::proof "source-invariant-preservation"
Follow the actual source transitions and preserve the specified current-state
facts. Give every operation used by the selected program a preservation case;
reuse the same invariant at calls and their continuations. The
{bpref "nat-source-progress"}[Nat proof] implements this construction
for the typed source fragment.
:::

:::theorem "source-invariant-readiness" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "source-state-readiness")
For the same concrete predicate $`I`, derive current-state readiness from
$`I(\sigma)` at every compatible validated compiler focus. Construct the
operation-specific evidence from source facts and actual compilation equations;
do not hide a ready-made admission or target-execution certificate inside $`I`.
:::
:::proof "source-invariant-readiness"
Identify each semantic fact that validation does not establish. For an external
call, separate operand production, handler realization, metadata and ABI
alignment, and the source phase at which each fact is available.
The {bpref "nat-source-ready"}[Nat case] discharges the universal
focus quantifier for a single defined function.
:::

## From source invariants to the actual export

:::definition "source-invariant-initialized" (parent := "contracts") (uses := "lcnf-entry-condition") (lean := "FirBlueprint.Targets.Rooted.Initialized") (autoDeps := false)
For a supported export, every invocation satisfying the original
entry condition must establish the predicate at `sourceCodeState`.
This is a proof obligation on the chosen predicate.
:::


:::theorem "source-invariant-rooted-steps" (parent := "execution") (uses := "source-invariant-laws, rooted-execution-relation, ranked-trace-simulation, finite-runtime, address-space") (lean := "FirBlueprint.Targets.Rooted.advance, FirBlueprint.Targets.Rooted.simulation, FirBlueprint.Targets.Rooted.follow") (autoDeps := false)
Current readiness and the resource laws give one ranked step retaining
the selected root and precise returned kind. With invariant preservation,
any finite prefix retains invariant membership, a possibly extended
witness, the same root ABI and related observations.
:::
:::proof "source-invariant-rooted-steps" (uses := "rooted-step-matching")
At a code focus combine readiness and finite-runtime safety into
an admission for this step. Obtain its budget and invoke the rooted
code transition. The other six focuses already retain their evidence.
Pair the relation with the invariant and compose ranked paths.
:::


:::theorem "source-invariant-rooted-return" (parent := "execution") (tags := "conditional") (uses := "successful-export-property, source-invariant-laws, source-invariant-initialized") (lean := "FirBlueprint.Targets.Rooted.functionReturn, FirBlueprint.Targets.Rooted.exportReturn, FirBlueprint.Targets.Rooted.success") (autoDeps := false)
Given the production source invariant laws and initialization on the
full entry domain, `P_success` holds with the original external, resource
and cache conditions. The invocation theorem needs membership just at
the selected initial state. The internal function result also retains
the caller operand tail and terminal invariant.
:::
:::proof "source-invariant-rooted-return" (uses := "source-invariant-rooted-steps, rooted-entry, rooted-terminal-extraction")
Apply the rooted simulation to the successful source prefix. The empty
source continuation identifies the result with the original ABI.
Use structured yield adequacy to unwind any remaining labels, then
the exact export index and the original source observation. The proof
introduces no caller-supplied invariant in `P_success`.
:::


### Using the successful body run

:::definition "nat-rooted-current" (parent := "contracts") (uses := "nat-fragment-profile, source-state-readiness") (lean := "FirBlueprint.Targets.NatFragment.Source.Current, FirBlueprint.Targets.NatFragment.Source.Along") (autoDeps := false)
For every compiler context with the program and profile's exact
local rows, require source admission at a code control for every
reuse fact map. `Along` requires that fact at each finite prefix.
:::


:::theorem "nat-rooted-returning" (parent := "execution") (uses := "nat-rooted-current, nat-fragment-returns, hereditary-source-readiness") (lean := "FirBlueprint.Targets.NatFragment.Source.Along.before, FirBlueprint.Targets.NatFragment.Source.Along.ready, FirBlueprint.Targets.NatFragment.Source.returningReady, FirBlueprint.Targets.NatFragment.Source.bodyReady") (autoDeps := false)
For the canonical Nat fragment, a returning evaluation from the
selected body implies hereditary readiness. This covers an arbitrary
source environment, even one missing an unused argument.
:::
:::proof "nat-rooted-returning" (uses := "nat-fragment-call-replay, nat-source-ready, nat-selected-row")
Identify the sole internal declaration and its body at every valid
focus. Induct over the suffix, tracking types of produced values.
Recover operands at each successful addition. The saved frame and
external response lead back to the next suffix. The final return
can select only a produced value.
:::


:::theorem "nat-rooted-success" (parent := "execution") (uses := "successful-export-property, nat-fragment-source-rules, nat-fragment-backend-profile, symbolic-module-validation") (lean := "FirBlueprint.Targets.NatFragment.Source.success, FirBlueprint.Targets.NatFragment.Source.compiledSuccess") (autoDeps := false)
For each canonical Nat program, every supported export satisfies
`P_success` for the validation handler and every external specification.
One such package is constructed for the named entry. The
{bpref "nat-uniform-incompatible"}[incompatible premises] below
make the implication vacuous, including for bodies of cost zero.
:::
:::proof "nat-rooted-success" (uses := "nat-rooted-returning, source-invariant-rooted-return, nat-fragment-admission")
Use the preceding theorem on the return already quantified by
the property. Hereditary readiness follows from that run, so the
existing hereditary invariant laws and the invocation bridge apply.
No stronger entry assumption has been added.
:::


### Paying for just this invocation

:::definition "rooted-spine" (parent := "contracts") (uses := "code-step-admission, rooted-execution-relation, lcnf-entry-condition") (lean := "FirBlueprint.Targets.Rooted.Spine, FirBlueprint.Targets.Rooted.Focus") (autoDeps := false)
A source path has direct lets, pure external calls and a final return.
Each item records its production support and source transitions.
The validated focus retains the actual remaining bytes and the
export's result kind.
:::


:::theorem "rooted-binding-steps" (parent := "execution") (uses := "rooted-execution-relation, invocation-budget") (lean := "FirTalos.Concrete.ConcreteStructuredValidatedCodeOutcome.advance_directLetAtRoot_of_step, FirTalos.Concrete.ConcreteStructuredValidatedCodeOutcome.advance_pureExternal_stageAtRoot, FirTalos.Concrete.ConcreteStructuredValidatedExternalCallReadyOutcome.advance_bindAtRoot_of_step, FirTalos.Concrete.ConcreteStructuredValidatedExternalBindOutcome.advance_codeAtRoot_of_step") (autoDeps := false)
At a validated root, a supported direct binding can advance in
one source step. A supported pure external binding advances through
staging, call and restoration. The binding's charge must fit the
current reserve. The continuation keeps the root result kind.
:::
:::proof "rooted-binding-steps" (uses := "code-step-admission")
Invert the validation of the current binding. Carry its root
agreement through the immediate transition or the two intermediate
external controls. Restore the agreement when writing the local.
:::

:::theorem "rooted-return-step" (parent := "execution") (uses := "rooted-execution-relation, code-step-admission") (lean := "FirTalos.Concrete.ConcreteStructuredValidatedCodeOutcome.advance_returnPreciseAtRoot_of_step") (autoDeps := false)
An admitted return at a validated root advances to a precise
return outcome with the selected result kind.
:::
:::proof "rooted-return-step" (uses := "concrete-value-relation")
Transport the represented local through the return instructions
and retain agreement with the root result kind.
:::

:::theorem "rooted-focus-step" (parent := "execution") (uses := "rooted-spine") (lean := "FirBlueprint.Targets.Rooted.focus, FirBlueprint.Targets.Rooted.Focus.stepDirect, FirBlueprint.Targets.Rooted.Focus.stepExternal") (autoDeps := false)
A validated initial state supplies the focus. Given enough reserve
for one supported binding, the target reaches the next focus with
exactly that charge subtracted.
:::
:::proof "rooted-focus-step" (uses := "rooted-binding-steps")
Advance a direct let once. For an external call, compose staging,
the host response and restoration of the binding. Both paths
preserve validation at the root.
:::


:::theorem "rooted-budget" (parent := "execution") (uses := "rooted-spine, lcnf-entry-condition, return-post, concrete-export-termination") (lean := "FirBlueprint.Targets.Rooted.Spine.follow, FirBlueprint.Targets.Rooted.spineExport") (autoDeps := false)
If the sum of the charges fits the entry reserve, a successful
terminal state yields the exact export return.
:::
:::proof "rooted-budget" (uses := "rooted-validated-entry, rooted-focus-step, rooted-return-step, rooted-terminal-extraction")
Induct on the source path. Pay each binding from the current
reserve, keeping the balance for the tail. Compose the target
paths and extract the terminal yield.
:::


:::theorem "rooted-uniform-zero" (parent := "execution") (uses := "rooted-spine, address-space") (lean := "FirBlueprint.Targets.Rooted.Spine.zero_of_uniform") (autoDeps := false)
For any implementation and any related focus, uniform address
safety forces the sum of the remaining charges to be zero.
:::
:::proof "rooted-uniform-zero" (uses := "rooted-focus-step, address-space-zero")
At each focus the uniform law makes the current charge zero.
This lets the simulation reach the next focus even when the reserve
is empty. Induct on the remaining path.
:::


:::definition "nat-rooted-route" (parent := "contracts") (uses := "rooted-spine, unified-program-meter, nat-fragment-metered-sites") (lean := "FirBlueprint.Targets.NatFragment.Source.Routed") (autoDeps := false)
The path for the chosen implementation ends in the validation
observation. Its price equals the validation meter at one more than
the number of source body transitions.
:::


:::theorem "nat-rooted-paid" (parent := "execution") (uses := "nat-rooted-route, nat-source-shape, lcnf-entry-condition, concrete-export-termination, return-post") (lean := "FirBlueprint.Targets.NatFragment.Source.routed, FirBlueprint.Targets.NatFragment.Source.bodyRoute, FirBlueprint.Targets.NatFragment.Source.paidReturn") (autoDeps := false)
Given a Nat entry profile, a supported export with the program's
cache table, an addition implementation and the actual entry frame,
a returning validation run determines the charge. If it fits the
frame, the adapted export terminates at the selected ABI with the same
source observation.
:::
:::proof "nat-rooted-paid" (uses := "nat-fragment-call-shape, nat-fragment-call-replay, nat-selected-row, rooted-budget")
Use the recovered operands to instantiate the handler law at the
actual declaration request. Construct the direct and external cases
of the path, counting the two intermediate controls at zero. Apply
the budget theorem. This use of the entry frame still requires its
global handler-refinement fields.
:::


## Which argument kinds must agree?

A source argument can have a more precise type than the parameter.
For example, the declared parameter can accept both tagged and
heap objects while the argument is known to be tagged. The
original admission constructors and the underlying simulation
use that information differently.

:::theorem "pure-row-criterion" (parent := "execution") (uses := "external-call-shape, code-step-admission, signed-requests, abi-kind-refinement") (lean := "FirBlueprint.Targets.Rooted.rows, FirBlueprint.Targets.Rooted.natAdd_iff, FirBlueprint.Targets.Rooted.signed_iff") (autoDeps := false)
Production pure admission forces equality of the argument and
parameter rows at any call shape for that let. For a successful
validation `Nat.add` site with `tobject` result this equality
is sufficient. On the four signed operations the exact test
also requires that the response be a heap integer response.
:::
:::proof "pure-row-criterion" (uses := "nat-add-admission-from-call, signed-admission")
Recover a second call shape from admission. The let value
fixes the name and argument list. Lookup fixes the declaration.
Comparing signatures and compiled arguments gives equality.
Apply the corresponding result-family criterion for sufficiency.
:::


:::definition "pure-response-shape" (parent := "contracts") (uses := "source-runtime-model, external-call-shape, invocation-budget") (lean := "FirTalos.Concrete.PureExternalResultShape, FirTalos.Concrete.PureExternalResultShape.resultKind, FirTalos.Concrete.PureExternalResultShape.response, FirTalos.Concrete.PureExternalResultShape.cost, FirTalos.Concrete.ConcreteExternalCallEvidence") (autoDeps := false)
A pure result shape fixes the result ABI, semantic response
and physical price. Call evidence records the operation step
and all transports needed to resume the caller.
:::


:::theorem "pure-response-host" (parent := "execution") (uses := "pure-response-shape, concrete-value-relation, concrete-runtime-relation, invocation-budget") (lean := "Fir.Wasm.Concrete.ConcreteRuntimeRel.invoke_pure_integer_result_refines_of_budget, FirTalos.Concrete.ConcreteRuntimeRel.invoke_pure_natural_result_refines_of_budget, FirTalos.Concrete.integerExternalStep_of_budget, FirTalos.Concrete.naturalExternalStep_of_budget, FirTalos.Concrete.scalarExternalStep") (autoDeps := false)
Under the corresponding handler and reserve assumptions, pure
integer, natural and scalar calls produce represented outputs.
The allocating cases also provide the residual budget.
:::
:::proof "pure-response-host" (uses := "abi-kind-refinement")
Apply the handler law at the related request. In the allocating cases
the checked allocator supplies the heap and its remaining capacity.
:::



:::theorem "pure-response-advance" (parent := "execution") (uses := "external-call-shape, rooted-spine, invocation-budget") (lean := "FirBlueprint.Targets.Rooted.pureAdvance") (autoDeps := false)
From a validated body focus at such a site, construct all
three source transitions and the generated Wasm path. The
path takes the argument prefix length plus two steps. The
continuation has the original root ABI and its residual budget.
Staging and the destination write leave the cursor unchanged.
:::
:::proof "pure-response-advance" (uses := "paid-external-pure, paid-external-advance")
Read the three handler laws at this focus and specialize the
paid response law to the actual shape. The general binding step
supplies the continuation and identifies the updated runtime.
Project the cursor equality carried by this response.
:::


:::definition "pure-paid-body" (parent := "contracts") (uses := "external-call-shape, reuse-budgeted-direct, source-runtime-model, invocation-budget") (lean := "FirBlueprint.Targets.Rooted.PaidBody") (autoDeps := false)
Derive a body from direct lets, pure responses and a typed
return. Count one advance per direct let and return, three
per external let. Add the direct costs and the prices of the
actual response representations. No source path is required
as input.
:::


:::definition "pure-cursor-syntax" (parent := "contracts") (uses := "pure-paid-body") (lean := "FirBlueprint.Targets.Rooted.LiteralOrCall, FirBlueprint.Targets.Rooted.Priced") (autoDeps := false)
Restrict the direct lets of a paid body to natural literals
at the ordinary object result kind. External calls still use
the actual response shape. A final return is free.
:::


:::theorem "pure-literal-cursor" (parent := "execution") (uses := "pure-cursor-syntax, rooted-spine, invocation-budget") (lean := "FirBlueprint.Targets.Rooted.storeDetermined, FirBlueprint.Targets.Rooted.literalCursor, FirBlueprint.Targets.Rooted.directAdvance") (autoDeps := false)
Two let simulations for the same code, initial state and slot
produce the same store. At a direct step of the restricted body,
the validated successor therefore moves the cursor by exactly
the natural literal cost.
:::
:::proof "pure-literal-cursor" (uses := "direct-admission")
Choose an empty suffix and ask each continuation to identify its
store. Compare the deterministic executions at a common fuel.
Resolve the natural literal import in the given function, simulate
its allocation and identify the store in the general direct rule.
The direct admission excludes a named call.
:::


:::theorem "pure-paid-export" (parent := "execution") (uses := "pure-paid-body, pure-cursor-syntax, rooted-spine, lcnf-entry-condition, return-post, concrete-export-termination") (lean := "FirBlueprint.Targets.Rooted.PaidBody.follow, FirBlueprint.Targets.Rooted.PaidBody.terminalExport, FirBlueprint.Targets.Rooted.PaidBody.exportsWithCursor, FirBlueprint.Targets.Rooted.PaidBody.exports") (autoDeps := false)
At a supported export with matching cache names and enough
reserved bytes, the derivation determines the terminal runtime,
the exact FIR observation and minimum fuel, one more than its advance
count. The compiled export terminates with the refined value
at its selected result ABI. For the restricted syntax the final
store’s heap cursor is the initial cursor plus the entire charge.
:::
:::proof "pure-paid-export" (uses := "pure-response-advance, pure-literal-cursor, direct-admission, rooted-terminal-extraction, source-run-fuel-threshold")
Induct through the validated focus. Each step supplies its own
source path and leaves the suffix price available. Extract
the terminal yielded value, then use structured adequacy and
the deterministic source fuel theorem.
:::


:::definition "signed-response-shape" (parent := "contracts") (uses := "signed-response, pure-response-shape") (lean := "FirBlueprint.Targets.Rooted.signedShape") (autoDeps := false)
Classify a signed result by the response it produced. The
tagged case uses the natural shape at the unsigned payload.
:::


:::theorem "pure-paid-numbers" (parent := "execution") (uses := "pure-paid-body, signed-response-shape, signed-requests, nat-add-contract, supported-export-package, lcnf-entry-condition") (lean := "FirBlueprint.Targets.Rooted.signedShape_eq, FirBlueprint.Targets.Rooted.object, FirBlueprint.Targets.Rooted.addStep, FirBlueprint.Targets.Rooted.signedStep, FirBlueprint.Targets.Rooted.signedExport") (autoDeps := false)
For implementations satisfying the corresponding source
clause, recover the actual operands and insert the exact
addition or signed price into a derivation. For a single
signed call returning its destination at `tobject`, the call
shape and paid entry give FIR body fuel five and the refined
export, including when the validation result is tagged.
:::
:::proof "pure-paid-numbers" (uses := "pure-paid-export, signed-realization, nat-add-realization")
Use the handler law on the semantic response already stored
in the call shape. For a signed value the tag decision fixes
both response and allocation price. Its reference has the
object-family ABI, so returning the bound destination takes
one final source advance.
:::


## Inhabiting the Nat entry frame

A generated addition supplies precise ABI metadata. The entry
frame asks about every related request, including requests that
the generated import could never issue. This distinction affects
which implementation can inhabit the frame.

:::definition "nat-rooted-frame" (parent := "contracts") (uses := "nat-fragment-profile, entry-frame-bundle, supported-export-package") (lean := "FirBlueprint.Targets.NatFragment.Provider.Generated, FirBlueprint.Targets.NatFragment.Provider.inputs, FirBlueprint.Targets.NatFragment.Provider.witness, FirBlueprint.Targets.NatFragment.Provider.stack, FirBlueprint.Targets.NatFragment.Provider.Refines") (autoDeps := false)
The entry pairs the generated declaration with its supported
export, including the common target function, result ABI and cache
layout. Bind the source inputs in declaration order and put the
physical words on the stack in reverse order. A concrete table
must refine the integer, natural and scalar responses of the
chosen source handler.
:::


:::definition "nat-rooted-handlers" (parent := "contracts") (uses := "binary-natural-provider, nat-add-contract") (lean := "FirBlueprint.Targets.NatFragment.Provider.addOnly, FirBlueprint.Targets.NatFragment.Provider.normalize, FirBlueprint.Targets.NatFragment.Provider.handler, FirBlueprint.Targets.NatFragment.Provider.wrongResult") (autoDeps := false)
Restrict source validation to `Nat.add`. On the concrete side,
supply two `tobject` parameter kinds and the `tobject` result kind
before calling the checked binary provider. Keep names, Lean types
and argument lanes intact. The test request changes only the
result kind of an addition to `uint64`.
:::


:::theorem "nat-rooted-strict" (parent := "execution") (uses := "nat-rooted-handlers, nat-source-shape, lcnf-entry-condition") (lean := "FirBlueprint.Targets.NatFragment.Provider.wrongRelated, FirBlueprint.Targets.NatFragment.Provider.strictFails") (autoDeps := false)
For any source implementation that provides addition, the strict
concrete provider fails the universal natural-result law in the
entry frame. This is compatible with its import-local proof.
:::
:::proof "nat-rooted-strict" (uses := "nat-add-immediate-entry, nat-runtime-implementation")
Use immediate zeros in the empty runtime. The request relation
checks the argument kinds and the source result type, leaving the
concrete result kind free. Allocation succeeds, yet the strict
provider rejects the test request before decoding its inputs.
:::


:::theorem "nat-rooted-refinement" (parent := "execution") (uses := "nat-rooted-frame, nat-rooted-handlers, nat-source-shape, nat-add-contract, concrete-runtime-relation") (lean := "FirBlueprint.Targets.NatFragment.Provider.canonical, FirBlueprint.Targets.NatFragment.Provider.addition, FirBlueprint.Targets.NatFragment.Provider.implements, FirBlueprint.Targets.NatFragment.Provider.responseInj, FirBlueprint.Targets.NatFragment.Provider.integer, FirBlueprint.Targets.NatFragment.Provider.scalar, FirBlueprint.Targets.NatFragment.Provider.widen, FirBlueprint.Targets.NatFragment.Provider.normalized, FirBlueprint.Targets.NatFragment.Provider.natural, FirBlueprint.Targets.NatFragment.Provider.handler_refines") (autoDeps := false)
The restricted source implementation provides addition and
implements the exact addition specification. The concrete
implementation satisfies the integer, scalar and natural laws.
It agrees with the strict provider on every canonical request.
:::
:::proof "nat-rooted-refinement" (uses := "nat-add-success-domain, nat-runtime-implementation, nat-fragment-values")
The response heap and value determine the returned natural.
Neither a scalar nor the allocated integer response has the same
shape. Widen each natural argument to the general object lane,
then apply the checked binary handler at the declared signature.
:::


:::definition "nat-rooted-invocation" (parent := "contracts") (uses := "nat-rooted-frame, lcnf-entry-condition, nat-fragment-computation, nat-fragment-profile, nat-rooted-handlers, return-post, nat-add-runner, invocation-budget") (lean := "FirBlueprint.Targets.NatFragment.Provider.Decoded, FirBlueprint.Targets.NatFragment.Provider.Calls") (autoDeps := false)
The invocation records the actual
entry, the named run and its cost. When the reserve covers that
cost, one final store and result list satisfy the return relation,
decode to the formula and occur at exactly the positive Wasm depths.
:::


:::theorem "nat-generated-entry" (parent := "execution") (uses := "nat-rooted-frame, nat-fragment-source-rules, nat-fragment-backend-profile, symbolic-module-validation, lcnf-entry-condition") (lean := "FirBlueprint.Targets.immediateNaturalInput, FirBlueprint.Targets.NatFragment.Provider.cacheFacts, FirBlueprint.Targets.NatFragment.Provider.entryFrame, FirBlueprint.Targets.NatFragment.Provider.Generated.exists, FirBlueprint.Targets.NatFragment.Provider.Generated.immediateEntry, FirBlueprint.Targets.NatFragment.Provider.Generated.ofProgram") (autoDeps := false)
A canonical Nat program determines a validated module and a
resolved export. Any table refining the chosen handler gives an
initial frame for each pair of immediate inputs and every reserve
fitting above the initial cursor. Constructing this frame requires
no execution of the body.
:::
:::proof "nat-generated-entry" (uses := "closure-origin-canonical, closure-origin-entry-frame, nat-fragment-generated-row, nat-fragment-compiler-acceptance, nat-add-immediate-entry")
Select the exported row, identify its two retained parameters and
empty cache layout, and install the table laws in the initial store.
The same row determines the arity and locals.
:::


:::theorem "nat-rooted-decode" (parent := "execution") (uses := "nat-rooted-invocation, nat-source-shape") (lean := "FirBlueprint.Targets.NatFragment.Provider.bodyMeasure, FirBlueprint.Targets.NatFragment.Provider.decodePaid") (autoDeps := false)
Given a related entry, a measured validation run and the argument
relation for its result, the measured reserve suffices for a
decoded return at every positive Wasm depth. The initial runtime
may contain live values.
:::
:::proof "nat-rooted-decode" (uses := "nat-rooted-paid, nat-fragment-one-fuel, nat-fragment-decoded-return")
Identify the charge by determinism of the meter. Transport the
natural through observation equality and use the flat instruction
sequence to remove the existential fuel threshold.
:::


:::theorem "nat-rooted-compile" (parent := "execution") (uses := "nat-rooted-invocation, nat-fragment-source-rules, nat-fragment-backend-profile, symbolic-module-validation") (lean := "FirBlueprint.Targets.NatFragment.Provider.invoke, FirBlueprint.Targets.NatFragment.Provider.compile") (autoDeps := false)
One generated export of each canonical Nat program satisfies
the invocation for every pair of immediate inputs and every
reserve fitting above the initial cursor.
:::
:::proof "nat-rooted-compile" (uses := "nat-generated-entry, nat-rooted-refinement, nat-rooted-decode, nat-fragment-evaluation")
Install the restricted addition handler in the generated frame.
Drop the zero-cost named entry step from the meter and apply
the decoding result to the selected body.
:::


## Why a free body can fail uniform address safety

:::theorem "address-local-code" (parent := "execution") (uses := "address-space, entry-frame-bundle, code-step-admission") (lean := "FirBlueprint.Targets.AddressSpace.localCost") (autoDeps := false)
Given the frame of a function, every advancing admitted step of
any code compiled and adapted in its local context must cost zero
under uniform address safety. The code need not occur in the
function.
:::
:::proof "address-local-code" (uses := "address-space-zero")
Use the entry resources with empty suspended stacks. Supply the
adapted instructions and an empty suffix as the current control.
The core relation asks for local adaptation. It has no premise
relating the control to the declaration body.
:::


:::definition "nat-local-addition" (parent := "contracts") (uses := "nat-fragment-profile") (lean := "FirBlueprint.Targets.NatFragment.Provider.probe") (autoDeps := false)
The test binding adds the two parameters into a chosen local.
:::


:::theorem "nat-local-cost" (parent := "execution") (uses := "nat-local-addition, nat-rooted-frame, nat-source-shape, lcnf-entry-condition, address-space") (lean := "FirBlueprint.Targets.NatFragment.Provider.adaptedProbe, FirBlueprint.Targets.NatFragment.Provider.excludes") (autoDeps := false)
For any canonical Nat row, a represented pair whose sum costs
positive bytes rules out uniform address safety for an addition
implementation. The actual row can consist solely of literals
and a return.
:::
:::proof "nat-local-cost" (uses := "address-local-code, nat-fragment-generated-row, nat-fragment-compiler-acceptance, nat-fragment-call-shape, nat-source-progress")
The source must return a local, so it has a fresh binder.
Compile the test addition into that slot and return it. The
module retains the addition import after the literal imports.
The two inputs supply the source admission and its positive charge.
:::


:::theorem "nat-uniform-incompatible" (parent := "execution") (uses := "nat-rooted-frame, nat-fragment-source-rules, nat-fragment-backend-profile, address-space, lcnf-entry-condition, nat-source-shape") (lean := "FirBlueprint.Targets.NatFragment.Provider.installed, FirBlueprint.Targets.NatFragment.Provider.safety_iff, FirBlueprint.Targets.NatFragment.Provider.incompatible, FirBlueprint.Targets.NatFragment.Provider.noUniform, FirBlueprint.Targets.NatFragment.Provider.validation") (autoDeps := false)
For a compiled canonical Nat program and a source handler
providing addition, uniform address safety holds exactly when
no concrete table implements the three frame laws. Consequently
no entry can satisfy both assumptions of `P_success`, including
with the full validation dispatcher. For the restricted source
handler, the uniform law itself is false.
:::
:::proof "nat-uniform-incompatible" (uses := "nat-local-cost, nat-generated-entry, nat-rooted-refinement, address-space-zero")
If a table exists, install it in the generated frame on 2147483647
and one. The local test would cost 40 bytes. Conversely, every
related core supplies such a table through its current resources.
The same extraction applies to the entry condition for arbitrary
facts, runtime, parameters and reserve. No decision about existence
of a table for the entire validation dispatcher is needed.
:::


:::definition "external-spec" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (priority := "high") (lean := "FirBlueprint.Targets.externalSpec") (autoDeps := true)
The primitive request/response semantics required of successful external calls.
Its Lean body remains an explicit specification hole. Specify the operation's
mathematical result from decoded arguments, its returned representation, heap
and location-cursor effects, and world effects. The interpreter adds the call
event exactly once after the response, using the staged waiting runtime.
The contract must not contain compiler admission or a future target path.
Until representation and supported-call coverage are settled, the endpoint
statement is provisional. See {bpref "external-realization"}[] for implementation
coverage and {bpref "external-admission"}[] for the compiler-side bridge.
:::

# Reviewing the external contract

The {ref "external-domains"}[external-domain chapter] gives the complete live
proposal: source request/response semantics, the eleven reviewed pure names,
metadata and decoding domains, Int representation alternatives, implementation
availability and the compiler admission boundary. Its source review revisions
and retained probe evidence are explicit.

The essential distinction is between specifying primitive behavior, showing
that the intended implementation provides it, and deriving compiler admission.
The checked Nat slice below illustrates all three boundaries. It does not
settle the global specification, Int mismatch or wider primitive coverage.

# First checked external clause: Nat addition

The first implementation-backed clause is independent of the Int representation
decision. It checks the actual validation dispatcher through its private
declarations. The clause and its realization are separate from the still-open
global specification.

:::definition "nat-add-contract" (parent := "contracts") (owner := "w6") (tags := "statement-review") (lean := "FirBlueprint.Targets.NatAddResponse") (autoDeps := true) (uses := "nat-add-input-domain, semantic-natural-response")
A request named {name}`Nat.add` has exactly two arguments that decode to natural
numbers in the incoming runtime. An argument may be a tagged payload or a live
heap cell containing a natural. The response is exactly the existing semantic
natural response for the sum, fixing value, heap, next location and world.
The domain uses no handler-success or compiler-admission hypothesis.

Metadata is unrestricted in this source-handler clause because the actual
handler ignores it. This is stronger handler coverage, not proof that arbitrary
metadata or every tagged payload is a valid compiler input. Compiler metadata,
ABI alignment and runtime validity remain with {bpref "external-admission"}[].
The formal definition is complete; adopting this clause in the global
{bpref "external-spec"}[] remains a specification-review decision.
:::

:::theorem "nat-add-realization" (parent := "execution") (owner := "w6") (lean := "FirBlueprint.Targets.validation_natAdd") (autoDeps := true) (uses := "nat-add-contract, nat-add-input-domain")
For every request and runtime in the Nat-addition input domain, the actual
validation external dispatcher succeeds and returns the exact specified
response for the sum. The theorem includes the response-clause witness.
It covers tagged, heap and mixed inputs, and both tagged and allocating results,
with arbitrary request type metadata. This discharges availability and response
correctness for this source-handler slice without assuming a successful call.
It proves neither compiler admission nor execution of the resident Wasm helper.
:::

The converse identifies the exact domain of successful calls. This matters
when an execution proof already knows that the source operation returned:
it can recover the arithmetic operands instead of assuming their decoding.

:::theorem "nat-add-success-domain" (parent := "execution") (owner := "w6") (uses := "nat-add-contract, nat-add-input-domain") (lean := "FirBlueprint.Targets.validation_natAdd_iff") (autoDeps := false)
Fix a request $`q` named `Nat.add`, an incoming runtime $`s` and a response
$`r`. Write $`H(q,s)` for the actual source validation dispatcher's call.
Then
$$`
H(q,s)=\operatorname{ok}(r)
\quad\Longleftrightarrow\quad
\operatorname{Response}(q,s,r).
`
Thus every successful call has exactly two arguments denoting naturals
$`x,y` in $`s`, and returns the canonical response for $`x+y`. Conversely,
every response satisfying that contract is the handler's successful result.
Type metadata remains unrestricted. The name hypothesis is essential: this
characterizes the `Nat.add` branch, not the dispatcher's other operations.
:::

:::proof "nat-add-success-domain" (uses := "nat-add-realization")
Select the actual `Nat.add` handler using the request name. Success forces the
argument list to have length two and both decoder calls to succeed. Invert
each decoder: a tagged payload supplies its natural value; a heap reference
must resolve to a live cell containing a natural. The existing realization
theorem then identifies the complete response for their sum. Its forward
construction also proves the reverse implication.
:::

## Obtaining operands from literal bindings

A handler theorem is useful only if an execution can establish its input
domain. Two literal bindings give a first example. The important case is not
just two small tagged numbers: if both literals allocate, the first reference
must still denote the first number after the second allocation.

:::theorem "nat-add-literal-domain" (parent := "execution") (owner := "w6") (uses := "nat-add-input-domain, source-runtime-model") (lean := "FirBlueprint.Targets.natAddInputsOfLiterals") (autoDeps := false)
Let $`L(s,n)` denote the source natural-literal operation
{name Fir.LeanIR.Impure.literal}`literal s (.nat n)`. For any runtime $`s`
and naturals $`x,y`, put
$$`(s_1,v_x)=L(s,x),\qquad (s_2,v_y)=L(s_1,y).`
Then a request $`q` named `Nat.add` with arguments $`[v_x,v_y]` satisfies
$`\operatorname{NatAddInputs}(q,s_2,x,y)`. Its type metadata is unrestricted.

Both operands are interpreted in the *second* runtime. The theorem covers
all tagged/heap combinations, with no prior well-formedness or successful-call
assumption on $`s`. It concerns these newly produced values; it does not say
that allocation preserves every old reference in an arbitrary runtime.
:::

:::proof "nat-add-literal-domain"
A small literal is tagged without truncation. A large literal creates a live
natural cell at the current allocation cursor. If both allocate, their locations
are consecutive and distinct, so lookup of the first skips the second cell.
The two values therefore denote $`x,y` in the final runtime.
:::

:::theorem "nat-add-literal-prefix" (parent := "execution") (owner := "w6") (uses := "nat-add-input-domain, semantic-natural-response, executable_evaluation, machine_frame_forms") (lean := "FirBlueprint.Targets.natAddLiteralPrefix") (autoDeps := false)
Suppose the current impure LCNF code has the form
`let a := x; let b := y; let c := Nat.add a b; k`, where $`x,y` are natural
literals and the binder names of `a` and `b` differ. For every external
implementation, exactly three executable source steps reach `invokeName`
with the two literal values. The staged state contains the runtime after both
literal operations and a bind frame saving `c`, `k`, the resulting environment
and the caller's join environment.

At this point the operands satisfy the Nat-addition input domain. Consequently,
the actual validation handler, given these operands and any type metadata,
returns the canonical response for $`x+y` in that runtime. This handler
equation is proved from literal construction; it is not a successful-execution
premise. The three-step path itself ends before declaration lookup or handler
execution. It leaves the original program, joins and older frames intact.
:::

:::proof "nat-add-literal-prefix" (uses := "nat-add-literal-domain, nat-add-source-staging, nat-add-realization")
Evaluate the two literal lets. Distinct binder names ensure that the second
binding does not shadow the first operand. Evaluate the two variable arguments
and use the staging equation. The literal-domain theorem supplies the handler's
input contract, and realization gives its response.
:::

This is a source-semantics family, not yet a compiler-captured example or a
Wasm theorem. Connecting it to a selected generated program still requires
its actual syntax, external declaration and compiler facts.

## The point at which the handler has actually run

A named call passes through distinct source states. First the let binding
saves its caller and enters `invokeName`. Declaration lookup then prepares an
external request; only at that point does the executable step call the handler.
Successful staging therefore supplies less evidence than a successful handler
call. The following two checked statements keep that boundary explicit.

:::theorem "nat-add-source-staging" (parent := "execution") (owner := "w6") (uses := "machine_configuration_tuple, machine_frame_forms, executable_step_function") (lean := "FirBlueprint.Targets.natAddSourceStage") (autoDeps := false)
Let state $`\sigma` be at `let d; k`, where `d.value = .fap Nat.add args`.
Suppose `evalArgs σ.env args = .ok values`. For every external implementation,
one executable source step reaches the state whose control is
`invokeName Nat.add values` and whose frame stack is the old stack prefixed
by `bind d.fvarId k σ.env σ.joins`.

Program, environment, join environment and runtime are unchanged. This step
requires no declaration lookup, request-type metadata or handler-success fact;
it is independent of the external implementation.
:::

:::proof "nat-add-source-staging" (uses := "core_step_function")
Evaluate the actual named-call let rule. Argument evaluation produces the
supplied values, `pushBindFrame` saves the caller, and the core returns an
internal successor. `executeStep` passes that successor through without
consulting its external implementation.
:::

:::theorem "nat-add-response-from-external-step" (parent := "execution") (owner := "w6") (uses := "nat-add-contract, executable_step_function, external_resumption") (lean := "FirBlueprint.Targets.natAddResponseOfExternalStep") (autoDeps := false)
Suppose `coreStep σ = .external q σ_w`, the request $`q` is named `Nat.add`,
and the executable source step with the actual validation dispatcher succeeds
with successor $`\sigma'`. Then there is a response $`r` such that:

* the dispatcher call on $`q,\sigma_w.\mathrm{runtime}` is `.ok r`;
* `NatAddResponse q σ_w.runtime r` holds;
* $`\sigma'=\mathsf{res}(q,\sigma_w,r)`.

The contract uses the prepared waiting runtime, and the final equality is the
complete source state after resumption, including its appended external event.
Successful external classification and a successful executable step are
hypotheses. The earlier staging step alone does not supply them.
:::

:::proof "nat-add-response-from-external-step" (uses := "nat-add-success-domain")
Unfold `executeStep` at the given external classification. An error from the
handler would produce a terminal fault, contradicting the next-state result.
The successful branch supplies the actual response and the resumption equality.
Apply the success-domain equivalence at the waiting runtime.
:::

# Compiler-derived facts

:::definition "precise-local-semantics" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.SemanticEnvAtLocalKinds") (uses := "semantic-binding-at-abi") (autoDeps := false)
For local-kind row $`P` and source environment $`E`, write

$$`\operatorname{Typed}(P,E)
 \quad\Longleftrightarrow\quad
 \forall x,k,\;P[x]=k\ \Longrightarrow\
 E\models x:k.`

Here $`P[x]=k` means `findLocalKind? P x = some k`, and the binding judgment
constrains every successful source lookup without asserting existence.
Every binding selected by a local-kind row has the promised source ABI shape.
The predicate can describe the ordinary validator row or a more precise
compiler-produced row. Its definition does not construct either row or prove
that an analysis maintains it. See the {ref "provenance-design"}[provenance argument].
:::

:::definition "call-provenance-coverage" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.NonRefiningArgumentsCoveredBy") (autoDeps := true) (uses := "abi-kind-refinement")
For each non-refining variable occurrence in the current argument/actual/expected
ABI row, the precise local row contains the expected ABI. Membership in that
exact argument row is required; unrelated locals impose no obligation here.
This is static coverage, separate from the semantic truth of the row.
:::

:::definition "return-provenance-coverage" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredReturnUseSiteCoveredBy") (autoDeps := true) (uses := "abi-kind-refinement")
If the compiler-selected return ABI does not refine the expected result ABI,
the precise row records that expected kind for the returned variable.
Directional return edges require no extra provenance lookup.
:::

:::theorem "precise-call-entry" (parent := "compiler") (owner := "w6") (tags := "conditional") (lean := "FirTalos.Concrete.SemanticValuesAtAbi.semanticEnv_of_bindParams") (autoDeps := true) (uses := "semantic-value-at-abi, precise-local-semantics")
Binding semantically typed argument values to equally many parameters produces
the canonical parameter local row with its semantic interpretation. The actual
successful {name Fir.LeanIR.Impure.bindParams}`bindParams` operation and argument typing are hypotheses. This
checks the entry mechanism; callers still have to establish their arguments'
required shapes. It does not prove ordinary-step or join-flow preservation.
:::

:::definition "external-call-shape" (parent := "compiler") (owner := "w6") (uses := "external_request_protocol, abi-kind-refinement") (lean := "FirTalos.Concrete.ExternalCallShape") (autoDeps := false)
An `ExternalCallShape` records one actual successful external call at an
impure LCNF let binding. It fixes the call name, arguments and external
declaration; the declaration lookup, compiled argument code and evaluated
source arguments; and the parameter, argument and result ABI rows. Argument
kinds directionally refine parameter kinds; these rows need not be equal.

The record also contains the successful source call, its response, the
post-call runtime equation including external resumption, and the returned
source value equation. It does not itself classify the operation as natural
addition or give an allocation cost. Its response and runtime equations are
evidence about an executed source step, not a future target execution premise.
:::

:::theorem "nat-add-admission" (parent := "compiler") (owner := "w6") (tags := "conditional") (lean := "FirBlueprint.Targets.natAdd_admission") (autoDeps := true) (uses := "nat-add-input-domain, nat-source-shape")
Given a successful call shape for the validation dispatcher,
any handler satisfying the addition law admits the same binding at
the exact allocation cost of the sum. Decoding the natural operands,
the {name Fir.Wasm.AbiKind.tobject}`tobject` result ABI and equality of
parameter and argument kinds remain hypotheses. The
{bpref "nat-fragment-admission"}[canonical fragment proof] constructs
these inputs. The {bpref "nat-add-site"}[general criterion] describes
their role at a returning external site.
:::

:::proof "nat-add-admission" (uses := "nat-add-realization")
Identify the validation response using the decoded inputs. The handler law
gives that same response for the chosen implementation, including the
runtime, value and exact cost. Call-shape, domain and ABI alignment remain inputs.
:::

:::theorem "nat-add-admission-from-call" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "external-call-shape, nat-add-input-domain") (lean := "FirBlueprint.Targets.validation_natAdd_admission_of_call") (autoDeps := false)
Fix an `ExternalCallShape` for the source validation dispatcher. Suppose its
name is `Nat.add`, its result kind is `tobject`, and its parameter and argument
ABI rows are equal. Then there are naturals $`x,y` such that the recorded
request satisfies `NatAddInputs` at $`x,y` and the call satisfies production
{name FirTalos.Concrete.PureNaturalExternalSupported}`PureNaturalExternalSupported` admission at cost
$`\operatorname{naturalAllocationBytes}(x+y)`, using the concrete allocation
cost function {name Fir.Wasm.Concrete.naturalAllocationBytes}`naturalAllocationBytes`.

Natural operands, their live decoding and the exact cost are conclusions.
The successful call shape and the two ABI conditions remain hypotheses.
This result does not construct a successful source call from static validation.
:::

:::proof "nat-add-admission-from-call" (uses := "nat-add-success-domain, nat-add-admission")
The declaration lookup identifies the request's name with the call name.
Apply the success-domain equivalence to the record's actual successful call,
recovering $`x,y` and their input-domain evidence. Feed those facts and the
retained ABI conditions to the existing admission theorem.
:::

:::theorem "singleton-return-imports-and-hosts" (parent := "compiler") (owner := "w6") (tags := "conditional") (uses := "lcnf_phase_program") (lean := "FirTalos.Concrete.lowerSupported_singletonReturn_imports_empty, FirTalos.Concrete.resolveHosts_of_singletonReturnLowering") (autoDeps := false)
Let an impure program $`p` contain exactly one declaration $`d`, whose code
body is `return x`. If `lowerSupported p = .ok M`, the actual symbolic output
has `M.imports = #[]`. If additionally `validateModule M = .ok ()`, then
`resolveHosts M = .ok { hosts := [] }`.

The import equation needs only the stated successful lowering and source
shape. Host resolution also retains the symbolic-validation guard. The
parameter classifications and computed cache names remain abstract.
:::

:::proof "singleton-return-imports-and-hosts"
Every emitted body for this declaration is a symbolic local read followed by
return. Collecting its runtime operations with
{name Fir.Wasm.collectRuntimeOps}`collectRuntimeOps` contributes no imports.
The sole declaration is code, so the external-declaration traversal also
contributes none. The concrete {name FirTalos.Concrete.resolveHosts}`resolver`
first checks
symbolic validation and then resolves this empty import list to its canonical
empty host table.
:::

:::theorem "supported-export" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteSupportedExport.exists_ofSupportedPipeline") (autoDeps := true) (uses := "supported-export-package")
Assume successful `lowerSupported`, adaptation and host resolution; true
`closureFlowSafeProgram`; lookup of the selected declaration with this code
body; and successful public result classification. The theorem constructs a
context, symbolic function and supported export, together with cache equality
and equality of its retained source declaration to the selected declaration.
The package retains its selected effective result ABI; the theorem does not
identify that ABI with the public classification input. These are static
pipeline facts, not compiler current-step admission.
:::

:::definition "rooted-execution-relation" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt") (uses := "concrete-value-relation, concrete-heap-relation, concrete-state-relation, structured-target-state, supported-function-package") (autoDeps := false)
For a fixed source program, compiled package and source external implementation, write
$`\FirRooted{A}{w}(\sigma,\tau)` for the rooted execution relation between
source state $`\sigma` and target state $`\tau`. Its original export ABI $`A`
stays fixed while its current representation witness $`w` can change.

The relation distinguishes seven current-control cases: ordinary code, staged
direct, saturated, lazy and external calls, an external result awaiting its
bind, and a returned value. Each case carries the validated continuation and
saved caller facts needed for its next transition. The active callee can have
its own result kind; root agreement connects its saved continuation to $`A`.
This is the relation explained in the
{ref "w6-rooted-relation"}[observation and representation argument].
:::

:::theorem "rooted-validated-entry" (parent := "compiler") (uses := "supported-export-package, lcnf-entry-condition") (lean := "FirTalos.Concrete.ConcreteSupportedExport.validatedCodeRoot, FirTalos.Concrete.ConcreteSupportedExport.validatedCodeRoot_rootResult") (autoDeps := false)
A supported export constructs the validated initial code state
and its agreement with the root result kind from cache alignment
and a particular entry frame.
:::
:::proof "rooted-validated-entry" (uses := "concrete-state-relation")
Use the export's initial control, validated body and empty
continuation. The selected declaration fixes the root result kind.
:::

:::theorem "rooted-entry" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteSupportedExport.rootedPreciseCodeGlobalRoot") (uses := "rooted-execution-relation, supported-export-package") (autoDeps := true)
A supported export constructs its initial rooted, precise relation from cache
alignment and the entry runtime invariant. It retains the export's selected
result kind. The caller supplies neither a new simulation invariant nor a
future target path.
:::

:::theorem "case-admission" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredValidatedCodeCoreRel.admit_cases_of_validated_step") (autoDeps := true)
A validated case node and successful source step yield exact case admission.
Normalization, discriminator selection and default/scalar/object branches are
compiler-derived. This theorem covers audit rows 8–10.
:::

:::theorem "schema-admission-bridge" (parent := "compiler") (owner := "w6") (tags := "conditional") (lean := "FirTalos.Concrete.ConcreteStructuredValidatedCodeCoreRel.admitSchema_of_source_safe_step") (autoDeps := true)
Given schema source safety, the validated core, a successful source step and
finite-runtime safety, construct schema current-step admission at some exact
allocation cost. The bridge contains the branch dispatch and reuses existing
operation lemmas. Its source-safety input still contains the semantic obligations
listed in the Admission coverage chapter. A checked dispatcher does not prove
that input for every validated state.
:::

:::theorem "direct-admission" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredValidatedCodeOutcome.admit_directCall_of_compiler") (autoDeps := true) (uses := "semantic-binding-at-abi, abi-kind-refinement, executable_step_function")
For a validated direct call to the selected noncached code declaration, a
successful source step and the required semantic argument provenance yield
zero-cost admission. The call form, declaration lookup/body and noncache
category remain explicit. Compiler local identities and call-site equations
are derived. Non-directional object-family argument provenance remains an
input; see {bpref "provenance-closure"}[].
:::

:::theorem "return-admission" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredValidatedCodeOutcome.admit_return_of_compiler") (autoDeps := true) (uses := "precise-local-semantics, return-provenance-coverage")
Return admission is derived at cost zero from the validated return outcome,
a semantically typed precise local row and static return coverage for the
exact returned variable and expected kind. Neither the truthful row nor its
required selected entry is supplied by validation alone.
:::

:::definition "lazy-miss-boundary" (parent := "compiler") (lean := "FirTalos.Concrete.ConcreteStructuredLazyMissBackendCoverageAt") (autoDeps := true)
The present lazy-miss coverage boundary requires an internal supported
initializer and excludes {name Fir.Wasm.AbiKind.object}`object` and {name Fir.Wasm.AbiKind.tobject}`tobject` result kinds. This is a description
of the current restriction, not evidence that all supported source misses
satisfy it. General heap-result closure is {bpref "heap-miss-closure"}[].
:::

:::theorem "lazy-admission" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredValidatedCodeOutcome.admit_lazy_of_compiler") (autoDeps := true)
The runtime lookup chooses hit or miss. Validation constructs exact lazy-call
admission, conditional on the miss-only backend coverage boundary. Cache hits
need no such miss evidence. The {name Fir.Wasm.AbiKind.object}`object`/{name Fir.Wasm.AbiKind.tobject}`tobject` exclusions remain visible in
{bpref "lazy-miss-boundary"}[].
:::

:::theorem "lazy-hit-admission" (parent := "compiler") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredValidatedCodeOutcome.admit_lazyHit_of_compiler") (autoDeps := true)
For an actual cache hit, the validated outcome constructs exact zero-cost
admission. The runtime lookup supplies the hit; the compiler supplies the call,
cache environment and result lanes. No miss-coverage premise is required.
This is audit row 6, including supported object-family cached results.
:::

# Constructing and publishing a fresh heap result

:::theorem "construction-entry" (parent := "construction") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredLazyCallReadyFocus.enterRegion") (autoDeps := true) (uses := "active-construction-state")
Actual lazy-miss entry establishes an active construction region at the
callee's entry cutoff. The original resource scope is retained throughout
construction. This node records the region-entry result. Accepted W6
`f6850d79f` additionally supplies `ConcreteStructuredFreshLazyFrame` retaining the
validated caller and generated continuation; that reviewed result is described
in the heap/caller chapter. General intermediate-state admission remains open.
:::

:::theorem "construction-return" (parent := "construction") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredRegionCodeCore.advance_return") (autoDeps := true) (uses := "active-construction-state, fresh-yield-state")
An active construction region, aligned locals, returned heap lookup and fresh
root produce the exact source return, two target instructions, and a fresh
yield relation. Root freshness remains a hypothesis; ABI representation and
the execution path are derived.
:::

:::theorem "publication" (parent := "construction") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredFreshYieldCore.publishAtRoot") (uses := "rooted-execution-relation, fresh-yield-state, historical-entry-transports") (autoDeps := true)
Fresh yield evidence and the saved caller/publication premises reconnect cache
publication with the rooted global relation. This is an executable local
consumer of construction evidence. The general heap-miss dispatcher does not
yet derive all of its inputs automatically.
:::

# What the current endpoints establish

:::theorem "rooted-step-matching" (parent := "execution") (owner := "w6") (tags := "conditional") (lean := "FirTalos.Concrete.ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt.advance_of_step") (uses := "rooted-execution-relation, admission-interface, address-space, structured-target-step, finite-transition-path") (autoDeps := false)
Let $`M` be the fixed compiled package. Assume uniform current-step admission
and the separate address-space law. A successful source step from related
states has a finite target match:

$$`\begin{aligned}
&\FirRooted{A}{w}(\sigma,\tau)\ \land\ \sigma\FirSourceStep\sigma'\\
&\quad\Longrightarrow\exists m,\tau',w',\quad
\tau\FirTargetSteps{M}{m}\tau'\ \land\ \FirRooted{A}{w'}(\sigma',\tau').
\end{aligned}`

The theorem also gives $`m=0\Longrightarrow\kappa(\sigma')<\kappa(\sigma)`,
where $`\kappa` is the natural-valued source control rank. Ordinary code uses
the two supplied laws; staged-call, bind and return cases use their retained
validated evidence. This matches one step and preserves the root index; the
{ref "w6-proof-mechanism"}[finite execution argument] explains its composition.
:::

:::theorem "rooted-steps" (parent := "execution") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteSupportedExport.rootedExecSteps_of_currentStepAdmission") (uses := "rooted-execution-relation, executable_evaluation, finite-transition-path") (autoDeps := true)
Each finite successful source path from a related entry with cache alignment
has a matching finite target path when uniform
current-step admission and address-space safety are supplied. The
proof concatenates the operation segments and preserves the rooted relation,
including the original export ABI, world and ordered trace, along the path.

:::

:::proof "rooted-steps" (uses := "rooted-step-matching")
Induction on the finite source path concatenates the matching target segments.
:::

:::theorem "rooted-terminal-extraction" (parent := "execution") (owner := "w6") (lean := "FirTalos.Concrete.ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt.terminalYield_of_control") (uses := "rooted-execution-relation, concrete-value-relation, physical-value-relation") (autoDeps := false)
Suppose $`\FirRooted{A}{w}(\sigma,\tau)`, the source control has yielded $`v`,
and its source frame stack is empty. The theorem extracts a target yield focus
representing $`v` at the original ABI $`A`, under the same endpoint witness
$`w`, together with a supported target frame stack.

Target-only case labels may remain. Extraction identifies the terminal value
and the supported continuation; structured-return adequacy then handles those
labels and establishes executable return. No empty-target-stack premise is
needed.
:::

:::theorem "conditional-return" (parent := "execution") (owner := "w6") (tags := "conditional") (lean := "FirTalos.Concrete.ConcreteSupportedExport.terminatesWith_of_rootedExecEvaluates") (autoDeps := true) (uses := "supported-export-package, lcnf-entry-condition, executable_evaluation, return-post, concrete-export-termination, admission-interface, address-space")
A finite successful source evaluation yields an actual executable return of
the selected compiled export. The represented result uses the export's original
ABI and reproduces the source observation. The proof obtains the target path
from rooted simulation, then uses terminal extraction and adequacy. Uniform
current-step admission, address-space safety and the entry/cache/arity
conditions remain its premises.

:::

:::proof "conditional-return" (uses := "rooted-steps, rooted-terminal-extraction")
The finite-prefix argument supplies related endpoint states. Terminal
extraction identifies the result at the root ABI, and structured-return
adequacy turns the target path and supported frames into executable return.
:::

:::theorem "conditional-fault" (parent := "execution") (owner := "w6") (tags := "conditional") (lean := "FirTalos.Concrete.ConcreteSupportedExport.faultCorrectOfSimulation") (autoDeps := true) (uses := "supported-export-package, fault-post, executable_evaluation")
A syntax-directed concrete fault simulation gives source evaluation to the
specified fault and an executable target trap satisfying the refined fault
postcondition. The supported-export package, simulation certificate and equality of encoded
parameter count to the target function's parameter count are supplied. The
caller operand tail is retained. Constructing the certificate for
general supported faulting executions is {bpref "fault-closure"}[].
:::

# Open proof frontier

These nodes are reviewed descriptions of missing results, with proposed
mathematical dependencies. They have no associated completed declaration.
Their exact contribution statements still need W6 review; a graph status of
"ready to formalize" is not authorization to publish them as immutable tasks.
The first formal slice now has explicit Lean holes: the external specification
and admission construction. Other targets remain prose statements. Every hole
reachable from a formal target must be represented by an incomplete node and a
dependency path. This is our authoring policy; status reporting belongs to VBP.

:::theorem "provenance-closure" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (priority := "high")
Derive the exact non-directional call-argument and return producer facts from
the compiler-supported program and the internally maintained relation. Do not
introduce a caller-supplied universal provenance invariant.
:::
:::proof "provenance-closure" (uses := "provenance-analysis, provenance-preservation")
Proposed route: identify each producer/use boundary left by the directional
refinement lemmas, preserve the smallest semantic origin fact, and feed the
existing admission consumers {bpref "direct-admission"}[] and
{bpref "return-admission"}[]. These consumer links are not proof dependencies.
The precise statement is pending owner review. The current implementation has
already factored this into a canonical precise-local row, coverage of the
non-refining uses, and semantic preservation. Precise callee entry is supplied
by {name FirTalos.Concrete.SemanticValuesAtAbi.semanticEnv_of_bindParams}`SemanticValuesAtAbi.semanticEnv_of_bindParams`. The {ref "provenance-design"}[provenance chapter] documents proposed
construction and preservation transfers through ordinary producers, projections
and joins; their final maintained interface and proofs remain open. A fixed compiler-produced analysis or an equivalent checked-program
property are design alternatives; a caller-selected invariant is not closure.
The {ref "provenance-design"}[provenance chapter] records the exact static and
semantic interfaces and why both parts are needed. These are proposed proof
dependencies; no fixed global analysis interface has been chosen yet.
:::

:::theorem "provenance-analysis" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "call-provenance-coverage, return-provenance-coverage")
Construct a canonical precise-local analysis from the checked program and show
that its selected rows cover non-refining argument and return uses. Review
transfer and join rules, and whether existing support validation suffices or
needs an equivalent fixed representation-safety check. The intended output is
the coverage predicates already consumed by the call/return interfaces, not
a client-supplied map. This proposed static obligation has no formal signature yet.
:::
:::proof "provenance-analysis"
Inventory producer shapes and their projection/join transfers, choose a
deterministic analysis or checked-program property, and connect its rows to
the exact residual call and return sites. Define the interface jointly with
{bpref "provenance-preservation"}[]; the design relationship is not a circular
mathematical dependency. Statement review must identify any change to which
programs the endpoint covers.
:::

:::theorem "provenance-preservation" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "precise-local-semantics")
Establish and preserve the semantic truth of the chosen precise-local rows
through execution, including producer binding, projections, joins and the
relevant call/return boundaries. The rows must agree with the static coverage
argument. A precise entry row alone does not supply preservation for all future
states. The maintained relation and exact theorem signature remain under review.
:::
:::proof "provenance-preservation" (uses := "precise-call-entry")
Reuse the checked parameter-binding law at entries with typed arguments and
the existing {name FirTalos.Concrete.SemanticEnvAtLocalKinds.publishResult}`SemanticEnvAtLocalKinds.publishResult` and physical-result laws
at supported bindings. Identify the producer facts and join transport still
needed by each rule. Ordinary validator-local typing is already a projection
of the live relation; do not count it as the missing stronger analysis invariant.
:::

:::theorem "direct-let-closure" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "reuse-budgeted-direct, direct-let-allocation-cost")
At a guarded, validated direct-let step, derive {name FirTalos.Concrete.ReuseBudgetedDirectSupported}`ReuseBudgetedDirectSupported`
and the exact {name FirTalos.Concrete.directLetAllocationCost}`directLetAllocationCost` from the compiler facts and the
internally maintained producer/reuse evidence. Projection and unbox alignment,
and reuse provenance, must be derived rather than assumed from Boolean
validation. Address-space headroom remains a separate execution condition.
This is the proposed closure of audit row 2 for its intended existing direct
family. The {bpref "unbox-admission-exclusion"}[unbox exclusion] shows
that the present direct family cannot cover even a correctly typed read.
A {bpref "typed-unbox-law"}[runtime law using the current frame] works
for this operation. Incorporating it into structured admission is open.
Accepted reset and partial-application
creation are absent from that central family. Their local operation proofs
do not construct current-step admission: a wider closure needs an explicit
admission/preservation route or a reviewed extension of the maintained relation
and constructor family.
:::
:::proof "direct-let-closure"
Use {name FirTalos.Concrete.ConcreteStructuredValidationFocus.let_eq}`ConcreteStructuredValidationFocus.let_eq` and
{name FirTalos.Concrete.supportedLetDeclKind?_effectiveLetValueKind}`supportedLetDeclKind?_effectiveLetValueKind` to recover the compiler boundary;
review each direct producer's semantic and reuse facts, then feed source safety
to {bpref "schema-admission-bridge"}[]. The {ref "admission-coverage"}[admission chapter] records the authored
producer-by-producer obligations. Their formal assembly is open; this proof
plan does not assert a checked reverse implication.
:::

:::theorem "closure-call-closure" (parent := "frontier") (owner := "w6") (tags := "open, statement-review")
For the supported saturated-closure-call branch, reconstruct
{name FirTalos.Concrete.SaturatedClosureCallSite}`SaturatedClosureCallSite` and {name FirTalos.Concrete.SaturatedClosureCallResolution}`SaturatedClosureCallResolution` from the
validated state and source step. In particular, derive {name FirTalos.Concrete.SaturatedClosureCallResolution.closedIngressTarget}`closedIngressTarget`:
the resolved source declaration belongs to the compiler-selected candidate
table. State and preserve the precise closure-origin conditions internally;
do not supply a per-program reachability certificate. Capture-retention
capacity remains in finite-runtime safety. This is audit row 5.
:::
:::proof "closure-call-closure"
Separate compiler/evaluation equations from heap closure resolution and
candidate membership. The existing staged-call simulation consumes those
facts. Its membership field describes closed ingress (initial transferred
data, source closure allocation and host behavior); which conditions the
selected endpoint already enforces and which require statement revision still
need review. The resulting source safety feeds {bpref "schema-admission-bridge"}[].
:::

:::theorem "object-field-closure" (parent := "frontier") (owner := "w6") (tags := "open, statement-review")
For validated object-field mutations, derive and preserve the source schema
slot facts: {name FirTalos.Concrete.ConstructorSchema.ObjectFieldFVarTyped}`schema.ObjectFieldFVarTyped` for an FVar write and
{name FirTalos.Concrete.ConstructorSchema.ObjectFieldKindAt}`schema.ObjectFieldKindAt` at {name Fir.Wasm.AbiKind.erased}`.erased` for an erased write. These are audit rows
17 and 18. The same active schema and refinement witness must agree; heap
location or carrier compatibility alone cannot establish the slot kind.
:::
:::proof "object-field-closure"
Track constructor allocation, reuse and mutation so the current source slot
has the required kind. {name FirTalos.Concrete.ConcreteObjectFieldKindAlignedAt.of_schema}`ConcreteObjectFieldKindAlignedAt.of_schema` converts
that evidence to descriptor alignment once witness agreement is available;
{bpref "schema-admission-bridge"}[] consumes it. The producer/preservation
statement remains under review, including its role in the maintained relation.
:::

:::theorem "scalar-field-closure" (parent := "frontier") (owner := "w6") (tags := "open, statement-review")
Derive {name FirTalos.Concrete.ConcreteScalarFieldMutationTyped}`ConcreteScalarFieldMutationTyped` for a validated packed-scalar field
write from compiler-produced layout and its semantic preservation. Validation
fixes the scalar lane; it does not supply packed coordinates, extent or
non-overlap. This is audit row 20; its source-schema interface needs review.
:::
:::proof "scalar-field-closure"
Recover the producer's packed layout and preserve it through the permitted
updates. Supply the resulting typing evidence to
{name FirTalos.Concrete.ConcreteStructuredAlignedValidationState.admit_sset_of_step}`ConcreteStructuredAlignedValidationState.admit_sset_of_step`, which already
constructs zero-cost admission. This is distinct from the USize write in row
19, whose successful step and validated lanes suffice.
:::

:::theorem "heap-miss-closure" (parent := "frontier") (owner := "w6") (tags := "open, active-design, statement-review") (priority := "high")
Extend the internally maintained validated machine relation so supported heap
initializer misses carry construction evidence through intermediate states,
suspended callers, return, publication and bind. Derive admission for those
misses without excluding {name Fir.Wasm.AbiKind.object}`object`/{name Fir.Wasm.AbiKind.tobject}`tobject` results by assumption.

This is an evolving informal closure claim. The next contribution can refine
its maintained relation and result classification, then propose a formalization.
The {ref "heap-caller-invariant"}[heap/caller account] supplies the fresh,
persistent and ownership-preserving alternatives. Retain the saved caller,
outer cutoff, entry/runtime, external and finite-resource premises, and identify
the actual central admission consumer. The current
{bpref "lazy-miss-boundary"}[] restriction and conditional
{bpref "lazy-admission"}[] remain until closure supplies their required coverage.
:::
:::proof "heap-miss-closure" (uses := "construction-entry, construction-return, publication")
Compose fixed-entry construction with the accepted fresh saved validated caller
companion (`ConcreteStructuredFreshLazyFrame`, W6 `f6850d79f`). Preserve this companion
through the general intermediate-state dispatcher, classify persistent-result
alternatives and derive the actual central consumer inputs. Local entry,
construction and publication paths are ingredients; the general admission
assembly remains open. The saved fresh companion itself is no longer a
missing mathematical component in the reviewed accepted source.
:::

:::theorem "external-realization" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (priority := "high") (uses := "external-spec")
For a named intended external implementation, prove its successful responses
satisfy the external specification and that it succeeds on an explicitly stated
valid-request domain. The domain describes request semantics, including arity,
metadata, heap arguments and relevant resource preconditions. It must not be
defined by successful implementation calls or by compiler admission. Specify
which workload requests are covered. This is a proposed adequacy obligation;
its implementation choice and exact formal statement are still under review.
:::
:::proof "external-realization" (uses := "nat-add-realization")
The Nat-addition handler has a checked realization. Continue with the executable
validation handlers as evidence, resolve the Int
representation mismatch, then establish response correctness and availability
for each selected family and assemble the reviewed global specification.
This authored edge records the partial implementation plan; it is not a claim
that the global realization is proved. A rejecting implementation is not coverage evidence.
This result supports specification review; it is not an additional premise of
{bpref "validated-return"}[] and does not prove resident implementation linking.
:::

:::theorem "external-admission" (parent := "frontier") (owner := "w6") (tags := "open, active-design") (priority := "high") (uses := "external-spec")
Derive external current-step admission and exact allocation cost from a supported
function, the recursively validated current outcome, a successful source step,
and the reviewed primitive response contract. Reconstruct compiler facts and
argument provenance internally. The present pure admission has only eleven
names and heap-only Int results; general supported externals and external
initializer misses require coverage work. The precise statement and any
necessary internal relation revisions remain open.
:::
:::proof "external-admission" (uses := "nat-add-site") (uses_intent := "auxiliary")
The {bpref "external-site-decision"}[checked numeric cases] show
where two source steps and exact ABI rows enter. The
{bpref "external-site-separation"}[generated counterexamples] rule
out unconditional admission even for these names.
Extract response semantics from the successful call and the implementation
contract; reconstruct the operation family, argument compilation/signature,
result ABI and exact cost required by the admission constructors. Their current
canonical-response equations are obligations to reconcile with implementations,
not a definition of the external semantics. Prove supported-call coverage rather
than making calls outside the current family impossible by specification.
:::

:::definition "code-step-admission" (parent := "contracts") (uses := "external-call-shape, abi-kinds-and-carriers") (lean := "FirTalos.Concrete.ConcreteStructuredCodeStepAdmission, FirTalos.Concrete.PureNaturalExternalSupported") (autoDeps := false)
The code rule is indexed by the expected result kind, current runtime,
environment, reuse facts, allocation charge and instruction. A pure
natural external is one of its alternatives. That alternative needs an
exact signature, the handler response, the post-call runtime, the
returned source value and the cost of the natural result.
:::


:::definition "nat-fragment-profile" (parent := "contracts") (uses := "nat-fragment-source-rules, nat-fragment-backend-profile") (lean := "FirBlueprint.Targets.NatFragment.EntryProfile, FirBlueprint.Targets.NatFragment.EntryProfile.bindings") (autoDeps := false)
Record the two declarations in their original order, both parameter
pairs, the entry body and its checked source and annotation judgments.
The full binding list has the parameters followed by the body binders,
each with kind `tobject`.
:::


:::theorem "nat-fragment-generated-row" (parent := "execution") (uses := "nat-fragment-profile, supported-function-package") (lean := "FirBlueprint.Targets.NatFragment.entryProfile, FirBlueprint.Targets.NatFragment.EntryProfile.resultKind, FirBlueprint.Targets.NatFragment.EntryProfile.generated") (autoDeps := false)
The source and annotation judgments give a common profile. Its
effective entry result is exactly `tobject`. After lowering, any
generated row for that entry has this result and the profile's entire
binding list.
:::
:::proof "nat-fragment-generated-row" (uses := "nat-fragment-compiler-acceptance")
Match declaration orders using the difference between internal and
external bodies. Show that the straight-line result selector can only
read an object row. Identify the indexed function in the singleton
symbolic module and expand its parameters and locals.
:::


:::theorem "nat-fragment-call-shape" (parent := "execution") (uses := "nat-fragment-profile, nat-source-shape, external-call-shape, nat-add-input-domain, code-step-admission") (lean := "FirBlueprint.Targets.NatFragment.EntryProfile.callShape, FirBlueprint.Targets.NatFragment.EntryProfile.addSupported") (autoDeps := false)
At a canonical addition let, assume the two input locals and the
destination have object kind and evaluation yields two natural values.
Both argument compilers produce the two local reads in order. The
argument and parameter rows are both `#[.tobject, .tobject]` and the
result kind is `tobject`. For every handler providing addition, the
production natural external rule holds at the sum price.
:::
:::proof "nat-fragment-call-shape" (uses := "nat-add-realization, nat-add-admission")
Look up the unique external and use its two retained annotations to
compute its signature. Construct the exact response and resumption
equations and apply the conditional admission theorem.
:::


:::definition "nat-fragment-returns" (parent := "contracts") (uses := "executable_evaluation, named-source-entry") (lean := "FirBlueprint.Targets.NatFragment.Returns") (autoDeps := false)
A state evaluates with the validation handler to the specified
observation, which has a returned value.
:::


:::theorem "nat-fragment-call-replay" (parent := "execution") (uses := "nat-fragment-returns, nat-fragment-profile, nat-add-input-domain") (lean := "FirBlueprint.Targets.NatFragment.Returns.next, FirBlueprint.Targets.NatFragment.Returns.noFault, FirBlueprint.Targets.NatFragment.EntryProfile.replayAdd") (autoDeps := false)
At an addition on a returning execution, recover the evaluated
operands and both natural meanings. The three actual transitions
stage the request, produce the response and restore the caller with
the sum bound to the destination.
:::
:::proof "nat-fragment-call-replay" (uses := "nat-add-success-domain")
A returning execution passes to the next state and excludes a terminal
fault. Apply this fact to both lookups and to the external request.
Invert handler success and identify the canonical response. This uses
the returning suffix at staging, before the handler has run.
:::


:::definition "nat-fragment-metered-sites" (parent := "contracts") (uses := "code-step-admission, unified-program-meter, executable_evaluation, source-fuel-runner") (lean := "FirBlueprint.Targets.NatFragment.SiteOK, FirBlueprint.Targets.NatFragment.advances, FirBlueprint.Targets.NatFragment.Admitted, FirBlueprint.Targets.NatFragment.AdmitsReturns") (autoDeps := false)
The meter must accept every reached state. At a code control the
production rule must hold at the measured charge for every choice of
reuse facts. Count one transition per literal or return and three per
addition. A named call also enters the body and inspects the terminal
state. The named property fixes this fuel threshold for both runners,
with one total charge for every sufficient fuel.
:::


:::theorem "nat-fragment-admitted-body" (parent := "execution") (uses := "nat-fragment-metered-sites, nat-fragment-returns, nat-fragment-profile") (lean := "FirBlueprint.Targets.NatFragment.Admitted.prepend, FirBlueprint.Targets.NatFragment.Admitted.ret, FirBlueprint.Targets.NatFragment.SiteOK.literal, FirBlueprint.Targets.NatFragment.EntryProfile.addSite, FirBlueprint.Targets.NatFragment.EntryProfile.admitted") (autoDeps := false)
For any generated row and returning two-argument execution, the
static count plus entry gives the exact number of transitions. Each
reached code state is admitted. Every sufficient fuel produces the
same metered result.
:::
:::proof "nat-fragment-admitted-body" (uses := "nat-fragment-generated-row, nat-fragment-call-shape, nat-fragment-call-replay, unified-meter-exact")
Induct on the source rules. Keep track of object values bound to
produced names. A return must read one of them. At each addition
combine the recovered arguments with the three generated local kinds.
Charge at the let, then prepend the request and resumption at zero
additional cost. A natural literal uses the direct rule.
:::


:::theorem "nat-fragment-admission" (parent := "execution") (uses := "nat-fragment-source-rules, nat-fragment-backend-profile, nat-fragment-metered-sites, supported-export-package, symbolic-module-validation") (lean := "FirBlueprint.Targets.NatFragment.EntryProfile.admitsReturns, FirBlueprint.Targets.NatFragment.natFragmentAdmission") (autoDeps := false)
For the canonical Nat fragment, fix a validated, adapted and resolved
package supporting both compiler preservation and metered admission
on every successful two-argument named source run. Admission needs
no entry decoding premise. Preservation keeps its represented input,
provider and space requirements.
:::
:::proof "nat-fragment-admission" (uses := "nat-fragment-admitted-body, source-run-fuel-threshold, nat-fragment-compiler-preservation, supported-export")
Use the generated row and canonical export at the very outputs used by
preservation. Apply the exact terminal path to characterize source
fuel. Meter success implies the same raw return. The row equation
identifies the expected ABI at every prefix.
:::


## Reconstructing an ordinary external call
%%%
tag := "reached-externals"
%%%

At a nonempty named call, the production validator and the source
interpreter answer different questions. The validator determines what
the compiler will pass. The source must first read the arguments and
then advance through the handler. For the five numeric operations below
we can test both questions before taking either step.

:::definition "residual-external-data" (parent := "contracts") (uses := "supported-function-package, abi-kind-refinement") (lean := "FirTalos.Concrete.ConcreteStructuredValidatedCodeOutcome, FirTalos.Concrete.ConcreteStructuredAlignedValidationState, FirTalos.Concrete.DeclarationArgumentsSupported") (autoDeps := false)
The current outcome contains the active residual validator with its
agreement on local kinds and its destination layout. Declaration-aware
argument validation keeps the raw producer kinds and the emitted kinds,
including the normalization at a void parameter.
:::

:::definition "external-site-rows" (parent := "contracts") (uses := "residual-external-data, external-call-shape") (lean := "FirBlueprint.Targets.ExternalSite.Rows, FirBlueprint.Targets.ExternalSite.Profile, FirBlueprint.Targets.ExternalSite.profile?, FirBlueprint.Targets.ExternalSite.Profile.directional, FirBlueprint.Targets.ExternalSite.Profile.exactObject, FirBlueprint.Targets.ExternalSite.exactObject, FirBlueprint.Targets.ExternalSite.directionalObject") (autoDeps := false)
Read the raw, emitted and parameter rows from both argument compilers
and the external signature. The directional test requires raw and emitted
rows to agree, raw kinds to refine the parameter kinds, and the declared
result to equal the selected result. The object tests additionally
require a `tobject` result. The exact test also requires row equality
with the parameters.
:::


:::theorem "external-site-static" (parent := "execution") (uses := "external-site-rows, residual-external-data") (lean := "FirBlueprint.Targets.ExternalSite.fold, FirBlueprint.Targets.ExternalSite.signature, FirBlueprint.Targets.ExternalSite.reconstruct, FirBlueprint.Targets.ExternalSite.Rows.computed, FirBlueprint.Targets.ExternalSite.currentRows") (autoDeps := false)
At a validated nonempty external let the profile computation succeeds
and returns precisely these rows and results. The actual destination
read and both argument compilations are derived. Suspended callers
need no additional restrictions.
:::
:::proof "external-site-static" (uses := "abi-kind-refinement")
An external has no internal body that could force an erased parameter.
Relate the signature fold to validation one parameter at a time,
including void. Invert the named-call check, apply local agreement to
the argument classification and use residual alignment at the let head.
:::


:::definition "external-site-source" (parent := "contracts") (uses := "source-runtime-model, external-call-shape") (lean := "FirBlueprint.Targets.ExternalSite.Advances, FirBlueprint.Targets.ExternalSite.Responds, FirBlueprint.Targets.ExternalSite.Shaped") (autoDeps := false)
Distinguish two successive source advances, successful argument
evaluation followed by a handler response, and existence of a production
call shape with some result and subsequent runtime.
:::


:::theorem "external-site-response" (parent := "execution") (uses := "external-site-rows, external-site-source") (lean := "FirBlueprint.Targets.ExternalSite.stage, FirBlueprint.Targets.ExternalSite.request, FirBlueprint.Targets.ExternalSite.Rows.request, FirBlueprint.Targets.ExternalSite.Rows.advances_iff, FirBlueprint.Targets.ExternalSite.Rows.returning") (autoDeps := false)
For any implementation at this ordinary site, two advances are
equivalent to successful argument evaluation and response. A returning
source suffix implies both.
:::
:::proof "external-site-response" (uses := "external-site-static, nat-add-source-staging")
Validation gives exact arity, so the second step can neither build a
partial application nor read a cached value. Parameter binding succeeds.
A failed read or handler fault is terminal and contradicts a return.
:::


:::theorem "external-site-shape" (parent := "execution") (uses := "external-site-source, external-site-rows") (lean := "FirBlueprint.Targets.ExternalSite.Rows.unique, FirBlueprint.Targets.ExternalSite.Rows.shape_iff, FirBlueprint.Targets.ExternalSite.Rows.fixed, FirBlueprint.Targets.ExternalSite.Rows.bind") (autoDeps := false)
The production call shape exists exactly when the directional test
passes and the two steps advance. Their successful response fixes the
result value and runtime for every such witness.
:::
:::proof "external-site-shape" (uses := "external-site-response, external-site-static")
Compare function lookup, raw and declaration-aware compilation, the
signature and the destination read against any proposed witness.
Conversely use the test to reconcile the rows in the constructor.
Determinism of the reads and the handler fixes the output indices.
:::


:::definition "external-site-admission" (parent := "contracts") (uses := "code-step-admission, source-state-readiness, external-site-rows") (lean := "FirBlueprint.Targets.ExternalSite.Numeric, FirBlueprint.Targets.ExternalSite.Admitted, FirBlueprint.Targets.ExternalSite.NaturalSite, FirBlueprint.Targets.ExternalSite.SignedSite, FirBlueprint.Targets.ExternalSite.Decision") (autoDeps := false)
For `Nat.add`, `Int.ofNat`, `Int.neg`, `Int.add` and `Int.sub`, record
the operand meaning and price of the actual response. A decision
specifies source readiness by presence of a price and the central
step judgment by equality to that price, for any reuse facts and
enclosing result kind.
:::


:::theorem "external-site-dispatch" (parent := "execution") (uses := "external-site-admission, external-site-rows") (lean := "FirBlueprint.Targets.ExternalSite.Rows.source_iff, FirBlueprint.Targets.ExternalSite.Rows.central_iff, FirBlueprint.Targets.ExternalSite.price_eq, FirBlueprint.Targets.ExternalSite.Rows.price, FirBlueprint.Targets.ExternalSite.Rows.decide, FirBlueprint.Targets.ExternalSite.Rows.reject") (autoDeps := false)
At a nonempty external let the only possible admission branch is the
pure one. If it applies, every witness gives the same price.
:::
:::proof "external-site-dispatch" (uses := "external-site-shape, pure-response-shape")
An internal body would contradict lookup of the external declaration.
The lazy rule requires empty arguments. Direct and closure constructors
have incompatible syntax. For unique cost, the response distinguishes
heap integers from naturals, and decoding a natural recovers its value.
Scalar costs vanish.
:::


:::theorem "nat-add-site" (parent := "compiler") (owner := "w6") (uses := "external-site-admission, residual-external-data, external-site-rows") (lean := "FirBlueprint.Targets.ExternalSite.Rows.natAdd_iff, FirBlueprint.Targets.ExternalSite.Rows.natural, FirBlueprint.Targets.ExternalSite.currentNat") (autoDeps := false)
At any recursively validated nonempty external `Nat.add` let with
a returning validation suffix, both source readiness and central
step admission at some price hold exactly when the exact object test
passes. Recover both natural operands and construct admission at the
allocation price of their sum. No canonical program shape is assumed.
:::
:::proof "nat-add-site" (uses := "external-site-response, external-site-shape, external-site-dispatch, nat-add-admission-from-call, pure-row-criterion")
The suffix supplies the two advances. Invert the successful validation
response for the operands. Exact rows give the production natural
constructor. In reverse, no scalar result admits this name, and the
argument and signature rows of every admission must agree.
:::


:::theorem "signed-current-site" (parent := "execution") (uses := "external-site-admission, residual-external-data, signed-requests") (lean := "FirBlueprint.Targets.ExternalSite.Rows.admission_iff, FirBlueprint.Targets.ExternalSite.Rows.signed, FirBlueprint.Targets.ExternalSite.currentSigned") (autoDeps := false)
The corresponding four signed calls require the exact object test and
a result outside the signed 32-bit interval. A returning validation
suffix supplies the operands and the exact signed price when admitted.
:::
:::proof "signed-current-site" (uses := "external-site-response, external-site-shape, signed-admission, pure-row-criterion")
Fix the actual response before applying the signed criterion. The heap
integer in an accepted response determines the mathematical integer
even though the returned reference alone would leave it ambiguous.
:::


:::definition "external-site-checkers" (parent := "contracts") (uses := "external-site-rows, pure-response-shape, external-site-admission") (lean := "FirBlueprint.Targets.ExternalSite.Answer, FirBlueprint.Targets.ExternalSite.Answer.shape, FirBlueprint.Targets.ExternalSite.Answer.allowed, FirBlueprint.Targets.ExternalSite.compute?, FirBlueprint.Targets.ExternalSite.measure?, FirBlueprint.Targets.ExternalSite.admission?, FirBlueprint.Targets.ExternalSite.paid?, FirBlueprint.Targets.ExternalSite.Priced") (autoDeps := false)
Evaluate the source arguments and decode them at the requested
operation. The production checker returns a price only for an exact
row and an allowed result representation. The second checker prices
a response at a directional row, including signed tagged results.
Neither checker reads target memory or tests the available reserve.
:::


:::theorem "external-site-decision" (parent := "execution") (uses := "external-site-checkers, residual-external-data") (lean := "FirBlueprint.Targets.ExternalSite.computed, FirBlueprint.Targets.ExternalSite.add, FirBlueprint.Targets.ExternalSite.signed, FirBlueprint.Targets.ExternalSite.Rows.checked, FirBlueprint.Targets.ExternalSite.Rows.paid_iff, FirBlueprint.Targets.ExternalSite.paid_of_admitted, FirBlueprint.Targets.ExternalSite.currentDecision") (autoDeps := false)
At every validated nonempty external site for these five names,
measurement succeeds exactly when the validation interpreter can
advance twice. The first checker decides both production judgments
at the exact price. The second characterizes object call shapes with
the actual priced response. Every admitted price passes both checks.
These equivalences also cover states without a returning suffix.
:::
:::proof "external-site-decision" (uses := "nat-add-site, signed-current-site, external-site-dispatch, external-site-shape, signed-realization, nat-add-realization")
When the two steps advance, the decoded inputs reproduce the measured
answer and cost. Otherwise a measured response would construct both
steps. Use response determinism and price uniqueness for the converse
at any proposed cost.
:::


:::theorem "external-site-wide" (parent := "execution") (uses := "external-site-checkers, residual-external-data") (lean := "FirBlueprint.Targets.ExternalSite.wide, FirBlueprint.Targets.ExternalSite.agree, FirBlueprint.Targets.ExternalSite.Rows.ofWide, FirBlueprint.Targets.ExternalSite.Rows.canonical, FirBlueprint.Targets.ExternalSite.canonical") (autoDeps := false)
For an external with a `tobject` result, if each parameter is distinct
from `object`, `tagged` and `erased`, every returning validation
suffix at these numeric calls yields a price for directional execution.
:::
:::proof "external-site-wide" (uses := "external-site-static, external-site-response, external-site-decision")
At these parameter kinds Lean compatibility implies directional
refinement. No void normalization can occur. The result can refine
only `tobject`, fixing the destination annotation.
:::


:::theorem "external-site-separation" (parent := "execution") (uses := "external-site-checkers, tagged-invocation, code-step-admission") (lean := "FirBlueprint.Targets.ExternalSite.separation") (autoDeps := false)
All five generated programs distinguish the two checkers on every
32-bit input pair. The production checker returns no price. No central
step admission is possible, for any price, result kind or facts.
The directional checker reports the exact observed result cost.
:::
:::proof "external-site-separation" (uses := "tagged-generated, external-site-decision, external-site-dispatch, tagged-path")
Instantiate the decision at the prepared validated root. The strict
argument rows exclude the only possible branch. The generated call
shape and the response price supply the second check.
:::


:::theorem "admission-closure" (parent := "frontier") (owner := "w6") (tags := "refuted, statement-review") (priority := "high") (lean := "FirBlueprint.Targets.admission_of_validation") (autoDeps := true)
*Refuted.* The draft asks for uniform current-step admission from
external conformance and finite-runtime safety. A
{bpref "admission-closure-refuted"}[validated UInt32 reader] disproves
that implication even on a well-typed input, for every external
specification. The admitted declaration is retained for comparison.
:::
:::proof "admission-closure" (uses := "case-admission, schema-admission-bridge, direct-admission, return-admission, lazy-admission, lazy-hit-admission, provenance-closure, heap-miss-closure, external-admission, direct-let-closure, closure-call-closure, object-field-closure, scalar-field-closure")
The original plan would assemble the 20 branches mapped in the
{ref "admission-coverage"}[Admission coverage chapter]. It names
direct-let, closure-call and field obligations as well as external,
call/return and cache work. The schema bridge supplies the existing dispatch.
Every audit row has an editorial mapping; that does not establish an exhaustive
kernel-checked decomposition or preservation of the needed invariant across
branches. Precise statements and maintained-relation design remain work.
:::

:::theorem "validated-return" (parent := "execution") (owner := "w6") (tags := "refuted, statement-review") (priority := "high") (uses := "successful-export-property") (lean := "FirBlueprint.Targets.return_of_validation") (autoDeps := true)
*Refuted.* The {bpref "successful-export-refuted"}[wrong-kind box]
satisfies every premise but has no physical result at the required ABI.
This applies to any choice of {bpref "external-spec"}[]. The local
composition uses {bpref "admission-closure"}[], itself refuted on a
well-typed input. Retain the declaration to compare its quantifiers
with the {bpref "reader-criterion"}[exact single-reader criterion]
and the {bpref "compiler-return-preservation"}[intended public theorem].
In the historical VBP `19451b009` evaluation, this node's local proof status
and the code panel’s “complete” badge did not certify dependency closure.
{bpref "external-spec"}[] and {bpref "admission-closure"}[] contain holes.
The {ref "frontier-cases"}[frontier acceptance brief] explains the work this
selected goal should expose and the expected transitions when its prerequisites change.
:::

:::theorem "fault-closure" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "fault-post")
For a supported source execution ending in a semantic fault, derive the
corresponding executable target fault under explicit runtime/resource
contracts, without a client-supplied fault-simulation certificate. The target
must satisfy {bpref "fault-post"}[] for that exact source fault/runtime;
an unrelated ABI, memory, global or native trap is not corresponding evidence.
:::
:::proof "fault-closure" (uses := "conditional-fault")
Derive terminal fault leaves from validated code and the maintained relation,
then transport them through successful call, case, lazy and effect prefixes at
the evolving refinement witness. Review source/concrete external-failure
agreement: the successful-response external specification constrains no
`.error` result, while the concrete external-failure leaf needs the matching
installed call equation. The {ref "external-domains"}[external-domain account]
and {ref "fault-safety"}[fault/safety account] identify these retained contracts
and fault coverage boundaries.

Two interfaces remain possible: extend structured control/outcomes with
trap-aware paths and adequacy, or construct the existing fault simulation/code
weakest-precondition evidence internally and use its trap/export lifting.
The proved certificate-based {bpref "conditional-fault"}[] is the current
consumer. Either route must retain the same refined fault postcondition and
derive executable trap adequacy. The operation audit supplies an inventory;
return-only closure does not construct this general fault argument.
:::

:::theorem "closed-export" (parent := "frontier") (owner := "w6") (tags := "open") (priority := "high") (uses := "return-post, fault-post, prefix-contract, address-space")
A compiler-produced supported export has the broader property
$`P_{\mathrm{closed}}`: every finite source prefix has matching world and ordered
external observations; successful terminal evaluations satisfy
{bpref "return-post"}[] at the selected ABI; source semantic faults yield
executable traps satisfying {bpref "fault-post"}[]. Compiler-owned admission is
derived internally. Entry, external-runtime and finite-resource conditions
remain explicit. No caller-chosen future path or program simulation certificate
is accepted. Target-only failure exclusion (T4S) is a distinct claim to state
and justify when required by a selected endpoint.
:::
:::proof "closed-export" (uses := "supported-export, rooted-entry, rooted-steps, validated-return, fault-closure")
Supply compiler-derived admission to the existing rooted prefix/return chain
and compose the general fault counterpart, including external failure contracts
and trap adequacy. The {ref "frontier-cases"}[selected-goal account] identifies
these extra obligations beyond the successful-return property. This is the
pilot's top-level contracted-export target; resident linking is a further boundary.
:::

:::theorem "resident-linking" (parent := "frontier") (owner := "w6") (tags := "open, statement-review") (uses := "return-post, fault-post")
Replace the contracted resident operations used by the compiler theorem with
execution of their installed implementations, retaining explicit genuinely
external operations and finite resources. State the resulting linked execution
boundary precisely before claiming a theorem about encoded artifact bytes.
:::
:::proof "resident-linking" (uses := "closed-export")
Compose helper implementation refinements and installation/import closure
with the contracted compiler theorem. Generation tests and linked artifact
tests supply separate evidence; they do not discharge the semantic proof.
:::

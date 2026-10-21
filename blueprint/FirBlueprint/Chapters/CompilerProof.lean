import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Chapters.W6
import FirBlueprint.RetainedInitializerScene

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "From the selected program to a compiler theorem" =>
%%%
tag := "compiler-proof"
%%%

The worked theorems derive paths for specific programs and blocks. A whole
selected-program theorem must assemble them for every allowed input, including
every operation and intermediate state the program can reach. We begin with
that instance route, then explain the finite simulation argument it can use.
The same mechanism becomes a general compiler theorem only when its admission
and preservation laws are derived uniformly from compilation.

Here compilation means the backend from supported final impure LCNF to Wasm.
The argument can be connected to changing upstream pipelines through their
final-LCNF contract and semantic correspondence. The source machine, supported
lowering, primitive and external laws, ownership invariant, ABI and resource
conditions used below must still match the produced program and its execution.

# From a selected program to the general compiler theorem
%%%
tag := "retained-example-boundary"
%%%

The initializer proof demonstrates that the execution relation can support a
real construction and return to an arbitrary related caller. We want to extend
this kind of reasoning across a selected program's actual code. Such a proof
would establish compiler correctness for that program on every allowed input,
while revealing which operation and preservation lemmas the general theorem
will need.

The selected application is stored compression. The Lean function
`Zip.Wasm.compressStored : ByteArray → ByteArray` produces DEFLATE stored
blocks using `Zip.Spec.DeflateStoredCorrect.deflateStoredPure`. There is already
a source roundtrip theorem: if $`\beta` is an arbitrary byte array and $`N`
is the decoder's output-size limit, then

$$`\begin{aligned}
&\forall\beta,N,\quad |\beta|\le N\Longrightarrow\\
&\operatorname{inflateReference}(\operatorname{compressStored}(\beta),N)
=\operatorname{ok}(\beta).
\end{aligned}`

Call this application property $`Q_{\mathrm{stored}}`. It says what the source
compression algorithm does. To obtain the corresponding statement for compiled
execution, we also need the compiler property
$`\FirSuccess{p_{\mathrm{stored}}}` for the captured final-LCNF program.
The initializer supplies a local family of compiler-semantic results,
$`Q_{\mathrm{init}}`, but it does not establish the whole-export property or
prove that the selected export reaches that block.

FIR's capture installs `RetainedRC2.program` as a closed impure program.
Checked lookup and body equations identify the initializer, and production
lowering reads back that same definition. Constructor re-quotation and
fresh-process readback establish structural identity of the capture. Relating
the original Lean source semantics to the captured program remains an
additional bridge. The capture's embedded expressions are data, unsupported
metadata is rejected, and its setup identity must be recorded when the toolchain
changes.

The present plan for {bpref "stored-export-instance"}[] constructs the semantic
facts needed by {bpref "conditional-return"}[] from this actual program and
its local proofs. The consumer's admission interface quantifies every supported
function and recursively validated current outcome of the program. This is
stronger than a law only about the selected entry's reached states, and the
local initializer proof is not a proof of that uniform law. The remaining code
needs operation coverage, producer/use-site representation facts and preservation
through nested heap misses. A direct proof for the selected entry could use a
different simulation route.

The same obligations appear in the intended general theorem,

$$`\forall p,\quad H(p)\Longrightarrow \FirSuccess{p}.`

Here $`H(p)` records supported-export and static compilation, adaptation and
host-resolution evidence. The external, resource and entry contracts continue
to define the allowed invocations in $`P_{\mathrm{success}}`. The general proof
must derive compiler-owned admission and preserve the representation and heap
facts internally. {bpref "successful-export-from-admission"}[] gives the
existing conditional repackaging for an explicit specification;
{bpref "validated-return"}[] is checked local assembly specialized to the
draft external specification, while {bpref "external-spec"}[] and
{bpref "admission-closure"}[] remain unfinished.

The independent instance proof can guide those general constructions. When the
general theorem is available, the same fixed-program statement could instead
follow by specialization and discharge of its premises. Its input scope and
retained conditions would be unchanged. Computational checks can establish
closed equations about the code, export and successful compilation; semantic
behavior, related ByteArray entry data and finite resources still need their
own proofs or stated execution contracts.

A released-byte roundtrip goes further. It would compose the source roundtrip
with source-to-capture correspondence, the compiler instance and ByteArray
entry/result refinement, resident-helper and semantic-link refinement, and
encoding/release preservation for the exact artifact. The
{ref "proof-scope"}[evidence boundaries] describe those additional interfaces.
The successful-return property has a successful source run as its antecedent;
totality and complete failure coverage require further arguments. This selected
application is stored compression, rather than a theorem about Level-1 or all
DEFLATE implementations.

The source nomination is lean-zip `273d0d6cd9cab77c7f3489b0b0b1f6e543315d21`
with zip-common `4425bab1f9522307d77e8d485bc536149ba31c36`. The
[compression definition](https://github.com/kim-em/lean-zip/blob/273d0d6cd9cab77c7f3489b0b0b1f6e543315d21/Zip/Wasm/Stored.lean#L8)
and
[source roundtrip theorem](https://github.com/kim-em/lean-zip/blob/273d0d6cd9cab77c7f3489b0b0b1f6e543315d21/Zip/Spec/DeflateStoredCorrect.lean#L751)
were reviewed as Lean 4.33 source on 2026-10-05.
[The captured program](https://github.com/ejgallego/lean-fir/blob/f6850d79ff5a530ffa8bacbf804b6dfe95969912/Fir/Compiler/LCNF/retained-example/RetainedRC2.lean.in#L10)
identifies the final-LCNF object used by FIR. These are source and capture
references; no fresh external build, transitive-axiom audit or Blueprint
association of the lean-zip theorem is claimed here.

# Why these invariants are needed
%%%
tag := "w6-invariant-design"
%%%

The initializer shows why a compiler invariant has to connect the running
computation to the callers waiting behind it. Allocating a correctly represented
Array is one obligation. Returning it while preserving the caller's reuse
facts is another. The invariant provides the information needed for both,
so that each operation can leave behind a state in which the next operation
is justified.

Representation facts must be precise enough for a value's next use. A producer
can establish one encoding while a later projection, call or return requires
another property of that encoding. The compiler proof has to connect them.
This is the purpose of {bpref "provenance-closure"}[] and the
{ref "provenance-design"}[provenance argument]: they track where the needed
semantic facts come from and why they survive between production and use.

Heap operations add lifetime and resource questions. A mutation needs live
roots and appropriate ownership; reuse needs a valid retained cell and enough
physical room. An allocation needs a finite budget. The fresh initializer
also needs a construction region in which it can build a result before
publishing it to the caller. The {ref "heap-caller-invariant"}[heap and caller
argument] develops this mechanism, while {bpref "heap-miss-closure"}[] identifies
the general lazy-call obligation it must discharge.

Calls and external operations bring these facts together. Arguments and results
must have the encodings expected at their boundaries, saved frames and caches
must be restored appropriately, and external effects must obey their source
and implementation laws. The {ref "admission-coverage"}[operation map] organizes
these cases. A complete proof must derive the relevant facts from supported
compilation and preserve them through execution; the
{ref "w6-formal-catalog"}[formal catalog] records the associated results and
remaining obligations.

# From one step to an executable return
%%%
tag := "w6-proof-mechanism"
%%%

The general execution argument builds a target path by following a given
finite source computation. Its central lemma says that a successful source
step from related states has a matching finite target segment, after which
the states are related again. Once that lemma applies at every intermediate
state, induction can carry the relation all the way to a return.

Entry relation, step matching, finite composition and terminal extraction give
the proof structure. The {bpref "finite-transition-path"}[finite-path definition] is generic over
its transition relation. The concrete
{bpref "ranked-trace-simulation"}[ranked trace simulation] uses the
{bpref "resumable-target-interface"}[abstract target interface] and
{bpref "concrete-prefix-observation"}[prefix observation relation]. A
structured Wasm machine supplies the particular target instance; it is not
the definition of every abstract resumable target.
The instances here are specifically the concrete Wasm relation, generated
code, structured target machine and Talos adequacy. Reusing that structure
with a changed input contract requires proving the affected instances; it does
not preserve their hypotheses automatically.

## 1. Establish the entry relation

The {bpref "supported-export-package"}[static supported-export package]
identifies the source entry, selected export, adapted
function, host environment and result kind. The entry data relate encoded
parameters to the source environment and runtime, and the cache-alignment
condition identifies the globals used by the compiled code. These facts give
$`\FirRooted{A}{w_0}(\sigma_0,\tau_0)` through {bpref "rooted-entry"}[]. The execution
proof therefore starts with the actual compiled entry, rather than a supplied
simulation of its future behavior.

## 2. Match a successful source step

Consider a source step $`\sigma\FirSourceStep\sigma'` from a state related to
$`\tau`. The current-step admission law supplies the semantic facts for the
operation at this validated code point. A separate address-space law ensures
that its admitted resource cost fits the current frame's remaining budget.
Under these laws, {bpref "rooted-step-matching"}[] derives

$$`\begin{aligned}
&\FirRooted{A}{w}(\sigma,\tau)\ \land\ \sigma\FirSourceStep\sigma'\\
&\quad\Longrightarrow\exists m,\tau',w',\quad
 \tau\FirTargetSteps{M}{m}\tau'
 \ \land\ \FirRooted{A}{w'}(\sigma',\tau').
\end{aligned}`

The segment length $`m` can be zero. For example, a source administrative
transition can change its continuation without executing a Wasm instruction.
The theorem controls such stuttering with a natural-valued control rank
$`\kappa`: when the derived match takes zero target steps,

$$`m=0\quad\Longrightarrow\quad\kappa(\sigma')<\kappa(\sigma).`

Strict decrease prevents an infinite consecutive sequence of zero-step matches.
Other source steps may require several target instructions. The rank gives no
uniform bound on the lengths of finite stuttering bursts, and neither machine
uses the other's step count as its fuel.

The matching lemma is
{name FirTalos.Concrete.ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt.advance_of_step}`advance_of_step`;
$`\kappa` is {name FirTalos.Concrete.compilerStructuredControlRank}`compilerStructuredControlRank`.
Its source-step premise and its two uniform laws are essential. Validator
acceptance alone does not establish these semantic and resource facts.

## 3. Compose a finite path

Now follow a finite source path. Apply the matching lemma to its first step,
then to its second step using the relation just produced, and continue by
induction. Concatenating the target segments gives one target path. At each
checkpoint, the new witness relates the new states while the original export
kind $`A` stays fixed.

This is why preservation matters: an intermediate state need not satisfy a
new entry assumption. It satisfies the invariant carried from the preceding
step. The runtime part of that invariant preserves the world and ordered
external trace along each finite prefix. {bpref "rooted-steps"}[] is the
conditional finite-path theorem obtained by this composition.

## 4. Extract the terminal value and use adequacy

A successful source evaluation ends with a yielded value and no source
continuation left to run. The rooted relation then supplies the result's
representation at $`A`. The target may still have administrative labels to
unwind. {bpref "rooted-terminal-extraction"}[] extracts the represented yield
and a supported target frame stack under the same endpoint witness.

Finally, structured-return adequacy unwinds the supported labels and connects
that structured-machine path to executable Talos
termination of the selected export. We have now derived the target execution,
its result representation and its observation from the source evaluation.
This gives the successful-return property through {bpref "conditional-return"}[],
with the existential runtime described in its statement. The path proof chooses
the actual final source runtime to witness that conclusion.

A source fault requires a different terminal argument. The proved
{bpref "conditional-fault"}[] uses a supplied fault certificate to obtain a
refined executable trap. {bpref "fault-closure"}[] must construct that evidence
for general compiler execution; the {ref "fault-safety"}[fault and safety
account] explains the additional boundary.

# What is proved and what remains open
%%%
tag := "w6-theorem-menu"
%%%

The preceding argument distinguishes three kinds of result: an application
property in source Lean, local or conditional compiler execution theorems, and
a complete compiler guarantee for a selected program or all supported programs.
The current proof boundary is summarized below. The formal catalog records each
statement and the trust chapter explains its evidence.

:::table +header
*
  * Claim
  * Guarantee
  * Status and retained premises
*
  * Source stored-compression roundtrip, $`Q_{\mathrm{stored}}`
  * Decoding the compressed source bytes returns the original arbitrary byte array, with an explicit decoder output-size bound.
  * Reviewed theorem source at the pinned lean-zip revision; no fresh external build or Blueprint association. See the {ref "retained-example-boundary"}[source statement].
*
  * Captured initializer family, $`Q_{\mathrm{init}}`
  * A derived target path matches thirteen source steps and fresh-region publication; the fourteen-step companion restores the rooted validated caller.
  * Genuine local semantic proofs cited as reviewed source evidence. Primitive/handler laws, related callers, cold cache and finite headroom remain inputs; neither theorem proves the whole export. The {ref "worked-retained-initializer"}[worked proof] follows the actual states and lemma composition.
*
  * {bpref "rooted-steps"}[] and {bpref "conditional-return"}[]
  * Every finite source prefix has a matching target path; a successful source evaluation yields an actual export return with the selected ABI and exact observation.
  * Proved conditional theorems. Uniform compiler admission, address-space safety and the existing entry/cache/arity conditions are supplied.
*
  * {bpref "stored-export-instance"}[]
  * $`\FirSuccess{p_{\mathrm{stored}}}` for the selected captured program, universally over its allowed inputs.
  * Open. First construct this program's semantic facts and use the proved conditional consumer; the unfinished general theorem is not a prerequisite.
*
  * {bpref "validated-return"}[]
  * Eventually, $`\forall p,\ H(p)\Longrightarrow \FirSuccess{p}` for supported compiled exports.
  * Local composition is checked, but the external specification and admission construction are explicit holes. $`H` is static supported-export/compilation evidence; compiler-owned admission must be derived.
*
  * Faults, closed exports and resident linking
  * {bpref "conditional-fault"}[] proves a refined executable trap from a supplied certificate. {bpref "closed-export"}[] would combine prefixes, returns and faults; {bpref "resident-linking"}[] adds installed implementations.
  * The certificate consumer is proved; general fault construction and both extensions are open. Linking and released-byte correctness require their own bridges.
:::

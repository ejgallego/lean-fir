import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Chapters.W6
import FirBlueprint.RetainedInitializerScene

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Guarantees, scope and proof strategy" =>
%%%
tag := "compiler-argument"
%%%

FIR takes programs in the {bpref "lcnf_phase_program"}[final impure form] of
*Lean Compiler Normal Form* (LCNF) and compiles them to WebAssembly (Wasm).
At this late compiler stage, allocation, mutation and reference counting are
explicit. This paper studies whether running the generated code preserves the
behavior of the program given to FIR.

As a simple illustration, consider a function that takes a 64-bit unsigned
integer, Lean's `UInt64`, and returns it unchanged. Its intermediate code
returns the supplied number. The compiled module exposes a callable function,
called an *export*, whose argument is a Wasm encoding of that number. Does
calling this export return the corresponding number? We want an answer for
every permitted input. The {bpref "uint64-identity-fixture"}[captured identity]
below fixes the source program and its parameter; the
{bpref "uint64-identity-export-instance"}[export goal] states that all-input claim.

To compare these executions, we first specify how each program runs. The
source machine executes the intermediate code with
{bpref "machine_semantic_domains"}[values and a heap of objects]; the
{ref "w6-machines"}[target machine] executes Wasm with numeric words and linear
memory. The identity example needs a correspondence between the source number
and its Wasm encoding. For an Array result, the proof must also explain which
memory represents the Array and its contents. When a program performs external
operations, it must account for their
{bpref "machine_observation_projection"}[observable effects] too.

The desired guarantee is this: whenever the source computation returns after
finitely many steps, the compiled export also returns a representation of the
same value and preserves the observable external effects. The initial
arguments and memory must represent the source data, and the operations and
resources used by the run must meet their contracts. The export's result
encoding is fixed before execution. This claim does not assert that the source
terminates on every input. We state its precise conditions in
{ref "w6-notation"}[the correctness property].

A *capture* records the declarations and code at this LCNF boundary. The
source machine executes that {bpref "lcnf_program_strata"}[captured program].
Proving that earlier compiler passes and capture preserve the behavior of the
original Lean program is a separate obligation.

We develop the argument first for selected programs, using their actual
compiled code and the semantic behavior of their operations. Each program is
fixed, while its inputs vary. Local proofs and conditional execution theorems
are available; the complete proof for the selected compression export remains
open. These cases expose invariants that a general compiler proof must
establish for every supported compilation, allowing the selected-program
guarantees to follow by specialization.

The {bpref "literal42-body-export-instance"}[fixed literal example] already
establishes its compilation, related entry and concrete export return. For the
captured identity, the
{bpref "uint64-identity-export-from-related-runtime"}[conditional compiler theorem]
connects a named source invocation to concrete Wasm return for every `UInt64`
input. It assumes successful lowering, acceptance of that output by FIR's
symbolic validator, and exact parameter classification. From these facts the
proof constructs the adapted module. The source runtime and target store may
contain existing data, provided they are related and the target failure channel
is clear. Both executions preserve those states. The target validator
calculation and execution argument are checked; establishing the source-side compiler checks for this fixed capture
is the next step toward its
{bpref "uint64-identity-export-instance"}[unconditional guarantee].

The {bpref "uint64-identity-lowering-of-type-scope"}[lowering calculation] is
proved given classification and a signature scope check.
{bpref "uint64-identity-symbolic-validation"}[Symbolic validation] remains open.
The {ref "development-roadmap"}[roadmap] identifies the collector and
instruction-checker interfaces needed by these remaining proofs.

The identity's {bpref "uint64-identity-argument-shape"}[entry-domain theorem]
characterizes the admissible argument pairs exactly: one source `UInt64` scalar
and its identical `i64` word. This semantic condition matters even when two
source kinds share a Wasm carrier. The
{bpref "uint64-identity-same-carrier-not-entry"}[entry diagnostic] shows that
source return alone does not establish it.

A {bpref "named-source-entry"}[named source invocation] first performs declaration
entry and may also publish a nullary result in the source cache. The
{bpref "uint64-identity-named-source-return"}[scalar identity's source path]
preserves any initial source runtime; the source/target theorem requires that
runtime to be related to the initial target store. The
{bpref "literal42-named-cache-publication"}[nullary literal] publishes its
result in that cache.

The {ref "source-machine"}[source specification] defines the machine, and
{ref "source-execution"}[effects and observations] describe its public
behavior. We then introduce {ref "target-refinement"}[the target and its
relation to the source], follow
{ref "concrete-literal-walkthrough"}[a literal through a concrete Wasm export],
and assemble {ref "compiler-proof"}[the selected-program and general arguments].
A different compiler can connect at the same LCNF boundary by proving the
required syntax, runtime, ownership and operation contracts; changes to those
contracts may require new backend proofs. The
{ref "source-disposition-inventory"}[definition and evidence map] identifies
the operative interfaces, research proposals and historical accounts.

# Which programs and which correctness claim?
%%%
tag := "paper-program-scope"
%%%

:::definition "lcnf_phase_program" (lean := "Fir.LeanIR.Program") (autoDeps := false)
A phase program is a record containing a finite array of declarations indexed
by Lean's base, mono or impure LCNF phase. The declarations use that phase's
purity index. Base and mono share a pure syntax index; the phase parameter
keeps their program types distinct. The record itself carries no well-formedness
or compiler-admissibility proof.
:::

:::definition "lcnf-phase-well-formedness" (uses := "lcnf_phase_program") (lean := "Fir.LeanIR.WellFormedAt") (autoDeps := false)
For a program at a fixed phase, `WellFormedAt` has one constructor per phase.
Base and mono require pairwise distinct declaration names. Impure requires
those distinct names and `Program.ImpureHygienic`: every declaration passes
the impure structural hygiene check. These are deliberately small structural
invariants, not ownership, primitive correctness or compiler admissibility.
:::

This paper's executable machine concerns the final impure phase;
earlier-phase semantics, including `toMono` and `toImpure`, require additional
interfaces. A {name Fir.LeanIR.CheckedProgram}`CheckedProgram` packages the
{bpref "lcnf_phase_program"}[program] and its
{bpref "lcnf-phase-well-formedness"}[phase well-formedness proof].

:::definition "lcnf_program_strata" (uses := "lcnf_phase_program") (autoDeps := false)
Four domains must be distinguished: raw syntax; a phase program; a
compiler-admissible program satisfying the theorem's static and semantic
premises; and a compiler-produced checkpoint from a named pipeline boundary.
A raw malformed program can reveal a contract gap without establishing a
compiler bug. A captured checkpoint identifies an input to the proof, while
admissibility still requires evidence for every invariant the proof uses.
:::

This development version uses Lean 4.35.0 and the native Blueprint pipeline.
Its generated source pages identify the documentation checkout; a local build
does not by itself establish main integration or deployment. The earlier
research draft described Lean 4.32.0. Its machine account is retained alongside
the current runtime, which includes Arrays and updated boxing behavior. Syntax,
pass order and runtime laws are versioned inputs; the
{ref "source-disposition-inventory"}[supporting evidence] identifies the port.

# A call that must return to its caller
%%%
tag := "retained-motivation"
%%%

Our example is an initializer in a captured Lean program. It takes no arguments,
creates an Array with capacity five, pushes tagged zero into it, and returns
the resulting singleton. Its caller is paused at a let binding: it needs the
Array in order to bind the destination variable and continue. During the call,
the machine must remember both the caller's variables and where its execution
should resume.

The initializer is lazy. Its result is stored in a global cache, so later calls
can reuse it. We consider a cold cache, where the result is absent and the body
runs. Returning from that body is only part of the operation. The runtime must
also publish the Array in the cache and mark its owned heap graph persistent,
protecting those cells from ordinary reuse, before it resumes the source caller.

Publication creates the main proof problem. The suspended caller may hold a
reuse token for an older heap cell, together with facts that allow it to reuse
that cell later. Those facts require the cell to remain ordinary, or
nonpersistent. The initializer must therefore return an Array whose publication
preserves them. We will prove this by separating the freshly constructed graph
from the caller's tracked cells. The local theorem applies to any supported
caller satisfying its assumptions; correctness of the selected compression
export, including whether it reaches this block, is a further question.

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

The goal is a successful-return compiler theorem. For a fixed captured program
and its compiled Wasm export, every allowed input and related entry state
should have this property: whenever the source returns after finitely many
steps, the export returns a representation of the same value and preserves the
observable external effects. The export's result encoding is fixed in advance.
The theorem is conditional on source success; it does not assert termination
on every input.

We develop this argument first for selected programs, using their actual
compiled code and the semantic behavior of their operations. The selected
program is fixed but its inputs are universally quantified. Local proofs and
conditional execution theorems are available; the complete Stored-export
instance remains open. Once these instances expose the necessary invariants,
a general compiler theorem can establish the same guarantees by specialization.

Our source boundary is the captured final impure form of *Lean Compiler Normal Form* (LCNF). At that boundary, allocation, mutation and
reference counting are explicit. The {ref "source-machine"}[source machine]
explains its execution; {ref "source-execution"}[effects and observations]
explain its public behavior. Relating the original Lean program to this
capture is an additional proof. After the source specification, we introduce
{ref "target-refinement"}[the target and refinement relation], prove
{ref "worked-examples"}[concrete cases], and assemble
{ref "compiler-proof"}[the selected-program and general arguments].

The main proof boundary is admissible final impure LCNF to concrete Wasm.
Earlier compiler passes and the capture process must establish that their
output meets this boundary. A different compiler can connect here by proving
the required syntax, runtime, ownership and operation contracts; changes to
those contracts may require new backend proofs. The
{ref "source-disposition-inventory"}[definition and evidence map] identifies
the operative interfaces, research proposals and historical accounts.

# Which programs and which correctness claim?
%%%
tag := "paper-program-scope"
%%%

:::definition "lcnf_phase_program" (autoDeps := false)
A phase program is a declaration group indexed by Lean's base, mono or impure
LCNF phase. Base and mono share a pure syntax index but have different phase
invariants. {name Fir.LeanIR.Program}`Program` and {name Fir.LeanIR.WellFormedAt}`WellFormedAt` record the phase and its checked
structural facts. This paper's executable machine concerns the final impure
phase; earlier-phase semantics, including `toMono` and `toImpure`, require
additional interfaces.
:::

:::definition "lcnf_program_strata" (uses := "lcnf_phase_program") (autoDeps := false)
Four domains must be distinguished: raw syntax; a phase program; a
compiler-admissible program satisfying the theorem's static and semantic
premises; and a compiler-produced checkpoint from a named pipeline boundary.
A raw malformed program can reveal a contract gap without establishing a
compiler bug. A captured checkpoint identifies an input to the proof, while
admissibility still requires evidence for every invariant the proof uses.
:::

The presentation uses accepted FIR sources with Lean 4.34.1 and the maintained
native Blueprint pipeline. The earlier research draft described Lean 4.32.0.
Its machine dispatcher survives unchanged, but the runtime now includes Arrays
and updated boxing behavior. Syntax, pass order and runtime laws are versioned
inputs, rather than timeless assumptions; the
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

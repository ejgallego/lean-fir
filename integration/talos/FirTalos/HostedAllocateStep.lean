import Batteries.Tactic.OpenPrivate
import FirTalos.HostedContinuation

/-!
# A heap constructor inside an admitted hosted function

This is the constructor case of the CodeImage simulation, stated with its
exact dynamic target interval. The constructor segment's end relation carries
the actual allocated heap, extended address map and successful continuation.
-/

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private reenter split_program from FirTalos.HostedContinuation

variable {E R : Type} {view : Array ConcreteExternalEvent → Array E}
  {event : E → Observed → Prop} {tables : ClosureTables} {seed : AddrMap}
  {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32}
  {decl : LCNF.LetDecl .impure} {tail : Spec.Code}
  {st next : Spec.State .bits32} {ctx : Fir.Wasm.Context}
  {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {stack : List Wasm.Value} {outer : Wasm.Program} {frames : List StructuredWasmFrame}
  {before : StructuredWasmState Host}
  {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
  {isAtomic : Wasm.Instruction → Bool}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
  {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}

/-- At an arbitrary matched code boundary, a reference constructor consumes
its real operand loads, allocation import and destination store, then resumes
the compiled continuation with the actual related allocation. The endpoint
is on the caller's absolute target clock and the segment length is exact. -/
theorem CodeImage.advance_referenceConstructor
    {n time : Nat}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code sc (.let decl tail))
    (ctor : decl.value = .ctor info raw) (ref : info.isRef = true)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (small : SmallRun mod oracle entry input)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (setAtomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace)
        terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
      (fun s => view s.store.host.runtime.trace) (fun s => s.store.host.runtime.world))
    (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic
      (fun s => view s.host.runtime.trace) (fun s => s.host.runtime.world)
      terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (CodeImage mod tables seed ctx source fn labels stack outer frames view event)
      next time before,
        advance.segment.last = time + (raw.size + 2) := by
  obtain ⟨initial, pc, savedFrames⟩ := before
  obtain ⟨trace, world, saved, _, _, code, program, ls, m, state, ok, emitted,
    run, same, ext, heap, charge, ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  obtain ⟨valueCode, suffixCode, compiled, continued, rfl⟩ := compileCode_let_inv ok
  obtain ⟨first, last, emit, final, rfl⟩ := split_program emitted
  change savedFrames = frames at saved
  change pc = _ at run
  subst savedFrames pc
  rw [List.append_assoc]
  obtain ⟨advance, length⟩ := constructor_segment (observe := viewEvents view)
    accepted admissible entryArgs owned reached ctrl ctor ref step compiled emit image
    (fun _ _ => trivial) constAtomic getAtomic adapted resolved heap charge small setAtomic
    law (last ++ outer) frames time
  exact ⟨⟨advance.segment, advance.beginsAt, advance.startsAt,
    reenter trace world continued final same ext advance.relatedAtEnd⟩, length⟩

end FirTalos.HostedSteps

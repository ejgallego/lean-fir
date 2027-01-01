module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedReturn
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn

/-!
# A heap constructor inside an admitted hosted function

This is the constructor case of the CodeImage simulation, stated with its
exact dynamic target interval. The constructor segment's end relation carries
the actual allocated heap, extended address map and successful continuation.
-/

@[expose] public section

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
    {n : Nat}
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


open private follow_interval from FirTalos.HostedReturn

/-- A constructor followed by a direct return reaches the terminal readout
after exactly one step per field and six more steps. The returned relation
uses the post-allocation heap and its extended address map. -/
theorem CodeImage.referenceConstructor_return
    {n time : Nat} {x : FVarId} {last : Spec.State .bits32} {scope : Spec.Scope .bits32}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {initial : StructuredWasmState Host} {obs : ConcreteExternalEvent → Observed → Prop}
    (current : CodeImage mod tables seed ctx source fn labels [] outer [] id obs st before)
    (ctrl : st.control = .code sc (.let decl (.return x)))
    (ctor : decl.value = .ctor info raw) (ref : info.isRef = true)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (small : SmallRun mod oracle entry input)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (ret : next.control = .code scope (.return x)) (kept : KeepsResult scope)
    (result : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle next = .inr last)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (imported : ImportedCallObservationLaw target.wasmModule hosts.env)
    (start : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr before) :
    ∃ v c m, ∃ (store : Wasm.Store Host), last = { next with control := .ret v } ∧
      seed.Extends m ∧ HeapRel tables next.rt.heap store.host.runtime.heap m ∧
      SpecValueRel m c v ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial
        (time + raw.size + 6) =
        .inl (.terminates store.host.runtime.trace store.host.runtime.world
          ⟨⟨store.host.runtime.heap, cache store⟩, c⟩) := by
  obtain ⟨move, length⟩ := current.advance_referenceConstructor
    (isAtomic := hostedAtomic) (terminal := readReturn cache) (fallback := trap)
    ctrl ctor ref accepted admissible entryArgs owned small reached step adapted resolved
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (targetTraceStepLaw imported) time
  let interval := RankedAdvance.ofSegment (target := localMachine (readReturn cache) trap imported)
    (st := st) (rank := codeRank) move
  have atReturn := follow_interval (imported := imported) interval start
  obtain ⟨v,c,m,state,ext,heap,value,terminal⟩ :=
    CodeImage.return_at interval.related ret kept result atReturn
  refine ⟨v,c,m,_,state,ext,heap,value,?_⟩
  have elapsed : interval.last = time + (raw.size + 2) := length
  rw [show time + raw.size + 6 = interval.last + 4 by omega]
  exact terminal

end FirTalos.HostedSteps

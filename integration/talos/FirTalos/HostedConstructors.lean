module

public import Fir.Compiler.HeapConstructors
public import FirTalos.HostedAllocation
public import FirTalos.HostedBindings
public import FirTalos.HostedOperands

/-!
# A hosted reference constructor from the first load to the continuation

The checked source step and the compiler determine both the operand list
and the selected allocation import. Loading a variable number of fields
takes exactly one instruction per argument. On success the call and write
finish the segment. On a shortage the same prefix identifies the failing
machine instruction.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedOperands

variable {E R : Type} {isAtomic : Wasm.Instruction → Bool}
  {observe : ConcreteRuntimeState → Array E}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
  {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
  {entry : Name} {oracle : Spec.ExternalOracle .bits32} {input : SourceInput} {n : Nat}
  {mod : Spec.Module} {sc : Spec.Scope .bits32} {tail : Spec.Code}
  {st next : Spec.State .bits32} {decl : LCNF.LetDecl .impure}
  {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
  {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
  {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {labels : LabelContext} {fn : Fir.Wasm.Function}
  {program rest : Wasm.Program} {initial : Wasm.Store Host} {frames : List StructuredWasmFrame}
  {ls : Wasm.Locals} {m : AddrMap} {tables : ClosureTables} {need : FVarId → Prop}

/-- Split the physical operand prefix and locate both numeric indices of
the binding in the actual adapted suffix. -/
private theorem suffix {op : RuntimeOp} {x : FVarId}
    (emitted : instructions source fn labels
      (code ++ [.call (.runtime op), .localSet x]) = .ok program) :
    ∃ loads id index,
      instructions source fn labels code = .ok loads ∧
      instructions source fn labels [.call (.runtime op), .localSet x] =
        .ok [.call id, .localSet index] ∧
      callIndex? source (.runtime op) = some id ∧ program = loads ++ [.call id, .localSet index] := by
  rw [instructions_append] at emitted
  cases pre : instructions source fn labels code with
  | error => simp [pre, bind, Except.bind] at emitted
  | ok loads =>
    cases post : instructions source fn labels [.call (.runtime op), .localSet x] with
    | error => simp [pre, post, bind, Except.bind] at emitted
    | ok pair =>
      obtain ⟨id, index, called, _, rfl⟩ := adapted_call_set post
      simp only [pre, post, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
      exact ⟨_, id, index, rfl, rfl, called, emitted.symm⟩

private theorem load_constructor
    (observe : ConcreteRuntimeState → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts)
    (initial : Wasm.Store Host) (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let decl tail))
    (ctor : decl.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (image : LocalImage m sc need fn ls)
    (used : ∀ x, (.fvar x : Spec.Arg) ∈ raw → need x)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true) :
    ∃ (xs : Array (Spec.Value .bits32)) (fields : List Word32) (kinds : Array AbiKind)
      (result : AbiKind) (id index : Nat),
      Spec.layoutFits .bits32 .leanC info = true ∧ xs.size = info.size ∧
      fields.length = info.size ∧ fields.length = kinds.size ∧
      (∀ (i : Nat) v, xs[i]? = some v → ∃ w, fields.toArray[i]? = some w ∧ SpecObjectRel m w v) ∧
      callIndex? source (.runtime (.allocCtor info kinds result)) = some id ∧
      instructions source fn labels [.call (.runtime (.allocCtor info kinds result)),
        .localSet decl.fvarId] = .ok [.call id, .localSet index] ∧
      let alloc := Spec.alloc st.rt.heap (.ctor (newCtor info xs))
      next = { st with rt.heap := alloc.1
                       control := .code (Spec.boundScope sc decl.fvarId alloc.2) tail } ∧
      let before : StructuredWasmState Host := ⟨initial, .running ls (program ++ rest), frames⟩
      let atCall := allocSite initial ls fields id (.localSet index :: rest) frames
      let machine := targetStepWithTerminal isAtomic (fun s => observe s.host.runtime)
        terminal (classifyHeapTrap observe fallback) target.wasmModule hosts.env
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) raw.size before atCall ∧
        ∀ start time, atTime machine start time = .inr before →
          atTime machine start (time + raw.size) = .inr atCall := by
  obtain ⟨xs, fields, kinds, result, fits, _, size, arity, count, emittedCode,
      loads, words, state⟩ := constructor_operands accepted admissible entryArgs owned reached
        ctrl ctor ref step compiled (image.arguments used)
  rw [emittedCode, List.append_assoc] at emitted
  obtain ⟨pre, id, index, adapted, post, called, rfl⟩ := suffix emitted
  have mapping : Word32LocalMap image.locals (fn.params.toList ++ fn.locals.toList) ls :=
    fun {_ _} get => image.physical get
  have path := load_segment isAtomic (fun s => observe s.host.runtime) terminal
    (classifyHeapTrap observe fallback) loads adapted constAtomic getAtomic
    target.wasmModule hosts.env initial ls mapping (.call id :: .localSet index :: rest) frames
  refine ⟨xs, fields, kinds, result, id, index, fits, size, arity, count,
    words, called, post, state, ?_⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append, Array.size_map,
    allocSite, fieldValues] using path

/-- A checked reference constructor in a small run advances the actual
public simulation from the first argument load to the instruction after
the assignment. The source arity determines the complete segment length. -/
theorem constructor_segment
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let decl tail))
    (ctor : decl.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (image : LocalImage m sc need fn ls)
    (used : ∀ x, (.fvar x : Spec.Arg) ∈ raw → need x)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (rel : HeapRel tables st.rt.heap initial.host.runtime.heap m)
    (budget : WithinCharge initial.host.runtime.heap st.rt.heap)
    (small : SmallRun mod oracle entry input)
    (setAtomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic (fun s => observe s.host.runtime)
        terminal (classifyHeapTrap observe fallback) target.wasmModule hosts.env)
      (fun s => observe s.store.host.runtime) (fun s => s.store.host.runtime.world))
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic
      (fun s => observe s.host.runtime) (fun s => s.host.runtime.world)
      terminal (classifyHeapTrap observe fallback) target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (BindingAfter tables st sc decl.fvarId tail m need fn initial ls rest frames)
      next time ⟨initial, .running ls (program ++ rest), frames⟩,
        advance.segment.last = time + (raw.size + 2) := by
  obtain ⟨xs, fields, kinds, result, id, index, fits, size, arity, count, words,
      called, post, state, path, load⟩ :=
    load_constructor observe terminal fallback target hosts initial rest frames
      accepted admissible entryArgs owned reached ctrl ctor ref step compiled emitted
      image used constAtomic getAtomic
  have room : heapBase + heapBytes next.rt.heap ≤ wordModulus :=
    Nat.le_trans (Nat.add_le_add_left
      (small.heap (n := n + 1) (s := next) (by rw [Spec.atTime, reached]; exact step)) heapBase)
      (by decide : heapBase + floorBytes ≤ wordModulus)
  let alloc := Spec.alloc st.rt.heap (.ctor (newCtor info xs))
  have heapEq : next.rt.heap = alloc.1 := by rw [state]
  rw [heapEq] at room
  obtain ⟨idx, out, mem, a, m', found, ext, heap, charge, val, update, pars, locals,
      stack, _, assign⟩ :=
    constructor_set observe fallback isAtomic terminal adapted resolved post rel budget
      fits ref arity count size words room image.shape setAtomic rest frames
  let before : StructuredWasmState Host := ⟨initial, .running ls (program ++ rest), frames⟩
  let after : StructuredWasmState Host := ⟨replaceHeap initial mem, .running out rest, frames⟩
  have related : BindingAfter tables st sc decl.fvarId tail m need fn initial ls rest frames
      next after := by
    refine ⟨alloc.2, out, m', ?_, rfl, rfl, stack, .inr rfl, ext, ?_, ?_,
      ⟨image.assign found ext val update pars locals⟩⟩
    · rw [heapEq]
      exact state
    · rw [heapEq]
      exact heap
    · rw [heapEq]
      exact charge
  have done := assign before (0 + raw.size) (load before 0 rfl)
  rw [Nat.zero_add] at done
  exact ⟨advanceOfTime law (by omega : 0 < raw.size + 2) done related time, rfl⟩

/-- From a matched prefix at the start of the let, actual operand
execution excludes an earlier wrong step at the allocation. The failed
call then determines the exact exhaustion index, byte charge and trace. -/
theorem constructor_exhaustion
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let decl tail))
    (ctor : decl.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (image : LocalImage m sc need fn ls)
    (used : ∀ x, (.fvar x : Spec.Arg) ∈ raw → need x)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (rel : HeapRel tables st.rt.heap initial.host.runtime.heap m)
    (lack : wordModulus - initial.host.runtime.heap.heapCursor <
      (ConstructorLayout.ofInfo info).allocationBytes)
    {start : StructuredWasmState Host} {time : Nat}
    (prior : FinitePath (StructuredWasmStep target.wasmModule hosts.env) time start
      ⟨initial, .running ls (program ++ rest), frames⟩)
    (live : atTime (targetStepWithTerminal isAtomic (fun s => observe s.host.runtime)
        terminal (classifyHeapTrap observe fallback) target.wasmModule hosts.env)
        start time = .inr ⟨initial, .running ls (program ++ rest), frames⟩) :
    let machine := targetStepWithTerminal isAtomic (fun s => observe s.host.runtime)
        terminal (classifyHeapTrap observe fallback) target.wasmModule hosts.env
    let failAt := time + raw.size
    let behavior : Behavior E R ExhaustionWitness := .exhausted
      (observe initial.host.runtime) initial.host.runtime.world (allocWitness initial failAt info lack)
    ∃ cut : ValidCut (classifyHeapTrap observe fallback) target.wasmModule hosts.env start failAt,
      classifyHeapTrap observe fallback failAt cut.trapStore = behavior ∧
      atTime machine start (failAt + 1) = .inl behavior ∧
      TraceRuns machine (fun s => observe s.store.host.runtime)
        (fun s => s.store.host.runtime.world) start behavior := by
  obtain ⟨_, fields, kinds, result, id, index, fits, _, arity, count, _,
      called, _, _, path, load⟩ :=
    load_constructor observe terminal fallback target hosts initial rest frames
      accepted admissible entryArgs owned reached ctrl ctor ref step compiled emitted
      image used constAtomic getAtomic
  have reachedCall := load start time live
  have full := prior.trans path
  obtain ⟨cut, _, _, _, _, classified⟩ :=
    constructor_cut observe fallback isAtomic terminal adapted resolved called rel fits
      ref arity count lack full
  refine ⟨cut, classified, ?_⟩
  exact constructor_run observe fallback isAtomic terminal adapted resolved called rel
    fits ref arity count lack full (by
      intro tr
      simp only [reachedCall, ne_eq, reduceCtorEq, not_false_eq_true])

end FirTalos.HostedSteps

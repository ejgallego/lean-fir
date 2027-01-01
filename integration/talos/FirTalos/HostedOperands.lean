module

public import Fir.Compiler.HeapArguments
public import Batteries.Data.List.Basic
public import FirTalos.Adapter
public import FirTalos.GenericTargetMachine

/-!
# Hosted operand-load segments

Compile and execute a flat sequence of erased constants and resolved local
reads as one exact structured-machine segment.
-/

@[expose] public section

namespace FirTalos.HostedOperands

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Correctness FirTalos.GenericTargetMachine

/-- Every successful concrete word32 binding names the corresponding target
local slot and value. -/
def Word32LocalMap (locals : FVarId → Option ConcreteValue)
    (bindings : List (FVarId × AbiKind)) (actual : Wasm.Locals) : Prop :=
  ∀ {x word}, locals x = some (.word32 word) →
    ∃ index, FirTalos.findFVar? bindings x = some index ∧
      actual.get index = some (.i32 (UInt32.ofNat word.value))

/-- A target operand instruction which pushes the indicated word. -/
inductive TargetWordLoad (actual : Wasm.Locals) : Wasm.Instruction → Word32 → Prop
  | erased : TargetWordLoad actual (.const 0) Word32.zero
  | localGet {index word}
      (found : actual.get index = some (.i32 (UInt32.ofNat word.value))) :
      TargetWordLoad actual (.localGet index) word

private theorem traceRel_loads_forall₂ {locals : FVarId → Option ConcreteValue}
    {code : List Fir.Wasm.Instruction} {fields : List Word32}
    (related : TraceRel (Loads locals) code.toArray
      (fields.map ConcreteValue.word32).toArray) :
    List.Forall₂ (fun instruction word => Loads locals instruction (.word32 word)) code fields := by
  induction code generalizing fields with
  | nil =>
      cases fields with
      | nil => exact .nil
      | cons word fields =>
          simp only [TraceRel, List.size_toArray, List.length_nil, List.length_map,
            List.length_cons, List.map_cons] at related
          omega
  | cons instruction code ih =>
      cases fields with
      | nil =>
          simp only [TraceRel, List.size_toArray, List.length_nil, List.length_cons,
            List.length_map] at related
          omega
      | cons word fields =>
          rcases related with ⟨sizes, elements⟩
          have sizes' := sizes
          simp only [List.size_toArray, List.length_cons, List.length_map] at sizes'
          have tailSizes : code.length = fields.length := Nat.add_right_cancel sizes'
          have head : Loads locals instruction (.word32 word) := by
            have atZero := elements 0 (by simp) (by simp)
            simpa using atZero
          have tail : TraceRel (Loads locals) code.toArray
              (fields.map ConcreteValue.word32).toArray := by
            refine ⟨by simpa only [List.size_toArray, List.length_map] using tailSizes, ?_⟩
            intro i hiCode hiFields
            have hiCode' : i < code.length := by
              simpa only [List.size_toArray] using hiCode
            have hiFields' : i < fields.length := by
              simpa only [List.size_toArray, List.length_map] using hiFields
            have codeBound : i + 1 < (instruction :: code).toArray.size := by
              simpa only [List.size_toArray, List.length_cons] using Nat.succ_lt_succ hiCode'
            have fieldsBound : i + 1 < (List.map ConcreteValue.word32 (word :: fields)).toArray.size := by
              simpa only [List.size_toArray, List.length_cons, List.length_map] using Nat.succ_lt_succ hiFields'
            exact by
              simpa only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_map] using
                elements (i + 1) codeBound fieldsBound
          exact .cons head (ih tail)

private theorem adapt_loaded_instruction
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {locals : FVarId → Option ConcreteValue}
    {actual : Wasm.Locals} {instruction : Fir.Wasm.Instruction} {word : Word32}
    (loaded : Loads locals instruction (.word32 word))
    (mapping : Word32LocalMap locals (fn.params.toList ++ fn.locals.toList) actual) :
    ∃ adapted : Wasm.Instruction,
      FirTalos.instruction source fn labels instruction = .ok adapted ∧
      TargetWordLoad actual adapted word := by
  cases loaded with
  | erased =>
      exact ⟨.const 0, by simp [FirTalos.instruction, pure, Except.pure], .erased⟩
  | localGet found =>
      obtain ⟨index, resolved, value⟩ := mapping found
      exact ⟨.localGet index,
        by simp [FirTalos.instruction, resolved, pure, Except.pure],
        .localGet value⟩

private theorem adapt_loaded_program
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {locals : FVarId → Option ConcreteValue}
    {actual : Wasm.Locals} {code : List Fir.Wasm.Instruction} {fields : List Word32}
    (loaded : List.Forall₂ (fun instruction word => Loads locals instruction (.word32 word)) code fields)
    (mapping : Word32LocalMap locals (fn.params.toList ++ fn.locals.toList) actual) :
    ∃ adapted : Wasm.Program,
      FirTalos.instructions source fn labels code = .ok adapted ∧
      List.Forall₂ (TargetWordLoad actual) adapted fields := by
  induction loaded with
  | nil => exact ⟨[], by simp [FirTalos.instructions, pure, Except.pure], .nil⟩
  | @cons instruction word code fields head tail ih =>
      obtain ⟨adaptedHead, headEq, headLoad⟩ :=
        adapt_loaded_instruction (source := source) (fn := fn) (labels := labels) head mapping
      obtain ⟨adaptedTail, tailEq, tailLoad⟩ := ih
      refine ⟨adaptedHead :: adaptedTail, ?_, .cons headLoad tailLoad⟩
      simp [FirTalos.instructions, headEq, tailEq, Bind.bind, Except.bind, pure, Except.pure]

private theorem target_word_load_step {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    {store : Wasm.Store σ} {base locals : Wasm.Locals}
    (sameSlots : locals.params = base.params ∧ locals.locals = base.locals)
    {instruction : Wasm.Instruction} {word : Word32}
    (loaded : TargetWordLoad base instruction word)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    StructuredWasmStep mod env
      ⟨store, .running locals (instruction :: rest), frames⟩
      ⟨store, .running {locals with values := .i32 (UInt32.ofNat word.value) :: locals.values} rest, frames⟩ ∧
    ∀ time, targetStepWithTerminal isAtomic trace terminal classify mod env time
      ⟨store, .running locals (instruction :: rest), frames⟩ =
      .inr ⟨store, .running {locals with values := .i32 (UInt32.ofNat word.value) :: locals.values} rest, frames⟩ := by
  cases loaded with
  | erased =>
      have executed : Wasm.execOne 1 mod store locals (.const 0) env =
          .Fallthrough store {locals with values := .i32 0 :: locals.values} := by
        simp [Wasm.execOne.eq_def]
      refine ⟨.atomic (by trivial) executed, ?_⟩
      intro time
      simp [Fir.Wasm.Concrete.Word32.zero, targetStepWithTerminal, constAtomic 0, executed]
  | @localGet index word found =>
      have currentFound : locals.get index = some (.i32 (UInt32.ofNat word.value)) := by
        simpa [Wasm.Locals.get, sameSlots.1, sameSlots.2] using found
      have executed : Wasm.execOne 1 mod store locals (.localGet index) env =
          .Fallthrough store {locals with values := .i32 (UInt32.ofNat word.value) :: locals.values} := by
        simp only [Wasm.execOne.eq_def, currentFound]
      refine ⟨.atomic (by trivial) executed, ?_⟩
      intro time
      simp [targetStepWithTerminal, getAtomic index, executed]

private theorem target_word_loads_path {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    {store : Wasm.Store σ} {base locals : Wasm.Locals} {program : Wasm.Program}
    {fields : List Word32}
    (loaded : List.Forall₂ (TargetWordLoad base) program fields)
    (sameSlots : locals.params = base.params ∧ locals.locals = base.locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    FinitePath (StructuredWasmStep mod env) fields.length
      ⟨store, .running locals (program ++ rest), frames⟩
      ⟨store, .running
        {locals with values := (fields.map fun word => Wasm.Value.i32 (UInt32.ofNat word.value)).reverse ++ locals.values}
        rest, frames⟩ ∧
    ∀ start time,
      atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
        start time = .inr ⟨store, .running locals (program ++ rest), frames⟩ →
      atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
        start (time + fields.length) = .inr ⟨store, .running
          {locals with values := (fields.map fun word => Wasm.Value.i32 (UInt32.ofNat word.value)).reverse ++ locals.values}
          rest, frames⟩ := by
  induction loaded generalizing store locals rest frames with
  | nil =>
      refine ⟨.refl _, ?_⟩
      intro start time reached
      simpa using reached
  | @cons instruction word program fields head tail ih =>
      let nextLocals : Wasm.Locals :=
        {locals with values := .i32 (UInt32.ofNat word.value) :: locals.values}
      let before : StructuredWasmState σ := ⟨store, .running locals (instruction :: program ++ rest), frames⟩
      let afterHead : StructuredWasmState σ := ⟨store, .running nextLocals (program ++ rest), frames⟩
      obtain ⟨firstStep, firstExec⟩ := target_word_load_step isAtomic trace terminal classify
        mod env constAtomic getAtomic sameSlots head (program ++ rest) frames
      have nextSlots : nextLocals.params = base.params ∧ nextLocals.locals = base.locals :=
        ⟨sameSlots.1, sameSlots.2⟩
      have tailPathAndTime := ih (store := store) (locals := nextLocals) nextSlots
        (rest := rest) (frames := frames)
      refine ⟨?_, ?_⟩
      · simpa [nextLocals, List.map_cons, List.reverse_cons, List.append_assoc] using
          FinitePath.cons firstStep tailPathAndTime.1
      · intro start time reached
        have reachedHead : atTime
            (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
            start (time + 1) = .inr afterHead := by
          rw [atTime_succ, reached]
          exact firstExec time
        have reachedTail := tailPathAndTime.2 start (time + 1) reachedHead
        have timeEq : time + (word :: fields).length = (time + 1) + fields.length := by
          simp only [List.length_cons]
          omega
        have valuesEq :
            (List.map (fun word => Wasm.Value.i32 (UInt32.ofNat word.value))
                (word :: fields)).reverse ++ locals.values =
              (List.map (fun word => Wasm.Value.i32 (UInt32.ofNat word.value))
                fields).reverse ++ nextLocals.values := by
          simp [nextLocals, List.map_cons, List.reverse_cons, List.append_assoc]
        rw [timeEq, valuesEq]
        exact reachedTail

/-- Execute a compiled `HeapArguments.Loads` segment for arbitrary word32
fields. Each instruction is checked against the source-to-target local map,
then lifted to an exact path and arbitrary-time reachability equation. -/
theorem load_segment {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {locals : FVarId → Option ConcreteValue}
    {fields : List Word32} {code : Array Fir.Wasm.Instruction} {program : Wasm.Program}
    (loads : TraceRel (Loads locals) code (fields.map ConcreteValue.word32).toArray)
    (emitted : FirTalos.instructions source fn labels code.toList = .ok program)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ) (store : Wasm.Store σ)
    (localsTarget : Wasm.Locals)
    (mapping : Word32LocalMap locals (fn.params.toList ++ fn.locals.toList) localsTarget)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    let before : StructuredWasmState σ := ⟨store, .running localsTarget (program ++ rest), frames⟩
    let after : StructuredWasmState σ := ⟨store, .running
      {localsTarget with values := (fields.map fun word => Wasm.Value.i32 (UInt32.ofNat word.value)).reverse ++ localsTarget.values}
      rest, frames⟩
    FinitePath (StructuredWasmStep mod env) code.size before after ∧
      ∀ start time,
        atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
          start time = .inr before →
        atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
          start (time + code.size) = .inr after := by
  have paired := traceRel_loads_forall₂ (by simpa [Array.toArray_toList] using loads)
  obtain ⟨adapted, adaptedOk, targetLoads⟩ := adapt_loaded_program paired mapping
  have sameProgram : program = adapted := Except.ok.inj (emitted.symm.trans adaptedOk)
  subst program
  have result := target_word_loads_path isAtomic trace terminal classify mod env
    constAtomic getAtomic (store := store) (base := localsTarget) (locals := localsTarget)
    (program := adapted) (fields := fields) targetLoads ⟨rfl, rfl⟩ rest frames
  have sameLength : code.size = fields.length := by
    simpa only [List.size_toArray, List.length_map] using loads.1
  simpa [sameLength, FirTalos.instructions] using result

end FirTalos.HostedOperands

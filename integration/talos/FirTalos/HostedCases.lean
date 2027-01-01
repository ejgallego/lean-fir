module

public import FirTalos.HostedContinuation
public import FirTalos.HostedSegments
public import FirTalos.HostedReturn
public import FirTalos.ConcreteCompilerCorrectness
import Fir.LeanIR.CoreBodies

/-!
# Executing the compiler's scalar constructor case chain

This module isolates the first branching case of the hosted simulation. The
compiler emits a nested comparison chain for scalar `UInt8` constructor tags;
the proof below extracts that exact chain from successful compilation and
adaptation, then executes the selected test in the structured target machine.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation

variable {E R : Type} {view : Array ConcreteExternalEvent → Array E}
  {event : E → Fir.Compiler.Contract.Observed → Prop}
  {tables : ClosureTables} {seed m : AddrMap}
  {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {st : Spec.State .bits32} {ctx : Fir.Wasm.Context}
  {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}

private theorem LocalImage.uint8
    {m : AddrMap} {scope : Spec.Scope .bits32}
    {need : FVarId → Prop} {fn : Fir.Wasm.Function} {ls : Wasm.Locals}
    {x : FVarId} {value : UInt8}
    (image : LocalImage m scope need fn ls) (needed : need x)
    (read : scope.get x = .ok (.scalar (.uint8 value))) :
    ∃ index, findFVar? (functionBindings fn) x = some index ∧
      ls.get index = some (.i32 (UInt32.ofNat value.toNat)) := by
  obtain ⟨concrete, locals, related⟩ := image.reads needed read
  cases related with
  | uint8 _ =>
    obtain ⟨index, found, physical⟩ := image.physical locals
    refine ⟨index, found, ?_⟩
    simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt8_value] using physical

/-- Successful compilation and adaptation of a two-alternative scalar case
exposes the exact nested tests and the actual adapted bodies. No emitted target
program is supplied independently. -/
theorem CodeImage.scalarUInt8_twoCase_shape
    {cases : LCNF.Cases .impure}
    {info0 info1 : LCNF.CtorInfo} {body0 body1 : LCNF.Code .impure}
    {scope : Spec.Scope .bits32}
    {value : UInt8}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code scope (.cases cases))
    (alts : cases.alts.toList =
      [.ctorAlt info0 body0, .ctorAlt info1 body1])
    (discriminator : scope.get cases.discr = .ok (.scalar (.uint8 value)))
    (mode : Fir.Wasm.caseDiscriminatorMode ctx cases.discr = .scalarUInt8)
    (fit0 : Fir.Wasm.constructorTagFitsUInt8 info0 = true)
    (fit1 : Fir.Wasm.constructorTagFitsUInt8 info1 = true) :
    ∃ then0 then1 index nested program ls,
      CodeAdapted ctx source fn (none :: labels) body0 then0 ∧
      CodeAdapted ctx source fn (none :: none :: labels) body1 then1 ∧
      findFVar? (functionBindings fn) cases.discr = some index ∧
      before.control = .running ls (program ++ outer) ∧
      ls.values = stack ∧
      ls.get index = some (.i32 (UInt32.ofNat value.toNat)) ∧
      program = [.localGet index, .const (UInt32.ofNat info0.cidx), .eq,
        .iff 0 0 then0 nested] ∧
      nested = [.localGet index, .const (UInt32.ofNat info1.cidx), .eq,
        .iff 0 0 then1 (List.singleton .unreachable)] := by
  rcases current with ⟨_, _, _, ⟨scope', body, compiled, program, ls, m', state,
    compiledOk, adaptedOk, running, values, _, _, _, imageExists⟩⟩
  rw [ctrl] at state
  injection state with scopeEq bodyEq
  subst scope'
  subst body
  have adapted : CodeAdapted ctx source fn labels (.cases cases) program :=
    ⟨compiled, compiledOk, adaptedOk⟩
  rcases FirTalos.Concrete.CodeAdapted.cases_eq adapted with
    ⟨fallback, fallbackCompiled, chain⟩
  rw [alts] at fallbackCompiled chain
  have fallbackEq : fallback = [.unreachable] := by
    simp [Fir.Wasm.compileCaseFallback, Fir.Wasm.compileCaseFallbackWithM,
      Fir.Wasm.isDefaultAlt] at fallbackCompiled
    exact (Except.ok.inj fallbackCompiled).symm
  subst fallback
  rcases FirTalos.Concrete.CaseChainAdapted.scalarUInt8Constructor_eq
      mode fit0 chain with
    ⟨then0, else0, index, adapted0, chain1, found0, programEq0⟩
  have chain1' : CaseChainAdapted ctx source fn (none :: labels)
      cases.discr [.ctorAlt info1 body1] [.unreachable] else0 := by
    simpa only [alts] using chain1
  rcases FirTalos.Concrete.CaseChainAdapted.scalarUInt8Constructor_eq
      mode fit1 chain1' with
    ⟨then1, else1, index1, adapted1, emptyChain, found1, programEq1⟩
  have emptyAdapted : instructions source fn (none :: none :: labels)
      [.unreachable] = .ok else1 :=
    FirTalos.Concrete.CaseChainAdapted.nil_eq emptyChain
  have else1Eq : else1 = [.unreachable] := by
    have adapted' := emptyAdapted
    simp only [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind,
      Pure.pure, Except.pure] at adapted'
    injection adapted' with output
    exact output.symm
  have indexEq : index1 = index := by
    rw [found0] at found1
    exact (Option.some.inj found1).symm
  obtain ⟨slot, slotFound, physical'⟩ :=
    (Classical.choice imageExists).uint8 (x := cases.discr) (by trivial) discriminator
  have slotEq : slot = index := by
    have same : some slot = some index := slotFound.symm.trans found0
    exact Option.some.inj same
  subst slot
  subst index1
  subst else1
  refine ⟨then0, then1, index, else0, program, ls, adapted0, adapted1,
    found0, running, values, physical', ?_, ?_⟩
  · rw [programEq0]
  · exact programEq1

/-- The hosted machine executes one actual scalar constructor test in four
steps: local read, constant, equality, and structured branch. Its state after
the test keeps the original stack and records the chosen body in a real label
frame. -/
theorem scalarUInt8_test_exec {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (eqAtomic : isAtomic .eq = true)
    {store : Wasm.Store σ} {locals : Wasm.Locals}
    {index : Nat} {actual tag : UInt32}
    {thenBody elseBody rest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (found : locals.get index = some (.i32 actual)) :
    atTime (fun n state =>
      targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      ⟨store, .running locals
        ([.localGet index, .const tag, .eq, .iff 0 0 thenBody elseBody] ++ rest), frames⟩ 4 =
    .inr ⟨store, .running locals
      (if actual = tag then thenBody else elseBody),
      .label 0 locals.values rest :: frames⟩ := by
  let s0 : StructuredWasmState σ :=
    ⟨store, .running locals
      ([.localGet index, .const tag, .eq, .iff 0 0 thenBody elseBody] ++ rest), frames⟩
  let s1 : StructuredWasmState σ :=
    ⟨store, .running {locals with values := .i32 actual :: locals.values}
      ([.const tag, .eq, .iff 0 0 thenBody elseBody] ++ rest), frames⟩
  let s2 : StructuredWasmState σ :=
    ⟨store, .running {locals with values := .i32 tag :: .i32 actual :: locals.values}
      ([.eq, .iff 0 0 thenBody elseBody] ++ rest), frames⟩
  let s3 : StructuredWasmState σ :=
    ⟨store, .running {locals with values := .i32 (if actual = tag then 1 else 0) :: locals.values}
      ([.iff 0 0 thenBody elseBody] ++ rest), frames⟩
  have executed0 : Wasm.execOne 1 mod store locals (.localGet index) env =
      .Fallthrough store {locals with values := .i32 actual :: locals.values} := by
    simp only [Wasm.execOne.eq_def, found]
  have executed1 : Wasm.execOne 1 mod store
      {locals with values := .i32 actual :: locals.values} (.const tag) env =
      .Fallthrough store
        {locals with values := .i32 tag :: .i32 actual :: locals.values} := by
    simp [Wasm.execOne.eq_def]
  have executed2 : Wasm.execOne 1 mod store
      {locals with values := .i32 tag :: .i32 actual :: locals.values} .eq env =
      .Fallthrough store
        {locals with values := .i32 (if actual = tag then 1 else 0) :: locals.values} := by
    simp [Wasm.execOne.eq_def]
  have step0 : targetStepWithTerminal isAtomic trace terminal classify mod env 0 s0 = .inr s1 := by
    simp [s0, s1, targetStepWithTerminal, getAtomic index, executed0]
  have step1 : targetStepWithTerminal isAtomic trace terminal classify mod env 1 s1 = .inr s2 := by
    simp [s1, s2, targetStepWithTerminal, constAtomic tag, executed1]
  have step2 : targetStepWithTerminal isAtomic trace terminal classify mod env 2 s2 = .inr s3 := by
    simp [s2, s3, targetStepWithTerminal, eqAtomic, executed2]
  have step3 : targetStepWithTerminal isAtomic trace terminal classify mod env 3 s3 =
      .inr ⟨store, .running locals
        (if actual = tag then thenBody else elseBody),
        .label 0 locals.values rest :: frames⟩ := by
    by_cases hit : actual = tag <;>
      simp [s3, targetStepWithTerminal, hit]
  let machine := fun n state =>
    targetStepWithTerminal isAtomic trace terminal classify mod env n state
  change atTime machine s0 4 = _
  have at1 : atTime machine s0 1 = .inr s1 := by
    rw [show (1 : Nat) = 0 + 1 by omega, atTime_succ, atTime_zero]
    exact step0
  have at2 : atTime machine s0 2 = .inr s2 := by
    rw [show (2 : Nat) = 1 + 1 by omega, atTime_succ, at1]
    exact step1
  have at3 : atTime machine s0 3 = .inr s3 := by
    rw [show (3 : Nat) = 2 + 1 by omega, atTime_succ, at2]
    exact step2
  calc
    atTime machine s0 4 =
        (match atTime machine s0 3 with
        | .inl behavior => .inl behavior
        | .inr state => machine 3 state) := by
          rw [show (4 : Nat) = 3 + 1 by omega, atTime_succ]
          rfl
    _ = .inr ⟨store, .running locals
          (if actual = tag then thenBody else elseBody),
          .label 0 locals.values rest :: frames⟩ := by
            rw [at3]
            exact step3

private theorem atTime_add_of_successes {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {n k : Nat}
    {start middle finish : StructuredWasmState σ}
    (preRun : atTime step start n = .inr middle)
    (suffix : atTime step middle k = .inr finish)
    (stable : ∀ i state next, step i state = .inr next → ∀ j, step j state = .inr next) :
    atTime step start (n + k) = .inr finish := by
  induction k generalizing middle finish with
  | zero =>
    cases suffix
    exact preRun
  | succ k ih =>
    cases prior : atTime step middle k with
    | inl behavior =>
        rw [Nat.add_succ, atTime_succ, prior] at suffix
        cases suffix
    | inr state =>
        have edge : step k state = .inr finish := by
          rw [atTime_succ, prior] at suffix
          exact suffix
        have reached := ih preRun prior
        rw [Nat.add_succ, atTime_succ, reached]
        exact stable k state finish edge (n + k)

/-- The second alternative is reached by the real nested compiler chain after
the first comparison misses; it reuses the same local and enters its adapted
body with both anonymous if labels live on the target frame stack. -/
theorem scalarUInt8_twoCase_second_exec {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (eqAtomic : isAtomic .eq = true)
    {store : Wasm.Store σ} {locals : Wasm.Locals} {index : Nat}
    {actual firstTag secondTag : UInt32}
    {firstBody secondBody fallback outer secondTest : Wasm.Program}
    {frames : List StructuredWasmFrame}
    (found : locals.get index = some (.i32 actual))
    (miss : actual ≠ firstTag) (hit : actual = secondTag)
    (secondShape : secondTest =
      [.localGet index, .const secondTag, .eq, .iff 0 0 secondBody fallback]) :
    atTime (fun n state =>
      targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      ⟨store, .running locals
        ([.localGet index, .const firstTag, .eq,
          .iff 0 0 firstBody secondTest] ++ outer), frames⟩ 8 =
    .inr ⟨store, .running locals secondBody,
      .label 0 locals.values [] :: .label 0 locals.values outer :: frames⟩ := by
  let machine := fun n state =>
    targetStepWithTerminal isAtomic trace terminal classify mod env n state
  let firstFrame := StructuredWasmFrame.label 0 locals.values outer :: frames
  let afterFirst : StructuredWasmState σ :=
    ⟨store, .running locals secondTest, firstFrame⟩
  let afterSecond : StructuredWasmState σ :=
    ⟨store, .running locals secondBody,
      .label 0 locals.values [] :: firstFrame⟩
  have preRun : atTime machine
      ⟨store, .running locals
        ([.localGet index, .const firstTag, .eq,
          .iff 0 0 firstBody secondTest] ++ outer), frames⟩ 4 = .inr afterFirst := by
    simpa [machine, afterFirst, miss, secondShape] using
      scalarUInt8_test_exec isAtomic trace terminal classify mod env getAtomic
        constAtomic eqAtomic (actual := actual) (tag := firstTag)
        (thenBody := firstBody) (elseBody := secondTest) (rest := outer)
        (frames := frames) found
  have suffix : atTime machine afterFirst 4 = .inr afterSecond := by
    simpa [machine, afterFirst, afterSecond, hit, secondShape] using
      scalarUInt8_test_exec isAtomic trace terminal classify mod env getAtomic
        constAtomic eqAtomic (actual := actual) (tag := secondTag)
        (thenBody := secondBody) (elseBody := fallback) (rest := [])
        (frames := firstFrame) found
  have stable : ∀ i state next, machine i state = .inr next → ∀ j,
      machine j state = .inr next := by
    intro i state next edge j
    exact success_at_time edge j
  have combined := atTime_add_of_successes preRun suffix stable
  simpa [machine, afterSecond] using combined

/-- Source semantics selects the first exact tag from the two constructor
alternatives when the scalar discriminator carries that tag. -/
theorem source_scalarUInt8_twoCase_first
    {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32}
    {scope : Spec.Scope .bits32} {cases : LCNF.Cases .impure}
    {info0 info1 : LCNF.CtorInfo} {body0 body1 : LCNF.Code .impure}
    {value : UInt8}
    (ctrl : st.control = .code scope (.cases cases))
    (alts : cases.alts.toList =
      [.ctorAlt info0 body0, .ctorAlt info1 body1])
    (discriminator : scope.get cases.discr = .ok (.scalar (.uint8 value)))
    (selected : value.toNat = info0.cidx)
    (notRef : info0.isRef = false) :
    Spec.step mod policy oracle st =
      .inr {st with control := .code scope body0} := by
  have altsArray : cases.alts =
      #[.ctorAlt info0 body0, .ctorAlt info1 body1] :=
    Array.toList_inj.mp alts
  have runCodeEq : Spec.runCode mod policy st scope (.cases cases) =
      .ok {st with control := .code scope body0} := by
    simp [Spec.runCode, discriminator, Spec.discriminator, altsArray,
      selected, notRef, Spec.need, Spec.ensure, Spec.Value.loc?,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [Spec.step, Spec.advance, ctrl, runCodeEq]

/-- Source semantics selects the second exact tag only when the first tag
differs; with a two-alternative list and no default, every other value fails
the source case and is deliberately outside this branch theorem. -/
theorem source_scalarUInt8_twoCase_second
    {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32}
    {scope : Spec.Scope .bits32} {cases : LCNF.Cases .impure}
    {info0 info1 : LCNF.CtorInfo} {body0 body1 : LCNF.Code .impure}
    {value : UInt8}
    (ctrl : st.control = .code scope (.cases cases))
    (alts : cases.alts.toList =
      [.ctorAlt info0 body0, .ctorAlt info1 body1])
    (discriminator : scope.get cases.discr = .ok (.scalar (.uint8 value)))
    (selected : value.toNat = info1.cidx)
    (different : info0.cidx ≠ info1.cidx)
    (notRef : info1.isRef = false) :
    Spec.step mod policy oracle st =
      .inr {st with control := .code scope body1} := by
  have altsArray : cases.alts =
      #[.ctorAlt info0 body0, .ctorAlt info1 body1] :=
    Array.toList_inj.mp alts
  have tagMismatch : (info0.cidx == info1.cidx) = false := by
    cases tagEq : (info0.cidx == info1.cidx) with
    | false => rfl
    | true => exact (different (beq_iff_eq.mp tagEq)).elim
  have runCodeEq : Spec.runCode mod policy st scope (.cases cases) =
      .ok {st with control := .code scope body1} := by
    simp [Spec.runCode, discriminator, Spec.discriminator, altsArray,
      selected, tagMismatch, notRef, Spec.need, Spec.ensure, Spec.Value.loc?,
      Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [Spec.step, Spec.advance, ctrl, runCodeEq]

private theorem CodeImage.reenter_case_body
    {cases : LCNF.Cases .impure}
    {scope : Spec.Scope .bits32} {body : Spec.Code}
    {branchLabels : LabelContext} {branchProgram : Wasm.Program}
    {branchOuter : Wasm.Program} {branchFrames : List StructuredWasmFrame}
    {next : Spec.State .bits32} {after : StructuredWasmState Host}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code scope (.cases cases))
    (nextEq : next = {st with control := .code scope body})
    (adapted : CodeAdapted ctx source fn branchLabels body branchProgram)
    (sameStore : after.store = before.store)
    (running : after.control = .running
      (match before.control with | .running ls _ => ls | _ => default)
      (branchProgram ++ branchOuter))
    (sameFrames : after.frames = branchFrames)
    (sameValues : (match before.control with | .running ls _ => ls.values | _ => []) = stack) :
    CodeImage mod tables seed ctx source fn branchLabels stack branchOuter branchFrames
      view event next after := by
  rcases current with ⟨trace, world, _, ⟨oldScope, oldBody, _, _, oldLocals, m,
    sourceControl, _, _, beforeRunning, _, seedExt, heap, charge, image⟩⟩
  rw [ctrl] at sourceControl
  injection sourceControl with scopeEq bodyEq
  subst oldScope
  subst oldBody
  rcases adapted with ⟨symbolic, compileBody, emitBody⟩
  rw [beforeRunning] at running sameValues
  subst next
  refine ⟨?_, ?_, sameFrames, scope, body, symbolic, branchProgram, oldLocals, m,
    ?_, compileBody, emitBody, ?_, ?_, seedExt, ?_, ?_, ?_⟩
  · simpa [sameStore] using trace
  · simpa [sameStore] using world
  · rfl
  · simpa using running
  · simpa using sameValues
  · simpa [sameStore] using heap
  · simpa [sameStore] using charge
  · exact image

def caseLocals (state : StructuredWasmState Host) : Wasm.Locals :=
  match state.control with
  | .running locals _ => locals
  | _ => default

private theorem uint32_ofNat_inj_of_lt {a b : Nat}
    (aBound : a < UInt32.size) (bBound : b < UInt32.size)
    (equal : UInt32.ofNat a = UInt32.ofNat b) : a = b := by
  have natEqual := congrArg UInt32.toNat equal
  simpa [UInt32.toNat_ofNat, Nat.mod_eq_of_lt aBound,
    Nat.mod_eq_of_lt bBound] using natEqual

private theorem caseReturnCompiled {x : FVarId} {code : List Fir.Wasm.Instruction}
    (compiled : compileCode ctx (.return x) = .ok code) :
    code = [.localGet x, .ret] := by
  have core := finishCompileResult_eq_ok_iff.mp compiled
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases found : findLocalKind? ctx.localKinds x with
  | none =>
    simp [liftCompileResult, getLocal, Bind.bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, found] at core
    cases core
  | some kind =>
    have read : getLocal ctx x = .ok (.localGet x, kind) := by
      simp only [getLocal, found]
    exact (Except.ok.inj (compiled.symm.trans (compileCode_return read)))

private theorem caseReturnAdapted {x : FVarId} {index : Nat}
    {program : Wasm.Program}
    (emitted : instructions source fn labels [.localGet x, .ret] = .ok program)
    (found : findFVar? (functionBindings fn) x = some index) :
    program = [.localGet index, .ret] := by
  simp only [instructions, instruction_localGet found] at emitted
  simp [instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at emitted
  exact emitted.symm

private theorem caseReturnSource
    (ctrl : st.control = .code sc (.return x)) (kept : KeepsResult sc)
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ value, sc.get x = .ok value ∧ next = {st with control := .ret value} := by
  have run : Spec.advance mod policy oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, returned, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨value, get, returned⟩ := Spec.bind_ok returned
  cases resultType : sc.result with
  | none =>
    rw [resultType] at returned
    cases returned
    exact ⟨value, get, rfl⟩
  | some type =>
    obtain ⟨unmasked, valued⟩ := kept type resultType
    have checked : (type == .erased || type == .void) = false := by
      cases type <;> first | contradiction | rfl
    rw [resultType] at returned
    simp only [Spec.checkedValue, checked, Bool.false_eq_true, ↓reduceIte] at returned
    obtain ⟨_, check, returned⟩ := Spec.bind_ok returned
    obtain ⟨_, _, check⟩ := Spec.bind_ok check
    cases check
    cases returned
    exact ⟨value, get, rfl⟩

/-- The first arm of the compiler's actual two-way UInt8 chain gives a real
simulation segment from the case boundary to the adapted first body. The
source step and both compilation stages are recovered from `current`. -/
theorem CodeImage.scalarUInt8_twoCase_first_segment
    {cases : LCNF.Cases .impure}
    {info0 info1 : LCNF.CtorInfo} {body0 body1 : LCNF.Code .impure}
    {scope : Spec.Scope .bits32} {value : UInt8}
    (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code scope (.cases cases))
    (alts : cases.alts.toList =
      [.ctorAlt info0 body0, .ctorAlt info1 body1])
    (discriminator : scope.get cases.discr = .ok (.scalar (.uint8 value)))
    (mode : Fir.Wasm.caseDiscriminatorMode ctx cases.discr = .scalarUInt8)
    (fit0 : Fir.Wasm.constructorTagFitsUInt8 info0 = true)
    (fit1 : Fir.Wasm.constructorTagFitsUInt8 info1 = true)
    (selected : value.toNat = info0.cidx)
    (notRef : info0.isRef = false)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (targetModule : Wasm.Module) (env : Wasm.HostEnv Host)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (eqAtomic : isAtomic .eq = true)
    (law : TraceStepLaw
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env n state)
      (fun state => trace state.store) (fun state => state.store.host.runtime.world))
    (time : Nat) :
    Spec.step mod policy oracle st =
        .inr {st with control := .code scope body0} ∧
      ∃ after, atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env n state) before 4 = .inr after ∧
      CodeImage mod tables seed ctx source fn (none :: labels) stack []
        (.label 0 (caseLocals before).values outer :: before.frames) view event
        {st with control := .code scope body0} after ∧
      Nonempty (SegmentAdvance (target := structuredTargetTraceMachineWithTerminal
      isAtomic trace (fun s => s.host.runtime.world) terminal classify
      targetModule env law)
      (CodeImage mod tables seed ctx source fn (none :: labels) stack []
        (.label 0 (caseLocals before).values outer :: before.frames) view event)
      {st with control := .code scope body0} time before) := by
  have sourceStep := source_scalarUInt8_twoCase_first
    (mod := mod) (policy := policy) (oracle := oracle) (st := st)
    ctrl alts discriminator selected notRef
  obtain ⟨then0, then1, index, nested, program, ls, adapted0, _, found,
    runShape, values, physical, programEq, nestedEq⟩ :=
    current.scalarUInt8_twoCase_shape ctrl alts discriminator mode fit0 fit1
  have beforeShape : before =
      ⟨before.store, .running ls (program ++ outer), before.frames⟩ := by
    cases before with
    | mk store control saved =>
      simp_all
  have tagEq : UInt32.ofNat value.toNat = UInt32.ofNat info0.cidx := by
    exact congrArg UInt32.ofNat selected
  let machine := fun n state =>
    targetStepWithTerminal isAtomic trace terminal classify targetModule env n state
  let branchFrames := StructuredWasmFrame.label 0 ls.values outer :: before.frames
  let after : StructuredWasmState Host :=
    ⟨before.store, .running ls then0, branchFrames⟩
  have targetRun : atTime machine before 4 = .inr after := by
    rw [beforeShape, programEq]
    simpa [machine, after, branchFrames, tagEq] using
      (scalarUInt8_test_exec isAtomic trace terminal classify targetModule env
        getAtomic constAtomic eqAtomic (actual := UInt32.ofNat value.toNat)
        (tag := UInt32.ofNat info0.cidx) (thenBody := then0) (elseBody := nested)
        (rest := outer) (frames := before.frames) physical)
  have localsEq : caseLocals before = ls := by
    rw [beforeShape]
    rfl
  have runningAfter : after.control = .running (caseLocals before) (then0 ++ []) := by
    rw [localsEq]
    simp [after]
  have sameValues :
      (match before.control with | .running locals _ => locals.values | _ => []) = stack := by
    rw [beforeShape]
    exact values
  have branchImageActual : CodeImage mod tables seed ctx source fn (none :: labels)
      stack [] branchFrames view event {st with control := .code scope body0} after := by
    exact CodeImage.reenter_case_body current ctrl rfl adapted0 rfl
      runningAfter rfl sameValues
  have branchImage : CodeImage mod tables seed ctx source fn (none :: labels) stack []
      (.label 0 (caseLocals before).values outer :: before.frames) view event
      {st with control := .code scope body0} after := by
    simpa [branchFrames, localsEq] using branchImageActual
  exact ⟨sourceStep, ⟨after, targetRun, branchImage,
    ⟨advanceOfTime (world := fun s => s.host.runtime.world) law
      (by omega) targetRun branchImage time⟩⟩⟩

/-- The second arm is also an actual source and target segment. Its first
comparison is proved to miss from the bounded UInt8 tag representation and
the distinct constructor indices; the second comparison then enters the
body compiled under both nested labels. -/
theorem CodeImage.scalarUInt8_twoCase_second_segment
    {cases : LCNF.Cases .impure}
    {info0 info1 : LCNF.CtorInfo} {body0 body1 : LCNF.Code .impure}
    {scope : Spec.Scope .bits32} {value : UInt8}
    (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code scope (.cases cases))
    (alts : cases.alts.toList =
      [.ctorAlt info0 body0, .ctorAlt info1 body1])
    (discriminator : scope.get cases.discr = .ok (.scalar (.uint8 value)))
    (mode : Fir.Wasm.caseDiscriminatorMode ctx cases.discr = .scalarUInt8)
    (fit0 : Fir.Wasm.constructorTagFitsUInt8 info0 = true)
    (fit1 : Fir.Wasm.constructorTagFitsUInt8 info1 = true)
    (selected : value.toNat = info1.cidx)
    (different : info0.cidx ≠ info1.cidx)
    (notRef : info1.isRef = false)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (targetModule : Wasm.Module) (env : Wasm.HostEnv Host)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (eqAtomic : isAtomic .eq = true)
    (law : TraceStepLaw
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env n state)
      (fun state => trace state.store) (fun state => state.store.host.runtime.world))
    (time : Nat) :
    Spec.step mod policy oracle st =
        .inr {st with control := .code scope body1} ∧
      ∃ after, atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env n state) before 8 = .inr after ∧
      CodeImage mod tables seed ctx source fn (none :: none :: labels) stack []
        (.label 0 (caseLocals before).values [] ::
          .label 0 (caseLocals before).values outer :: before.frames) view event
        {st with control := .code scope body1} after ∧
      Nonempty (SegmentAdvance (target := structuredTargetTraceMachineWithTerminal
      isAtomic trace (fun s => s.host.runtime.world) terminal classify
      targetModule env law)
      (CodeImage mod tables seed ctx source fn (none :: none :: labels) stack []
        (.label 0 (caseLocals before).values [] ::
          .label 0 (caseLocals before).values outer :: before.frames) view event)
      {st with control := .code scope body1} time before) := by
  have sourceStep := source_scalarUInt8_twoCase_second
    (mod := mod) (policy := policy) (oracle := oracle) (st := st)
    ctrl alts discriminator selected different notRef
  obtain ⟨then0, then1, index, nested, program, ls, adapted0, adapted1, found,
    runShape, values, physical, programEq, nestedEq⟩ :=
    current.scalarUInt8_twoCase_shape ctrl alts discriminator mode fit0 fit1
  have beforeShape : before =
      ⟨before.store, .running ls (program ++ outer), before.frames⟩ := by
    cases before with
    | mk store control saved =>
      simp_all
  have tagHit : UInt32.ofNat value.toNat = UInt32.ofNat info1.cidx := by
    exact congrArg UInt32.ofNat selected
  have tag0Bound8 : info0.cidx < UInt8.size := by
    exact of_decide_eq_true fit0
  have byteWidthBelowWordWidth : UInt8.size ≤ UInt32.size := by
    decide
  have valueBound32 : value.toNat < UInt32.size := by
    have valueBound8 := value.toNat_lt
    exact Nat.lt_of_lt_of_le valueBound8 byteWidthBelowWordWidth
  have tag0Bound32 : info0.cidx < UInt32.size := by
    exact Nat.lt_of_lt_of_le tag0Bound8 byteWidthBelowWordWidth
  have tagMiss : UInt32.ofNat value.toNat ≠ UInt32.ofNat info0.cidx := by
    intro equality
    have natEquality := uint32_ofNat_inj_of_lt valueBound32 tag0Bound32 equality
    exact different (natEquality.symm.trans selected)
  let machine := fun n state =>
    targetStepWithTerminal isAtomic trace terminal classify targetModule env n state
  let branchFrames := StructuredWasmFrame.label 0 ls.values [] ::
    .label 0 ls.values outer :: before.frames
  let after : StructuredWasmState Host :=
    ⟨before.store, .running ls then1, branchFrames⟩
  have targetRun : atTime machine before 8 = .inr after := by
    rw [beforeShape, programEq]
    simpa [machine, after, branchFrames, tagMiss, tagHit, nestedEq] using
      (scalarUInt8_twoCase_second_exec isAtomic trace terminal classify targetModule env
        getAtomic constAtomic eqAtomic (actual := UInt32.ofNat value.toNat)
        (firstTag := UInt32.ofNat info0.cidx) (secondTag := UInt32.ofNat info1.cidx)
        (firstBody := then0) (secondBody := then1) (fallback := [.unreachable])
        (outer := outer) (secondTest := nested) (frames := before.frames)
        physical tagMiss tagHit nestedEq)
  have localsEq : caseLocals before = ls := by
    rw [beforeShape]
    rfl
  have runningAfter : after.control = .running (caseLocals before) (then1 ++ []) := by
    rw [localsEq]
    simp [after]
  have sameValues :
      (match before.control with | .running locals _ => locals.values | _ => []) = stack := by
    rw [beforeShape]
    exact values
  have branchImageActual : CodeImage mod tables seed ctx source fn
      (none :: none :: labels) stack [] branchFrames view event
      {st with control := .code scope body1} after := by
    exact CodeImage.reenter_case_body current ctrl rfl adapted1 rfl
      runningAfter rfl sameValues
  have branchImage : CodeImage mod tables seed ctx source fn
      (none :: none :: labels) stack []
      (.label 0 (caseLocals before).values [] ::
        .label 0 (caseLocals before).values outer :: before.frames) view event
      {st with control := .code scope body1} after := by
    simpa [branchFrames, localsEq] using branchImageActual
  exact ⟨sourceStep, ⟨after, targetRun, branchImage,
    ⟨advanceOfTime (world := fun s => s.host.runtime.world) law
      (by omega) targetRun branchImage time⟩⟩⟩

/-- A direct scalar return inside one case label still reaches the machine's
list-valued terminal callback. Return unwinds the structured label before
the halted state invokes the callback. -/
theorem target_return_one_case_label {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    {store : Wasm.Store σ} {locals : Wasm.Locals} {index : Nat}
    {value : Wasm.Value} {rest : Wasm.Program}
    {initial : StructuredWasmState σ} {time : Nat}
    (atStart : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      initial time = .inr ⟨store, .running locals [.localGet index, .ret],
        [.label 0 [] rest]⟩)
    (found : locals.get index = some value) (empty : locals.values = []) :
    atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      initial (time + 5) =
      .inl (terminal store [value]) := by
  let machine := fun n state =>
    targetStepWithTerminal isAtomic trace terminal classify mod env n state
  let s1 : StructuredWasmState σ :=
    ⟨store, .running {locals with values := [value]} [.ret], [.label 0 [] rest]⟩
  let s2 : StructuredWasmState σ := ⟨store, .returning [value], [.label 0 [] rest]⟩
  let s3 : StructuredWasmState σ := ⟨store, .returning [value], []⟩
  let s4 : StructuredWasmState σ := ⟨store, .halted [value], []⟩
  have load : Wasm.execOne 1 mod store locals (.localGet index) env =
      .Fallthrough store {locals with values := [value]} := by
    simp only [Wasm.execOne.eq_def, found, empty]
  have step0 : machine 0
      ⟨store, .running locals [.localGet index, .ret], [.label 0 [] rest]⟩ = .inr s1 := by
    simp [machine, s1, targetStepWithTerminal, getAtomic index, load]
  have step1 : machine 1 s1 = .inr s2 := by
    simp [machine, s1, s2, targetStepWithTerminal]
  have step2 : machine 2 s2 = .inr s3 := by
    simp [machine, s2, s3, targetStepWithTerminal]
  have step3 : machine 3 s3 = .inr s4 := by
    simp [machine, s3, s4, targetStepWithTerminal]
  have step4 : machine 4 s4 = .inl (terminal store [value]) := by
    simp [machine, s4, targetStepWithTerminal]
  have at1 : atTime machine initial (time + 1) = .inr s1 := by
    rw [atTime_succ, atStart]
    exact success_at_time step0 time
  have at2 : atTime machine initial (time + 2) = .inr s2 := by
    rw [show time + 2 = (time + 1) + 1 by omega, atTime_succ, at1]
    exact success_at_time step1 (time + 1)
  have at3 : atTime machine initial (time + 3) = .inr s3 := by
    rw [show time + 3 = (time + 2) + 1 by omega, atTime_succ, at2]
    exact success_at_time step2 (time + 2)
  have at4 : atTime machine initial (time + 4) = .inr s4 := by
    rw [show time + 4 = (time + 3) + 1 by omega, atTime_succ, at3]
    exact success_at_time step3 (time + 3)
  rw [show time + 5 = (time + 4) + 1 by omega, atTime_succ, at4]
  exact step4

/-- The same direct return unwinds the two nested labels emitted for the
second arm of the compiler's two-alternative comparison chain. -/
theorem target_return_two_case_labels {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    {store : Wasm.Store σ} {locals : Wasm.Locals} {index : Nat}
    {value : Wasm.Value} {innerRest outerRest : Wasm.Program}
    {initial : StructuredWasmState σ} {time : Nat}
    (atStart : atTime
      (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      initial time = .inr ⟨store, .running locals [.localGet index, .ret],
        [.label 0 [] innerRest, .label 0 [] outerRest]⟩)
    (found : locals.get index = some value) (empty : locals.values = []) :
    atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify mod env n state)
      initial (time + 6) =
      .inl (terminal store [value]) := by
  let machine := fun n state =>
    targetStepWithTerminal isAtomic trace terminal classify mod env n state
  let s1 : StructuredWasmState σ :=
    ⟨store, .running {locals with values := [value]} [.ret],
      [.label 0 [] innerRest, .label 0 [] outerRest]⟩
  let s2 : StructuredWasmState σ :=
    ⟨store, .returning [value], [.label 0 [] innerRest, .label 0 [] outerRest]⟩
  let s3 : StructuredWasmState σ :=
    ⟨store, .returning [value], [.label 0 [] outerRest]⟩
  let s4 : StructuredWasmState σ := ⟨store, .returning [value], []⟩
  let s5 : StructuredWasmState σ := ⟨store, .halted [value], []⟩
  have load : Wasm.execOne 1 mod store locals (.localGet index) env =
      .Fallthrough store {locals with values := [value]} := by
    simp only [Wasm.execOne.eq_def, found, empty]
  have step0 : machine 0
      ⟨store, .running locals [.localGet index, .ret],
        [.label 0 [] innerRest, .label 0 [] outerRest]⟩ = .inr s1 := by
    simp [machine, s1, targetStepWithTerminal, getAtomic index, load]
  have step1 : machine 1 s1 = .inr s2 := by
    simp [machine, s1, s2, targetStepWithTerminal]
  have step2 : machine 2 s2 = .inr s3 := by
    simp [machine, s2, s3, targetStepWithTerminal]
  have step3 : machine 3 s3 = .inr s4 := by
    simp [machine, s3, s4, targetStepWithTerminal]
  have step4 : machine 4 s4 = .inr s5 := by
    simp [machine, s4, s5, targetStepWithTerminal]
  have step5 : machine 5 s5 = .inl (terminal store [value]) := by
    simp [machine, s5, targetStepWithTerminal]
  have at1 : atTime machine initial (time + 1) = .inr s1 := by
    rw [atTime_succ, atStart]
    exact success_at_time step0 time
  have at2 : atTime machine initial (time + 2) = .inr s2 := by
    rw [show time + 2 = (time + 1) + 1 by omega, atTime_succ, at1]
    exact success_at_time step1 (time + 1)
  have at3 : atTime machine initial (time + 3) = .inr s3 := by
    rw [show time + 3 = (time + 2) + 1 by omega, atTime_succ, at2]
    exact success_at_time step2 (time + 2)
  have at4 : atTime machine initial (time + 4) = .inr s4 := by
    rw [show time + 4 = (time + 3) + 1 by omega, atTime_succ, at3]
    exact success_at_time step3 (time + 3)
  have at5 : atTime machine initial (time + 5) = .inr s5 := by
    rw [show time + 5 = (time + 4) + 1 by omega, atTime_succ, at4]
    exact success_at_time step4 (time + 4)
  rw [show time + 6 = (time + 5) + 1 by omega, atTime_succ, at5]
  exact step5

/-- In either selected branch, a source return supplies the same scalar or
numeric Wasm value through the actual adapted return code and `LocalImage`.
The enclosing branch labels remain available to the target return theorem. -/
theorem CodeImage.case_branch_return_value
    {branchLabels : LabelContext} {branchFrames : List StructuredWasmFrame}
    {x : FVarId}
    (current : CodeImage mod tables seed ctx source fn branchLabels [] [] branchFrames
      view event st before)
    (ctrl : st.control = .code sc (.return x))
    (kept : KeepsResult sc)
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ (v : Spec.Value .bits32) (c : ConcreteValue) (m : AddrMap)
      (index : Nat) (locals : Wasm.Locals),
      next = {st with control := .ret v} ∧
      seed.Extends m ∧
      HeapRel tables st.rt.heap before.store.host.runtime.heap m ∧
      SpecValueRel m c v ∧
      before.control = .running locals [.localGet index, .ret] ∧
      before.frames = branchFrames ∧
      locals.values = [] ∧
      locals.get index = some (physicalOfLane c.toLaneValue) := by
  obtain ⟨v, sourceGet, sourceNext⟩ := caseReturnSource ctrl kept step
  rcases current with ⟨_, _, saved, ⟨oldScope, oldBody, _, program, ls, m,
    state, compiled, emitted, running, empty, ext, heap, _, ⟨image⟩⟩⟩
  rw [ctrl] at state
  cases state
  obtain ⟨c, found, related⟩ := image.reads trivial sourceGet
  obtain ⟨index, slot, physical⟩ := image.physical found
  rw [caseReturnCompiled compiled] at emitted
  rw [caseReturnAdapted emitted slot] at running
  refine ⟨v, c, m, index, ls, sourceNext, ext, heap, related, ?_, ?_, empty, physical⟩
  · simpa using running
  · exact saved

/-- A compiled direct-return first arm now reaches the exact terminal
callback after unwinding its emitted case label, with the returned value
related by the real source local image. -/
theorem CodeImage.case_branch_return_one_label
    {branchLabels : LabelContext} {rest : Wasm.Program} {x : FVarId}
    (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (current : CodeImage mod tables seed ctx source fn branchLabels [] []
      [.label 0 [] rest] view event st before)
    (ctrl : st.control = .code sc (.return x))
    (kept : KeepsResult sc)
    (step : Spec.step mod policy oracle st = .inr next)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (targetModule : Wasm.Module) (env : Wasm.HostEnv Host)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    {initial : StructuredWasmState Host} {time : Nat}
    (targetAt : atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify
      targetModule env n state) initial time = .inr before) :
    ∃ (v : Spec.Value .bits32) (c : ConcreteValue) (m : AddrMap),
      next = {st with control := .ret v} ∧
      seed.Extends m ∧
      HeapRel tables st.rt.heap before.store.host.runtime.heap m ∧
      SpecValueRel m c v ∧
      atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env n state) initial (time + 5) =
        .inl (terminal before.store [physicalOfLane c.toLaneValue]) := by
  obtain ⟨v, c, m, index, locals, sourceNext, ext, heap, related,
    run, frames, empty, found⟩ := current.case_branch_return_value ctrl kept step
  have beforeShape : before =
      ⟨before.store, .running locals [.localGet index, .ret], [.label 0 [] rest]⟩ := by
    cases before with
    | mk store control saved =>
      simp_all
  have atStart : atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify
      targetModule env n state) initial time =
      .inr ⟨before.store, .running locals [.localGet index, .ret],
        [.label 0 [] rest]⟩ := by
    rw [targetAt, beforeShape]
  refine ⟨v, c, m, sourceNext, ext, heap, related, ?_⟩
  exact target_return_one_case_label isAtomic trace terminal classify
    targetModule env getAtomic atStart found empty

/-- A compiled direct-return second arm reaches the exact terminal callback
after unwinding both labels emitted by the nested comparison chain. -/
theorem CodeImage.case_branch_return_two_labels
    {branchLabels : LabelContext} {innerRest outerRest : Wasm.Program} {x : FVarId}
    (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (current : CodeImage mod tables seed ctx source fn branchLabels [] []
      [.label 0 [] innerRest, .label 0 [] outerRest] view event st before)
    (ctrl : st.control = .code sc (.return x))
    (kept : KeepsResult sc)
    (step : Spec.step mod policy oracle st = .inr next)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (targetModule : Wasm.Module) (env : Wasm.HostEnv Host)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    {initial : StructuredWasmState Host} {time : Nat}
    (targetAt : atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify
      targetModule env n state) initial time = .inr before) :
    ∃ (v : Spec.Value .bits32) (c : ConcreteValue) (m : AddrMap),
      next = {st with control := .ret v} ∧
      seed.Extends m ∧
      HeapRel tables st.rt.heap before.store.host.runtime.heap m ∧
      SpecValueRel m c v ∧
      atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env n state) initial (time + 6) =
        .inl (terminal before.store [physicalOfLane c.toLaneValue]) := by
  obtain ⟨v, c, m, index, locals, sourceNext, ext, heap, related,
    run, frames, empty, found⟩ := current.case_branch_return_value ctrl kept step
  have beforeShape : before =
      ⟨before.store, .running locals [.localGet index, .ret],
        [.label 0 [] innerRest, .label 0 [] outerRest]⟩ := by
    cases before with
    | mk store control saved =>
      simp_all
  have atStart : atTime (fun n state => targetStepWithTerminal isAtomic trace terminal classify
      targetModule env n state) initial time =
      .inr ⟨before.store, .running locals [.localGet index, .ret],
        [.label 0 [] innerRest, .label 0 [] outerRest]⟩ := by
    rw [targetAt, beforeShape]
  refine ⟨v, c, m, sourceNext, ext, heap, related, ?_⟩
  exact target_return_two_case_labels isAtomic trace terminal classify
    targetModule env getAtomic atStart found empty

/-- Compose the first compiler case test with a direct source return arm.
From any reached case boundary and matching target state, the source takes
the case step and return step, while the actual target reaches its terminal
callback after the test and label unwind. -/
theorem CodeImage.scalarUInt8_twoCase_first_directReturn
    {cases : LCNF.Cases .impure}
    {info0 info1 : LCNF.CtorInfo} {body0 body1 : LCNF.Code .impure}
    {scope : Spec.Scope .bits32} {value : UInt8} {x : FVarId}
    {start : Spec.State .bits32} {n time : Nat}
    (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (current : CodeImage mod tables seed ctx source fn [] [] outer [] view event st before)
    (sourceAt : Spec.atTime mod policy oracle start n = .inr st)
    (root : st.frames = [])
    (ctrl : st.control = .code scope (.cases cases))
    (alts : cases.alts.toList =
      [.ctorAlt info0 body0, .ctorAlt info1 body1])
    (discriminator : scope.get cases.discr = .ok (.scalar (.uint8 value)))
    (mode : Fir.Wasm.caseDiscriminatorMode ctx cases.discr = .scalarUInt8)
    (fit0 : Fir.Wasm.constructorTagFitsUInt8 info0 = true)
    (fit1 : Fir.Wasm.constructorTagFitsUInt8 info1 = true)
    (selected : value.toNat = info0.cidx)
    (notRef : info0.isRef = false)
    (body0Return : body0 = .return x)
    (kept : KeepsResult scope)
    (returnStep : Spec.step mod policy oracle
      {st with control := .code scope body0} = .inr next)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (targetModule : Wasm.Module) (env : Wasm.HostEnv Host)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (eqAtomic : isAtomic .eq = true)
    (law : TraceStepLaw
      (fun k state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env k state)
      (fun state => trace state.store) (fun state => state.store.host.runtime.world))
    (initial : StructuredWasmState Host)
    (targetAt : atTime (fun k state => targetStepWithTerminal isAtomic trace terminal classify
      targetModule env k state) initial time = .inr before) :
    ∃ (after : StructuredWasmState Host) (v : Spec.Value .bits32)
      (c : ConcreteValue) (m : AddrMap),
      Spec.atTime mod policy oracle start (n + 2) = .inr ⟨.ret v, [], st.rt⟩ ∧
      seed.Extends m ∧
      HeapRel tables st.rt.heap after.store.host.runtime.heap m ∧
      SpecValueRel m c v ∧
      atTime (fun k state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env k state) initial (time + 9) =
        .inl (terminal after.store [physicalOfLane c.toLaneValue]) := by
  obtain ⟨caseStep, after, localTarget, branchImage, _segment⟩ :=
    current.scalarUInt8_twoCase_first_segment policy oracle ctrl alts discriminator mode
      fit0 fit1 selected notRef isAtomic trace terminal classify targetModule env
      getAtomic constAtomic eqAtomic law time
  obtain ⟨_, _, _, _, _, _, _, _, _, runShape, values, _, _, _⟩ :=
    current.scalarUInt8_twoCase_shape ctrl alts discriminator mode fit0 fit1
  have localEmpty : (caseLocals before).values = [] := by
    unfold caseLocals
    rw [runShape]
    simpa using values
  have branchFrames : before.frames = [] := current.saved
  have branchImage' : CodeImage mod tables seed ctx source fn [none] [] []
      [.label 0 [] outer] view event {st with control := .code scope body0} after := by
    simpa [localEmpty, branchFrames] using branchImage
  let machine := fun k state =>
    targetStepWithTerminal isAtomic trace terminal classify targetModule env k state
  have stable : ∀ i state next, machine i state = .inr next → ∀ j,
      machine j state = .inr next := by
    intro i state next edge j
    exact success_at_time edge j
  have afterAt : atTime machine initial (time + 4) = .inr after := by
    exact atTime_add_of_successes targetAt localTarget stable
  have branchCtrl : ({st with control := .code scope body0}).control =
      .code scope (.return x) := by
    simp [body0Return]
  obtain ⟨v, c, m, nextEq, ext, heap, related, targetFinal⟩ :=
    branchImage'.case_branch_return_one_label (policy := policy) (oracle := oracle)
      branchCtrl kept returnStep isAtomic trace terminal classify targetModule env getAtomic
      (initial := initial) (time := time + 4) afterAt
  have caseReached : Spec.atTime mod policy oracle start (n + 1) =
      .inr {st with control := .code scope body0} := by
    rw [show n + 1 = n + 1 by rfl, Spec.atTime, sourceAt]
    exact caseStep
  have finalReached : Spec.atTime mod policy oracle start (n + 2) =
      .inr ⟨.ret v, [], st.rt⟩ := by
    rw [show n + 2 = (n + 1) + 1 by omega, Spec.atTime, caseReached]
    change Spec.step mod policy oracle {st with control := .code scope body0} =
      .inr ⟨.ret v, [], st.rt⟩
    rw [returnStep, nextEq]
    simp [root]
  refine ⟨after, v, c, m, finalReached, ext, ?_, related, ?_⟩
  · simpa using heap
  · simpa [Nat.add_assoc] using targetFinal

/-- Compose the nested second compiler test with a direct source return arm.
The result includes the source's two actual steps and the target terminal
after both structured labels unwind. -/
theorem CodeImage.scalarUInt8_twoCase_second_directReturn
    {cases : LCNF.Cases .impure}
    {info0 info1 : LCNF.CtorInfo} {body0 body1 : LCNF.Code .impure}
    {scope : Spec.Scope .bits32} {value : UInt8} {x : FVarId}
    {start : Spec.State .bits32} {n time : Nat}
    (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (current : CodeImage mod tables seed ctx source fn [] [] outer [] view event st before)
    (sourceAt : Spec.atTime mod policy oracle start n = .inr st)
    (root : st.frames = [])
    (ctrl : st.control = .code scope (.cases cases))
    (alts : cases.alts.toList =
      [.ctorAlt info0 body0, .ctorAlt info1 body1])
    (discriminator : scope.get cases.discr = .ok (.scalar (.uint8 value)))
    (mode : Fir.Wasm.caseDiscriminatorMode ctx cases.discr = .scalarUInt8)
    (fit0 : Fir.Wasm.constructorTagFitsUInt8 info0 = true)
    (fit1 : Fir.Wasm.constructorTagFitsUInt8 info1 = true)
    (selected : value.toNat = info1.cidx)
    (different : info0.cidx ≠ info1.cidx)
    (notRef : info1.isRef = false)
    (body1Return : body1 = .return x)
    (kept : KeepsResult scope)
    (returnStep : Spec.step mod policy oracle
      {st with control := .code scope body1} = .inr next)
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (targetModule : Wasm.Module) (env : Wasm.HostEnv Host)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (eqAtomic : isAtomic .eq = true)
    (law : TraceStepLaw
      (fun k state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env k state)
      (fun state => trace state.store) (fun state => state.store.host.runtime.world))
    (initial : StructuredWasmState Host)
    (targetAt : atTime (fun k state => targetStepWithTerminal isAtomic trace terminal classify
      targetModule env k state) initial time = .inr before) :
    ∃ (after : StructuredWasmState Host) (v : Spec.Value .bits32)
      (c : ConcreteValue) (m : AddrMap),
      Spec.atTime mod policy oracle start (n + 2) = .inr ⟨.ret v, [], st.rt⟩ ∧
      seed.Extends m ∧
      HeapRel tables st.rt.heap after.store.host.runtime.heap m ∧
      SpecValueRel m c v ∧
      atTime (fun k state => targetStepWithTerminal isAtomic trace terminal classify
        targetModule env k state) initial (time + 14) =
        .inl (terminal after.store [physicalOfLane c.toLaneValue]) := by
  obtain ⟨caseStep, after, localTarget, branchImage, _segment⟩ :=
    current.scalarUInt8_twoCase_second_segment policy oracle ctrl alts discriminator mode
      fit0 fit1 selected different notRef isAtomic trace terminal classify targetModule env
      getAtomic constAtomic eqAtomic law time
  obtain ⟨_, _, _, _, _, _, _, _, _, runShape, values, _, _, _⟩ :=
    current.scalarUInt8_twoCase_shape ctrl alts discriminator mode fit0 fit1
  have localEmpty : (caseLocals before).values = [] := by
    unfold caseLocals
    rw [runShape]
    simpa using values
  have branchFrames : before.frames = [] := current.saved
  have branchImage' : CodeImage mod tables seed ctx source fn [none, none] [] []
      [.label 0 [] [], .label 0 [] outer] view event
      {st with control := .code scope body1} after := by
    simpa [localEmpty, branchFrames] using branchImage
  let machine := fun k state =>
    targetStepWithTerminal isAtomic trace terminal classify targetModule env k state
  have stable : ∀ i state next, machine i state = .inr next → ∀ j,
      machine j state = .inr next := by
    intro i state next edge j
    exact success_at_time edge j
  have afterAt : atTime machine initial (time + 8) = .inr after := by
    exact atTime_add_of_successes targetAt localTarget stable
  have branchCtrl : ({st with control := .code scope body1}).control =
      .code scope (.return x) := by
    simp [body1Return]
  obtain ⟨v, c, m, nextEq, ext, heap, related, targetFinal⟩ :=
    branchImage'.case_branch_return_two_labels (policy := policy) (oracle := oracle)
      branchCtrl kept returnStep isAtomic trace terminal classify targetModule env getAtomic
      (initial := initial) (time := time + 8) afterAt
  have caseReached : Spec.atTime mod policy oracle start (n + 1) =
      .inr {st with control := .code scope body1} := by
    rw [show n + 1 = n + 1 by rfl, Spec.atTime, sourceAt]
    exact caseStep
  have finalReached : Spec.atTime mod policy oracle start (n + 2) =
      .inr ⟨.ret v, [], st.rt⟩ := by
    rw [show n + 2 = (n + 1) + 1 by omega, Spec.atTime, caseReached]
    change Spec.step mod policy oracle {st with control := .code scope body1} =
      .inr ⟨.ret v, [], st.rt⟩
    rw [returnStep, nextEq]
    simp [root]
  refine ⟨after, v, c, m, finalReached, ext, ?_, related, ?_⟩
  · simpa using heap
  · simpa [Nat.add_assoc] using targetFinal

end FirTalos.HostedSteps

module

public import FirTalos.HostedReadContract
public import FirTalos.HostedCases
import Fir.LeanIR.CoreBodies

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
  {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {src : Fir.Wasm.Module}
  {d : LCNF.LetDecl .impure} {tail body : Spec.Code}
  {code : List Fir.Wasm.Instruction} {n count : Nat} {spell : Name → String}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome} {time : Nat}
  {store : Wasm.Store Host} {initial : StructuredWasmState Host}
  {ls : Wasm.Locals} {program outer : Wasm.Program} {am : AddrMap}
  {tables : ClosureTables} {ty : ImpureType}

variable {cs : LCNF.Cases .impure} {info : LCNF.CtorInfo} {x y : FVarId}
  {t : ScalarType} {entries : Array Name} {decl : Spec.Decl}
  {p : LCNF.Param .impure} {ps : List (LCNF.Param .impure)}
  {value : UInt8} {init : TargetInit}

private theorem return_compiled
    (ok : compileCode ctx (.return x) = .ok code) :
    code = [.localGet x, .ret] := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases found : findLocalKind? ctx.localKinds x with
  | none =>
    simp [liftCompileResult, getLocal, Bind.bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, found] at core
    cases core
  | some kind =>
    have read : getLocal ctx x = .ok (.localGet x, kind) := by simp only [getLocal, found]
    exact (Except.ok.inj (ok.symm.trans (compileCode_return read)))

private theorem return_adapted
    (ok : instructions src fn labels [.localGet x, .ret] = .ok program)
    (found : findFVar? (functionBindings fn) x = some count) :
    program = [.localGet count, .ret] := by
  simp only [instructions, instruction_localGet found] at ok
  simp [instruction, bind, Except.bind, pure, Except.pure] at ok
  exact ok.symm

private theorem return_source
    (ctrl : st.control = .code sc (.return x)) (kept : KeepsResult sc)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    ∃ v, sc.get x = .ok v ∧ next = {st with control := .ret v} := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, ret, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨v, get, ret⟩ := Spec.bind_ok ret
  cases resultType : sc.result with
  | none =>
    rw [resultType] at ret
    cases ret
    exact ⟨v, get, rfl⟩
  | some result =>
    obtain ⟨unmasked, valued⟩ := kept result resultType
    have checked : (result == .erased || result == .void) = false := by
      cases result <;> first | contradiction | rfl
    rw [resultType] at ret
    simp only [Spec.checkedValue, checked, Bool.false_eq_true, ↓reduceIte] at ret
    obtain ⟨_, check, ret⟩ := Spec.bind_ok ret
    obtain ⟨_, _, check⟩ := Spec.bind_ok check
    cases check
    cases ret
    exact ⟨v, get, rfl⟩

private theorem uint32_ofNat_inj_of_lt {a b : Nat}
    (aBound : a < UInt32.size) (bBound : b < UInt32.size)
    (equal : UInt32.ofNat a = UInt32.ofNat b) : a = b := by
  have natEqual := congrArg UInt32.toNat equal
  simpa [UInt32.toNat_ofNat, Nat.mod_eq_of_lt aBound,
    Nat.mod_eq_of_lt bBound] using natEqual

private theorem atTime_add_of_successes {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {n k : Nat} {start middle finish : StructuredWasmState σ}
    (preRun : atTime step start n = .inr middle)
    (suffix : atTime step middle k = .inr finish)
    (stable : ∀ i state next, step i state = .inr next → ∀ j,
      step j state = .inr next) :
    atTime step start (n + k) = .inr finish := by
  induction k generalizing middle finish with
  | zero => cases suffix; exact preRun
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

private theorem LocalImage.uint8
    {m : AddrMap} {scope : Spec.Scope .bits32}
    {need : FVarId → Prop} {function : Fir.Wasm.Function} {locals : Wasm.Locals}
    {id : FVarId} {v : UInt8}
    (image : LocalImage m scope need function locals) (needed : need id)
    (read : scope.get id = .ok (.scalar (.uint8 v))) :
    ∃ index, findFVar? (functionBindings function) id = some index ∧
      locals.get index = some (.i32 (UInt32.ofNat v.toNat)) := by
  obtain ⟨concrete, bindings, related⟩ := image.reads needed read
  cases related with
  | uint8 _ =>
    obtain ⟨index, found, physical⟩ := image.physical bindings
    refine ⟨index, found, ?_⟩
    simpa [ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt8_value] using physical

/-- Execute the compiler's one-test UInt8 case with its real default arm.
The source selects the constructor arm on a tag hit and the default arm on
every miss; both adapted direct returns unwind the same actual case label. -/
theorem caseDefault_run
    (alts : cs.alts.toList = [.ctorAlt info (.return x), .default (.return y)])
    (fit : constructorTagFitsUInt8 info = true) (tag : info.isRef = false)
    (mode : caseDiscriminatorMode ctx cs.discr = .scalarUInt8)
    (discr : sc.get cs.discr = .ok (.scalar (.uint8 value)))
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.cases cs),[],input.rt⟩)
    (result : sc.result = some (.scalar t))
    (compiled : compileCode ctx (.cases cs) = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (empty : ls.values = [])
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v c, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 2) = .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 9) =
        .inl (.terminates store.host.runtime.trace store.host.runtime.world
          ⟨⟨store.host.runtime.heap,cache store⟩,c⟩) := by
  have altsArray : cs.alts = #[.ctorAlt info (.return x), .default (.return y)] :=
    Array.toList_inj.mp alts
  have adapted : CodeAdapted ctx src fn [] (.cases cs) program :=
    ⟨code, compiled, emitted⟩
  obtain ⟨fallback, fallbackCompiled, chain⟩ := CodeAdapted.cases_eq adapted
  have chainAlts : CaseChainAdapted ctx src fn [] cs.discr
      [.ctorAlt info (.return x), .default (.return y)] fallback program := by
    simpa only [alts] using chain
  obtain ⟨thenTarget, elseTarget, discrIndex, thenAdapted, restChain, discrFound, programEq⟩ :=
    CaseChainAdapted.scalarUInt8Constructor_eq mode fit chainAlts
  have defaultChain : CaseChainAdapted ctx src fn [none] cs.discr
      [.default (.return y)] fallback elseTarget := by
    simpa only [alts] using restChain
  have emptyChain := CaseChainAdapted.default_eq defaultChain
  have defaultAdapted : instructions src fn [none] fallback = .ok elseTarget :=
    CaseChainAdapted.nil_eq emptyChain
  have fallbackReturn : compileCode ctx (.return y) = .ok fallback := by
    simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, alts] using fallbackCompiled
  have defaultInstructions : fallback = [.localGet y, .ret] := return_compiled fallbackReturn
  have defaultRun : instructions src fn [none] [.localGet y, .ret] = .ok elseTarget := by
    rw [← defaultInstructions]
    exact defaultAdapted
  obtain ⟨discrLocal, discrPhysical⟩ := image.uint8 (id := cs.discr) trivial discr
  have discrIndexEq : discrLocal = discrIndex := by
    have same : some discrLocal = some discrIndex := discrPhysical.1.symm.trans discrFound
    exact Option.some.inj same
  subst discrLocal
  have targetProgram : program =
      [.localGet discrIndex, .const (UInt32.ofNat info.cidx), .eq,
        .iff 0 0 thenTarget elseTarget] := programEq
  let machine := returnMachine cache trap target.wasmModule hosts.env
  have targetAtShape : atTime machine initial time =
      .inr ⟨store, .running ls
        ([.localGet discrIndex, .const (UInt32.ofNat info.cidx), .eq,
          .iff 0 0 thenTarget elseTarget] ++ outer), []⟩ := by
    simpa [machine, targetProgram] using targetAt
  have localTest : atTime machine
      ⟨store, .running ls
        ([.localGet discrIndex, .const (UInt32.ofNat info.cidx), .eq,
          .iff 0 0 thenTarget elseTarget] ++ outer), []⟩ 4 =
      .inr ⟨store, .running ls
        (if UInt32.ofNat value.toNat = UInt32.ofNat info.cidx then thenTarget else elseTarget),
        .label 0 ls.values outer :: []⟩ := by
    simpa [machine, returnMachine, targetStepWithTerminal, hostedAtomic,
      discrPhysical.2] using
      (scalarUInt8_test_exec hostedAtomic (fun s => s.host.runtime.trace)
        (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
        target.wasmModule hosts.env (by intro i; simp [hostedAtomic])
        (by intro v; simp [hostedAtomic]) (by simp [hostedAtomic]) discrPhysical.2)
  have stable : ∀ i state next, machine i state = .inr next → ∀ j,
      machine j state = .inr next := by
    intro i state next edge j
    exact success_at_time edge j
  have globalTest := atTime_add_of_successes targetAtShape localTest stable
  have valueSmall : value.toNat < UInt8.size := UInt8.toNat_lt_size value
  have valueBound : value.toNat < UInt32.size := by
    have sizes : UInt8.size ≤ UInt32.size := by decide
    exact Nat.lt_of_lt_of_le valueSmall sizes
  have tagBound : info.cidx < UInt32.size := by
    have small : info.cidx < UInt8.size := by
      simpa [constructorTagFitsUInt8] using fit
    have sizes : UInt8.size ≤ UInt32.size := by decide
    exact Nat.lt_of_lt_of_le small sizes
  by_cases hit : value.toNat = info.cidx
  · have targetHit : UInt32.ofNat value.toNat = UInt32.ofNat info.cidx := congrArg UInt32.ofNat hit
    have sourceStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code sc (.cases cs), [], input.rt⟩ =
        .inr ⟨.code sc (.return x), [], input.rt⟩ := by
      have runCode : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
          ⟨.code sc (.cases cs), [], input.rt⟩ sc (.cases cs) =
          .ok ⟨.code sc (.return x), [], input.rt⟩ := by
        simp [Spec.runCode, discr, Spec.discriminator, altsArray, hit, tag,
          Spec.need, Spec.ensure, Spec.Value.loc?,
          Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
      simp [Spec.step, Spec.advance, runCode]
    have sourceNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) =
        .inr ⟨.code sc (.return x), [], input.rt⟩ := by
      rw [show n + 1 = n + 1 by rfl, Spec.atTime, sourceAt]
      exact sourceStep
    obtain ⟨kept, ⟨v, returnStep, immediate⟩⟩ :=
      scalar_return evidence sourceNext rfl result
    obtain ⟨returned, sourceGet, stateEq⟩ :=
      return_source (st := ⟨.code sc (.return x), [], input.rt⟩) rfl kept returnStep
    have returnedEq : returned = v := by
      cases stateEq
      rfl
    subst returned
    obtain ⟨c, localBindings, related⟩ := image.reads trivial sourceGet
    obtain ⟨idx, found, physical⟩ := image.physical localBindings
    have thenAdaptedInstructions : instructions src fn [none] [.localGet x, .ret] = .ok thenTarget := by
      rcases thenAdapted with ⟨symbolic, bodyCompiled, bodyEmitted⟩
      have bodyShape : symbolic = [.localGet x, .ret] := return_compiled bodyCompiled
      simpa [bodyShape] using bodyEmitted
    have thenProgram : thenTarget = [.localGet idx, .ret] :=
      return_adapted thenAdaptedInstructions found
    have sourceFinal : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 2) = .inr ⟨.ret v, [], input.rt⟩ := by
      rw [show n + 2 = (n + 1) + 1 by omega, Spec.atTime, sourceNext]
      change Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code sc (.return x), [], input.rt⟩ = _
      rw [returnStep]
    have targetFinal : atTime machine initial (time + 9) =
        .inl (.terminates store.host.runtime.trace store.host.runtime.world
          ⟨⟨store.host.runtime.heap, cache store⟩, c⟩) := by
      have atReturn : atTime machine initial (time + 4) =
          .inr ⟨store, .running ls [.localGet idx, .ret],
            [.label 0 [] outer]⟩ := by
        simpa [machine, thenProgram, targetHit, empty] using globalTest
      simpa [readReturn, returnedLane_physical] using
        (target_return_one_case_label hostedAtomic (fun s => s.host.runtime.trace)
          (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
          target.wasmModule hosts.env (by intro i; simp [hostedAtomic])
          atReturn physical empty)
    refine ⟨v, c, sourceFinal, immediate, ?_, targetFinal⟩
    · exact related
  · have targetMiss : UInt32.ofNat value.toNat ≠ UInt32.ofNat info.cidx := by
      intro equal
      exact hit (uint32_ofNat_inj_of_lt valueBound tagBound equal)
    have tagNe : (info.cidx == value.toNat) = false :=
      beq_eq_false_iff_ne.mpr (fun equal => hit equal.symm)
    have sourceStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code sc (.cases cs), [], input.rt⟩ =
        .inr ⟨.code sc (.return y), [], input.rt⟩ := by
      have runCode : Spec.runCode mod (Spec.stickyRcPolicy .bits32)
          ⟨.code sc (.cases cs), [], input.rt⟩ sc (.cases cs) =
          .ok ⟨.code sc (.return y), [], input.rt⟩ := by
        simp [Spec.runCode, discr, Spec.discriminator, altsArray, tagNe,
          Spec.need,
          Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
      simp [Spec.step, Spec.advance, runCode]
    have sourceNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) =
        .inr ⟨.code sc (.return y), [], input.rt⟩ := by
      rw [show n + 1 = n + 1 by rfl, Spec.atTime, sourceAt]
      exact sourceStep
    obtain ⟨kept, ⟨v, returnStep, immediate⟩⟩ :=
      scalar_return evidence sourceNext rfl result
    obtain ⟨returned, sourceGet, stateEq⟩ :=
      return_source (st := ⟨.code sc (.return y), [], input.rt⟩) rfl kept returnStep
    have returnedEq : returned = v := by
      cases stateEq
      rfl
    subst returned
    obtain ⟨c, localBindings, related⟩ := image.reads trivial sourceGet
    obtain ⟨idx, found, physical⟩ := image.physical localBindings
    have defaultProgram : elseTarget = [.localGet idx, .ret] :=
      return_adapted defaultRun found
    have sourceFinal : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 2) = .inr ⟨.ret v, [], input.rt⟩ := by
      rw [show n + 2 = (n + 1) + 1 by omega, Spec.atTime, sourceNext]
      change Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code sc (.return y), [], input.rt⟩ = _
      rw [returnStep]
    have targetFinal : atTime machine initial (time + 9) =
        .inl (.terminates store.host.runtime.trace store.host.runtime.world
          ⟨⟨store.host.runtime.heap, cache store⟩, c⟩) := by
      have atReturn : atTime machine initial (time + 4) =
          .inr ⟨store, .running ls [.localGet idx, .ret],
            [.label 0 [] outer]⟩ := by
        have miss32 : value.toUInt32 ≠ UInt32.ofNat info.cidx := by
          simpa using targetMiss
        simpa [machine, defaultProgram, miss32, empty] using globalTest
      simpa [readReturn, returnedLane_physical] using
        (target_return_one_case_label hostedAtomic (fun s => s.host.runtime.trace)
          (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
          target.wasmModule hosts.env (by intro i; simp [hostedAtomic])
          atReturn physical empty)
    refine ⟨v, c, sourceFinal, immediate, ?_, targetFinal⟩
    · exact related

end FirTalos.HostedSteps

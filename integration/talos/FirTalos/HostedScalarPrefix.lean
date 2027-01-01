module

public import FirTalos.HostedEntry
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import all FirTalos.HostedConstants
import all Fir.Wasm.Emit.TailCall

/-!
# Scalar literal chains

A scalar literal emits a numeric constant and a local store. Neither
operation uses the heap, the cache, or a host call. Each binding takes
one source step and exactly two target steps at arbitrary absolute times.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)
open private Push Push.step scalar_shape from FirTalos.HostedConstants
open private split_program from FirTalos.HostedContinuation
open private return_source return_adapted execute_return from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals

variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32} {sc : Spec.Scope .bits32}
  {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {src : Fir.Wasm.Module}
  {lit : LCNF.LitValue} {d : LCNF.LetDecl .impure} {tail body : Spec.Code}
  {code : List Fir.Wasm.Instruction} {n count : Nat}

/-- Any number of scalar bindings followed by a return of any in-scope
variable, including an earlier local or a parameter. -/
inductive ScalarBody : Spec.Code → Nat → Prop where
  | done (x) : ScalarBody (.return x) 0
  | bind {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {tail : Spec.Code} {count : Nat}
      (value : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p)
      (rest : ScalarBody tail count) : ScalarBody (.let d tail) (count+1)

theorem ScalarBody.unchanged (chain : ScalarBody body count)
    (compiled : compileCode ctx body = .ok fn.body) :
    (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn := by
  have absent {code : List Fir.Wasm.Instruction}
      (ok : compileCode ctx body = .ok code) :
      containsDirectSelfTailCall fn code = false := by
    clear compiled
    induction chain generalizing code with
    | done x =>
      rw [return_compiled ok]
      rfl
    | @bind d lit _ _ rhs scalar _ ih =>
      obtain ⟨value,rest,result,compiledRest,rfl⟩ := compileCode_let_inv ok
      obtain ⟨k,_,_,rfl⟩ := literal_compiled rhs result
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ => exact ih (code := rest) compiledRest
  simp only [Fir.Wasm.Emit.TailCall.rewriteFunction, absent compiled, Bool.not_false, ↓reduceIte]

private theorem scalar_progress
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (atLet : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let d tail)) (rhs : d.value = .lit lit)
    (scalar : ¬∃ p, RuntimeLiteral lit p) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next := by
  have safe : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st ≠
      .inl (.goesWrong st.rt.trace) := by
    intro stop
    have guard := evidence.preserved.guard _ _ atLet _ stop
    cases guard <;> simp at ctrl
    all_goals obtain ⟨rfl,rfl,rfl⟩ := ctrl
    · rename_i _ _ forms _ _
      simp [rhs] at forms
    · rename_i pap _ _ _
      rw [rhs] at pap; cases pap
  have value : ∃ v, Spec.literal st.rt.heap lit = .ok (st.rt.heap,v) := by
    cases lit with
    | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
    | str s => exact False.elim (scalar ⟨_, .str s⟩)
    | _ => exact ⟨_,rfl⟩
  obtain ⟨v,val⟩ := value
  simp only [Spec.step, Spec.advance, ctrl, Spec.runCode, Spec.evalLet, rhs, val,
    Spec.continueLet, Spec.checkedValue, Spec.ensure, bind, Except.bind, pure, Except.pure] at safe ⊢
  cases ty : ImpureType.ofExpr? d.type with
  | none => simp [ty, Spec.need] at safe
  | some t =>
    simp only [ty, Spec.need] at safe ⊢
    split_ifs at safe ⊢ <;> first | contradiction | exact ⟨_,rfl⟩

variable {art : HostedArtifact} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome}
  {wm : Wasm.Module} {env : Wasm.HostEnv Host} {time : Nat}
  {store : Wasm.Store Host} {initial : StructuredWasmState Host}
  {ls : Wasm.Locals} {program outer : Wasm.Program} {am : AddrMap}
  {ty : ScalarType}

/-- One inline literal step, with the actual emitted suffix and updated
local environment. The next source expression need not be a literal. -/
theorem inline_literal_step
    (rhs : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail),[],input.rt⟩)
    (compiled : compileCode ctx (.let d tail) = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (targetAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v out rest last, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+1) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail,[],input.rt⟩ ∧
      compileCode ctx tail = .ok rest ∧ instructions src fn [] rest = .ok last ∧
      Nonempty (LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap wm env) initial (time+2) =
        .inr ⟨store,.running out (last ++ outer),[]⟩ := by
  obtain ⟨next,step⟩ := scalar_progress evidence sourceAt rfl rhs scalar
  obtain ⟨value,rest,head,compiledRest,rfl⟩ := compileCode_let_inv compiled
  obtain ⟨first,last,part,emittedRest,rfl⟩ := split_program emitted
  obtain ⟨kind,v,rfl,_,valueEq,stepEq⟩ := step_literal rhs rfl step head
  obtain ⟨idx,inst,c,heapEq,val,found,rfl,push⟩ :=
    scalar_shape am scalar valueEq part
  rw [heapEq] at stepEq
  subst next
  have reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n+1) =
      .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail,[],input.rt⟩ := by
    rw [Spec.atTime, sourceAt]
    exact step
  let trace := fun s : Wasm.Store Host => s.host.runtime.trace
  let classify := classifyHeapTrap (viewEvents id) trap
  obtain ⟨_,exec⟩ := Push.step (initial := store) hostedAtomic trace (readReturn cache)
    classify push (fun _ => rfl) (fun _ => rfl) wm env ls (.localSet idx :: (last ++ outer)) []
  obtain ⟨out,update,pars,locals,stack,_,assign⟩ :=
    assign_step hostedAtomic trace (readReturn cache) classify found ls
      (by simpa using image.shape) rfl (physicalOfLane c.toLaneValue) wm env store
      (last ++ outer) []
  have later : atTime (returnMachine cache trap wm env) initial (time+2) =
      .inr ⟨store,.running out (last ++ outer),[]⟩ := by
    rw [atTime_succ, atTime_succ, targetAt]
    simp only [returnMachine, List.cons_append, List.nil_append]
    dsimp only [trace,classify] at exec
    rw [exec]
    exact assign (time+1)
  have updated := image.assign found (.refl _) val update pars locals
  have complete : LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out :=
    { updated with reads := fun _ read => updated.reads (.inr trivial) read }
  exact ⟨v, out, rest, last, reached, compiledRest, emittedRest, ⟨complete⟩, stack, later⟩

/-- Advance both indexed machines through the entire scalar chain,
including the final return and terminal readout. Neither clock starts at
a prescribed index. -/
theorem ScalarBody.run
    (chain : ScalarBody body count)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body,[],input.rt⟩)
    (result : sc.result = some (.scalar ty))
    (compiled : compileCode ctx body = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (empty : ls.values = [])
    (targetAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v c, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + count + 1) =
          .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      atTime (returnMachine cache trap wm env) initial (time + 2 * count + 4) =
        .inl (.terminates store.host.runtime.trace store.host.runtime.world
          ⟨⟨store.host.runtime.heap,cache store⟩,c⟩) := by
  induction chain generalizing n time sc ls code program with
  | done x =>
    obtain ⟨kept,v,step,immediate⟩ := scalar_return evidence sourceAt rfl result
    obtain ⟨value,read,eq⟩ := return_source rfl kept step
    cases eq
    obtain ⟨c,loc,val⟩ := image.reads trivial read
    obtain ⟨i,slot,physical⟩ := image.physical loc
    rw [return_compiled compiled] at emitted
    rw [return_adapted emitted slot] at targetAt
    refine ⟨v,c,?_,immediate,val,?_⟩
    · rw [Nat.add_zero, Spec.atTime, sourceAt]
      exact step
    · simpa only [Nat.mul_zero, Nat.add_zero] using
        execute_return (c := c) targetAt physical empty
  | @bind d lit tail count rhs scalar _ ih =>
    obtain ⟨v,out,rest,last,reached,compiledRest,emittedRest,⟨complete⟩,stack,later⟩ :=
      inline_literal_step rhs scalar evidence sourceAt compiled emitted image targetAt
    rw [show n + (count+1) = n + 1 + count by omega,
      show time + 2 * (count+1) = time + 2 + 2 * count by omega]
    exact ih reached result compiledRest emittedRest complete (stack.trans empty) later

end FirTalos.HostedSteps

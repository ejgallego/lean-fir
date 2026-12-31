module

public import Interpreter.Wasm.Spec.Defs

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.Transport

open Wasm

mutual

/-- Instructions whose execution does not inspect the decoded type tables.
This includes the direct-call fragment of Wasm 1.0 and direct tail calls. -/
def coreInstruction : Wasm.Instruction → Bool
  | .block _ _ body _ _ | .loop _ _ body _ _ => coreProgram body
  | .iff _ _ yes no _ _ => coreProgram yes && coreProgram no
  | .callIndirect .. | .returnCallIndirect .. | .callRef .. | .returnCallRef ..
  | .tryTable .. | .throwI .. | .gc .. | .memOp ..
  | .tableSize .. | .tableGrow .. | .tableInit .. => false
  | _ => true

/-- Check nested blocks, loops and conditionals as well as the outer body. -/
def coreProgram : Program → Bool
  | [] => true
  | i :: rest => coreInstruction i && coreProgram rest

end

/-- The decoder can retain a type index and insert a terminal marker after a
function body that already ends with a return or trap. -/
structure CoreFunctionAgreement (adapted decoded : Wasm.Function) : Prop where
  params : decoded.params = adapted.params
  locals : decoded.locals = adapted.locals
  results : decoded.results = adapted.results
  body : adapted.body = decoded.body ∨
    ∃ pre ending, (ending = .ret ∨ ending = .unreachable) ∧
      adapted.body = pre ++ [ending] ∧ decoded.body = pre ++ [ending, .unreachable]

/-- Execution agreement for an already initialized store. Global values come
from that store. The module supplies imports, memory limits and defined calls. -/
structure CoreModuleAgreement (adapted decoded : Wasm.Module) : Prop where
  imports : adapted.imports = decoded.imports
  memory : adapted.memory = decoded.memory
  extraMemories : adapted.extraMemories = decoded.extraMemories
  length : adapted.funcs.length = decoded.funcs.length
  rows : ∀ (i : Nat) (f : Wasm.Function), adapted.funcs[i]? = some f →
    coreProgram f.body = true ∧
    ∃ g, decoded.funcs[i]? = some g ∧ CoreFunctionAgreement f g

private theorem exec_terminal_suffix {α : Type} (fuel : Nat) (m : Wasm.Module)
    (env : HostEnv α) (pre : Program) (ending : Wasm.Instruction)
    (terminal : ending = .ret ∨ ending = .unreachable)
    (st : Store α) (s : Locals) :
    exec fuel m st s (pre ++ [ending, .unreachable]) env =
      exec fuel m st s (pre ++ [ending]) env := by
  induction pre generalizing st s with
  | nil =>
    rcases terminal with rfl | rfl <;> cases fuel <;>
      simp only [List.nil_append, exec, execOne.eq_def]
  | cons i rest ih =>
    simp only [List.cons_append, exec]
    cases execOne fuel m st s i env <;> first | rfl | apply ih

private theorem run_eq_of_exec_eq {α : Type} {adapted decoded : Wasm.Module}
    (agreement : CoreModuleAgreement adapted decoded) (env : HostEnv α) (fuel : Nat)
    (program : ∀ st s p, coreProgram p = true →
      exec fuel adapted st s p env = exec fuel decoded st s p env)
    (tail : ∀ id st args, runTail fuel adapted id st args env =
      runTail fuel decoded id st args env) (id : Nat) (st : Store α) (args : List Wasm.Value) :
    run fuel adapted id st args env = run fuel decoded id st args env := by
  simp only [run, ← agreement.imports]
  cases adapted.imports[id]? with
  | some imp => rfl
  | none =>
    rcases ha : adapted.funcs[id - adapted.imports.length]? with _ | f
    · have hd : decoded.funcs[id - adapted.imports.length]? = none :=
        List.getElem?_eq_none <| agreement.length ▸ List.getElem?_eq_none_iff.mp ha
      rw [hd]
    · obtain ⟨core, g, hg, row⟩ := agreement.rows _ f ha
      rw [hg]
      simp only [Function.numParams, Function.toLocals, row.params, row.locals, row.results]
      have body := program st (f.toLocals (args.take f.numParams).reverse) f.body core
      simp only [Function.numParams, Function.toLocals] at body
      rw [body]
      have suffix : exec fuel decoded st (f.toLocals (args.take f.numParams).reverse) g.body env =
          exec fuel decoded st (f.toLocals (args.take f.numParams).reverse) f.body env := by
        rcases row.body with same | ⟨pre, ending, terminal, h₁, h₂⟩
        · rw [same]
        · rw [h₁, h₂]
          exact exec_terminal_suffix fuel decoded env pre ending terminal _ _
      simp only [Function.numParams, Function.toLocals] at suffix
      simp only [suffix, tail]

private theorem exec_eq_of_execOne_eq {α : Type} {adapted decoded : Wasm.Module}
    (env : HostEnv α) (fuel : Nat)
    (step : ∀ st s i, coreInstruction i = true →
      execOne fuel adapted st s i env = execOne fuel decoded st s i env)
    (st : Store α) (s : Locals) (p : Program) (h : coreProgram p = true) :
    exec fuel adapted st s p env = exec fuel decoded st s p env := by
  induction p generalizing st s with
  | nil => simp only [exec]
  | cons i rest ih =>
    have ⟨hi, hrest⟩ : coreInstruction i = true ∧ coreProgram rest = true :=
      Bool.and_eq_true_iff.mp h
    simp only [exec, step st s i hi]
    cases execOne fuel decoded st s i env <;> first | rfl | exact ih _ _ hrest

set_option maxHeartbeats 3000000 in
private theorem core_execution_eq {α : Type} {adapted decoded : Wasm.Module}
    (agreement : CoreModuleAgreement adapted decoded) (env : HostEnv α) (fuel : Nat) :
    (∀ st s i, coreInstruction i = true →
      execOne fuel adapted st s i env = execOne fuel decoded st s i env) ∧
    (∀ st s p, coreProgram p = true →
      exec fuel adapted st s p env = exec fuel decoded st s p env) ∧
    (∀ id st args, run fuel adapted id st args env = run fuel decoded id st args env) := by
  induction fuel with
  | zero =>
    have step : ∀ st s i, coreInstruction i = true →
      execOne 0 adapted st s i env = execOne 0 decoded st s i env := by
      intro st s i _
      cases i <;> simp only [execOne.eq_def]
    let program := exec_eq_of_execOne_eq env 0 step
    exact ⟨step, program, run_eq_of_exec_eq agreement env 0 program (by intros; simp only [runTail])⟩
  | succ fuel ih =>
    obtain ⟨ihOne, ihExec, ihRun⟩ := ih
    have step : ∀ st s i, coreInstruction i = true →
      execOne (fuel + 1) adapted st s i env = execOne (fuel + 1) decoded st s i env := by
      intro st s i hi
      have memory64 : adapted.memIs64 = decoded.memIs64 :=
        by simp only [Wasm.Module.memIs64, agreement.memory]
      have cap : st.memoryCap adapted 0 = st.memoryCap decoded 0 := by
        simp only [Store.memoryCap, Module.memoryCap, agreement.memory, agreement.extraMemories]
      cases i with
      | block ps rs body pts rts =>
        simp only [execOne.eq_def, ihExec st s body hi]
      | loop ps rs body pts rts =>
        simp only [execOne_loop_succ, ihExec st s body hi]
        cases exec fuel decoded st s body env with
        | Break n st' s' =>
          cases n with
          | zero => exact ihOne _ _ _ hi
          | succ _ => rfl
        | _ => rfl
      | iff ps rs yes no pts rts =>
        have ⟨hy, hn⟩ : coreProgram yes = true ∧ coreProgram no = true :=
          Bool.and_eq_true_iff.mp hi
        simp only [execOne.eq_def]
        cases s.values with
        | nil => rfl
        | cons v vs =>
          cases v with
          | i32 c =>
            by_cases hc : c = 0 <;>
              simp only [hc, ne_eq, not_true_eq_false, not_false_eq_true,
                ite_true, ite_false, ihExec st _ yes hy, ihExec st _ no hn]
          | _ => rfl
      | call id => simp only [execOne.eq_def, ihRun id st s.values]
      | memorySize => simp only [execOne.eq_def, memory64]
      | memoryGrow => simp only [execOne.eq_def, cap]
      | _ =>
        first
        | contradiction
        | rfl
        | simp only [execOne.eq_def]
    let program := exec_eq_of_execOne_eq env (fuel + 1) step
    exact ⟨step, program, run_eq_of_exec_eq agreement env (fuel + 1) program
      (by intros; simpa only [runTail] using ihRun _ _ _)⟩

/-- Every call has the same result in both modules, for each amount of fuel. -/
theorem run_eq_of_coreModuleAgreement {α : Type} {adapted decoded : Wasm.Module}
    (agreement : CoreModuleAgreement adapted decoded) (env : HostEnv α)
    (fuel entry : Nat) (store : Store α) (args : List Wasm.Value) :
    run fuel adapted entry store args env = run fuel decoded entry store args env :=
  (core_execution_eq agreement env fuel).2.2 entry store args

/-- Direct-call executions preserve the complete final store and result
through type-index annotation and the decoder's dead terminal padding. -/
theorem terminatesWith_of_decodedCoreModule {α : Type}
    {adapted decoded : Wasm.Module} {env : HostEnv α} {entry : Nat}
    {store : Store α} {args : List Wasm.Value} {post : Store α → List Wasm.Value → Prop}
    (agreement : CoreModuleAgreement adapted decoded)
    (execution : TerminatesWith env adapted entry store args post) :
    TerminatesWith env decoded entry store args post := by
  obtain ⟨fuel, runs⟩ := execution
  refine ⟨fuel, fun n hn => ?_⟩
  rw [← run_eq_of_coreModuleAgreement agreement env n entry store args]
  exact runs n hn

end FirTalos.Binary.Transport

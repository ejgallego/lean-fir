module

public import FirTalos.Binary.DecrementHost

/-!
# What the locals of a run hold

`Moved` lists the steps of the hosted machine. `slots_hold` says that a property
of the locals holds in every activation all along a run if it holds of the values
that are written and of the arguments of calls.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Wasm FirTalos.Correctness FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.SilentRuns
open FirTalos.Binary.Endless Fir.Compiler

section Machine

variable {σ : Type} {m : Module} {env : HostEnv σ}

/-- One step of the hosted machine. -/
inductive Moved (m : Module) (env : HostEnv σ) : StructuredWasmState σ → StructuredWasmState σ → Prop
  | flat {st st' : Store σ} {ls ls' : Locals} {i : Instruction} {p : Program} {fr : List StructuredWasmFrame} :
      hostedAtomic i = true → execOne 1 m st ls i env = .Fallthrough st' ls' →
      Moved m env ⟨st, .running ls (i :: p), fr⟩ ⟨st', .running ls' p, fr⟩
  | host {st st' : Store σ} {ls : Locals} {k : Nat} {imp : ImportDecl} {h : HostFn σ} {vs : List Value}
      {p : Program} {fr : List StructuredWasmFrame} : m.imports[k]? = some imp → env.funcs[k]? = some h →
      h.invoke st (ls.values.take imp.params.length).reverse = .Return vs st' →
      Moved m env ⟨st, .running ls (.call k :: p), fr⟩
        ⟨st', .running { ls with values := vs.take imp.results.length ++ ls.values.drop imp.params.length } p, fr⟩
  | enter {st : Store σ} {ls : Locals} {k : Nat} {w : Function} {p : Program} {fr : List StructuredWasmFrame} :
      m.imports[k]? = none → m.funcs[k - m.imports.length]? = some w →
      Moved m env ⟨st, .running ls (.call k :: p), fr⟩
        ⟨st, .running (w.toLocals (ls.values.take w.numParams).reverse) w.body,
          .call w.results.length (ls.values.drop w.numParams) ls p :: fr⟩
  | block {st : Store σ} {ls : Locals} {a r : Nat} {b p : Program} {fr : List StructuredWasmFrame} :
      Moved m env ⟨st, .running ls (.block a r b :: p), fr⟩
        ⟨st, .running ls b, .label r (ls.values.drop a) p :: fr⟩
  | loop {st : Store σ} {ls : Locals} {a r : Nat} {b p : Program} {fr : List StructuredWasmFrame} :
      Moved m env ⟨st, .running ls (.loop a r b :: p), fr⟩
        ⟨st, .running ls b, .loop a r (ls.values.drop a) b p :: fr⟩
  | yes {st : Store σ} {ls : Locals} {a r : Nat} {b c p : Program} {fr : List StructuredWasmFrame} {vs below : List Value} :
      Moved m env ⟨st, .running ls (.iff a r b c :: p), fr⟩
        ⟨st, .running { ls with values := vs } b, .label r below p :: fr⟩
  | no {st : Store σ} {ls : Locals} {a r : Nat} {b c p : Program} {fr : List StructuredWasmFrame} {vs below : List Value} :
      Moved m env ⟨st, .running ls (.iff a r b c :: p), fr⟩
        ⟨st, .running { ls with values := vs } c, .label r below p :: fr⟩
  | br {st : Store σ} {ls : Locals} {l : Nat} {p : Program} {fr : List StructuredWasmFrame} :
      Moved m env ⟨st, .running ls (.br l :: p), fr⟩ ⟨st, .breaking l ls, fr⟩
  | ret {st : Store σ} {ls : Locals} {p : Program} {fr : List StructuredWasmFrame} :
      Moved m env ⟨st, .running ls (.ret :: p), fr⟩ ⟨st, .returning ls.values, fr⟩
  | endTop {st : Store σ} {ls : Locals} : Moved m env ⟨st, .running ls [], []⟩ ⟨st, .halted ls.values, []⟩
  | endLabel {st : Store σ} {ls : Locals} {r : Nat} {below vs : List Value} {p : Program}
      {fr : List StructuredWasmFrame} : Moved m env ⟨st, .running ls [], .label r below p :: fr⟩
        ⟨st, .running { ls with values := vs } p, fr⟩
  | endLoop {st : Store σ} {ls : Locals} {a r : Nat} {below vs : List Value} {b p : Program}
      {fr : List StructuredWasmFrame} : Moved m env ⟨st, .running ls [], .loop a r below b p :: fr⟩
        ⟨st, .running { ls with values := vs } p, fr⟩
  | endCall {st : Store σ} {ls ls' : Locals} {r : Nat} {below vs : List Value} {p : Program}
      {fr : List StructuredWasmFrame} : Moved m env ⟨st, .running ls [], .call r below ls' p :: fr⟩
        ⟨st, .running { ls' with values := vs } p, fr⟩
  | retTop {st : Store σ} {vs : List Value} : Moved m env ⟨st, .returning vs, []⟩ ⟨st, .halted vs, []⟩
  | retLabel {st : Store σ} {r : Nat} {below vs : List Value} {p : Program} {fr : List StructuredWasmFrame} :
      Moved m env ⟨st, .returning vs, .label r below p :: fr⟩ ⟨st, .returning vs, fr⟩
  | retLoop {st : Store σ} {a r : Nat} {below vs : List Value} {b p : Program} {fr : List StructuredWasmFrame} :
      Moved m env ⟨st, .returning vs, .loop a r below b p :: fr⟩ ⟨st, .returning vs, fr⟩
  | retCall {st : Store σ} {ls : Locals} {r : Nat} {below vs vs' : List Value} {p : Program}
      {fr : List StructuredWasmFrame} : Moved m env ⟨st, .returning vs, .call r below ls p :: fr⟩
        ⟨st, .running { ls with values := vs' } p, fr⟩
  | breakLabel {st : Store σ} {ls : Locals} {r : Nat} {below vs : List Value} {p : Program}
      {fr : List StructuredWasmFrame} : Moved m env ⟨st, .breaking 0 ls, .label r below p :: fr⟩
        ⟨st, .running { ls with values := vs } p, fr⟩
  | outLabel {st : Store σ} {ls : Locals} {l r : Nat} {below : List Value} {p : Program}
      {fr : List StructuredWasmFrame} : Moved m env ⟨st, .breaking (l + 1) ls, .label r below p :: fr⟩
        ⟨st, .breaking l ls, fr⟩
  | again {st : Store σ} {ls : Locals} {a r : Nat} {below vs : List Value} {b p : Program}
      {fr : List StructuredWasmFrame} : Moved m env ⟨st, .breaking 0 ls, .loop a r below b p :: fr⟩
        ⟨st, .running { ls with values := vs } b, .loop a r below b p :: fr⟩
  | outLoop {st : Store σ} {ls : Locals} {l a r : Nat} {below : List Value} {b p : Program}
      {fr : List StructuredWasmFrame} : Moved m env ⟨st, .breaking (l + 1) ls, .loop a r below b p :: fr⟩
        ⟨st, .breaking l ls, fr⟩

variable {E Q : Type} {trace : Store σ → Array E}
  {terminal : Store σ → List Value → Behavior E Q ExhaustionWitness}
  {classify : Nat → Store σ → Behavior E Q ExhaustionWitness}

theorem moved {t : Nat} {a b : StructuredWasmState σ}
    (step : targetStepWithTerminal hostedAtomic trace terminal classify m env t a = .inr b) : Moved m env a b := by
  obtain ⟨st, control, fr⟩ := a
  cases control with
  | halted =>
    cases fr <;> simp only [targetStepWithTerminal] at step <;> cases step
  | returning =>
    rcases fr with _ | ⟨_ | _ | _, fr⟩ <;> cases step
    exacts [.retTop, .retLabel, .retLoop, .retCall]
  | breaking l =>
    cases l <;> rcases fr with _ | ⟨_ | _ | _, fr⟩ <;> cases step
    exacts [.breakLabel, .again, .outLabel, .outLoop]
  | running ls p =>
    cases p with
    | nil =>
      rcases fr with _ | ⟨_ | _ | _, fr⟩ <;> cases step
      exacts [.endTop, .endLabel, .endLoop, .endCall]
    | cons i p =>
      by_cases flat : Flat i
      · rw [step_atomic flat] at step
        split at step
        · next yes =>
          cases e : execOne 1 m st ls i env <;> rw [e] at step <;> simp only [settle] at step <;> cases step
          exact .flat yes e
        · cases step
      · cases i <;> try exact absurd trivial flat
        case call k =>
          cases imp : m.imports[k]? with
          | none =>
            simp only [targetStepWithTerminal, imp] at step
            split at step <;> cases step
            exact .enter imp ‹_›
          | some x =>
            rw [step_import imp] at step
            cases host : env.funcs[k]? with
            | none =>
              obtain ⟨msg, e⟩ := host_call_none (st := st) (ls := ls) imp host
              rw [e] at step
              cases step
            | some h =>
              rw [host_call imp host] at step
              cases r : h.invoke st (ls.values.take x.params.length).reverse <;> rw [r] at step <;>
                simp only [settle] at step <;> cases step
              exact .host imp host r
        case ret => cases step; exact .ret
        case br => cases step; exact .br
        case block ps rs =>
          cases ps <;> cases rs <;> cases step
          exact .block
        case loop ps rs =>
          cases ps <;> cases rs <;> cases step
          exact .loop
        case iff ps rs =>
          obtain ⟨params, locals, vs⟩ := ls
          cases ps <;> cases rs <;> simp only [targetStepWithTerminal] at step <;> try (cases step)
          split at step
          · split at step <;> cases step
            exacts [.no, .yes]
          · cases step

/-- What a flat step does with the locals. -/
theorem flat_locals {st st' : Store σ} {ls ls' : Locals} {i : Instruction} (h : hostedAtomic i = true)
    (e : execOne 1 m st ls i env = .Fallthrough st' ls') :
    ((∀ j, i ≠ .localSet j) ∧ ls'.params = ls.params ∧ ls'.locals = ls.locals) ∨
      ∃ j v vs, i = .localSet j ∧ ls.values = v :: vs ∧ { ls with values := vs }.set? j v = some ls' := by
  cases i <;> (try (cases h; done)) <;> rw [execOne.eq_def] at e <;> dsimp only at e
  case localSet j =>
    split at e
    · next v vs values =>
      split at e
      · next set =>
        cases e
        refine .inr ⟨j, v, vs, rfl, values, ?_⟩
        obtain ⟨ps, lcs, vs'⟩ := ls
        simp only [Locals.set?] at set ⊢
        repeat' split at set
        all_goals cases set
        all_goals simp [*]
      · cases e
    · cases e
  all_goals
    repeat' split at e
    all_goals first | (cases e; done) | (cases e; exact .inl ⟨(fun _ h => nomatch h), rfl, rfl⟩)

end Machine

end FirTalos.DecrementPass

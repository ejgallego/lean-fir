module

public import FirTalos.Binary.DecrementPass
public import FirTalos.HostedRuntimeLaws
import all FirTalos.HostedTrace

/-!
# Leaving out decrements: the host

A checked decrement does not change the heap for a word that no counter belongs
to (`Uncounted`). The host also resets its failure marker. The marker is empty
all along a run (`marker_empty`), so the whole store stays the same.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.SilentRuns Fir.Compiler
open private execOne_hostedAtomic_preserves_host from FirTalos.HostedTrace

/-- After a return, the failure marker is empty and the handlers of external calls are the same. -/
def Clears (h : Wasm.HostFn Host) : Prop :=
  ∀ {before args values after}, h.invoke before args = .Return values after → after.host.failure? = none ∧
    after.host.externals = before.host.externals

macro "clears" fn:ident step:ident : tactic => `(tactic| (
  intro before args values after returned
  unfold $fn $step at returned
  dsimp only at returned
  repeat' split at returned
  all_goals first
    | (cases returned; done)
    | (cases returned; exact ⟨rfl, rfl⟩)))

theorem runtime_clears {op : RuntimeOp} {h : Wasm.HostFn Host}
    (selected : FirTalos.Concrete.hostFn? op = some h) : Clears h := by
  cases op <;> simp only [FirTalos.Concrete.hostFn?] at selected
  case literal value _ =>
    cases value <;> cases selected
    · clears naturalLiteralFn naturalLiteralStep
    · clears stringLiteralFn stringLiteralStep
  case allocCtor => cases selected; clears allocCtorFn allocCtorStep
  case objectProj => cases selected; clears objectProjFn objectProjStep
  case usizeProj => cases selected; clears usizeProjFn usizeProjStep
  case scalarProj => split at selected <;> cases selected; clears scalarProjFn scalarProjStep
  case cacheSet => split at selected <;> cases selected; clears cacheSetFn cacheSetStep
  case partialApply => split at selected <;> cases selected; clears partialApplyFn partialApplyStep
  case closureApply => cases selected
  case closureMatches => cases selected; clears closureMatchesFn closureMatchesStep
  case closureProj => split at selected <;> cases selected; clears closureProjFn closureProjStep
  case reset => cases selected; clears resetFn resetStep
  case reuse => cases selected; clears reuseFn reuseStep
  case box =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    clears boxFn boxStep
  case unbox =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    clears unboxFn unboxStep
  case isShared => cases selected; clears isSharedFn isSharedStep
  case objectSet => cases selected; clears objectSetFn objectSetStep
  case usizeSet => cases selected; clears usizeSetFn usizeSetStep
  case scalarSet => split at selected <;> cases selected; clears scalarSetFn scalarSetStep
  case setTag => cases selected; clears setTagFn setTagStep
  case inc => cases selected; clears incrementFn incrementStep
  case dec => cases selected; clears decrementFn decrementStep
  case delete => cases selected; clears deleteFn deleteStep
  case getTag => cases selected; clears getTagFn getTagStep

theorem externalFn_clears (op : ExternalOperation) (kind : AbiKind) : Clears (externalFn op kind) := by
  clears externalFn externalStep

theorem externalVoidFn_clears (op : ExternalOperation) : Clears (externalVoidFn op) := by
  clears externalVoidFn externalVoidStep

theorem resolved_clears {m : Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) {k : Nat} {i : Import} {h : Wasm.HostFn Host}
    (at_ : m.imports[k]? = some i) (found : hosts.env.funcs[k]? = some h) : Clears h := by
  cases key : i.key with
  | runtime op =>
    obtain ⟨x, a, b, _⟩ := FirTalos.Concrete.resolveHosts_runtime_at resolved at_ key
    rw [host_at a] at found
    cases found
    exact runtime_clears b
  | external name =>
    obtain ⟨types, kind, x, _, _, _, a, b⟩ := FirTalos.Concrete.resolveHosts_external_at resolved at_ key
    rw [host_at a] at found
    cases found
    rw [b]
    cases kind with
    | none => exact externalVoidFn_clears _
    | some kind => exact externalFn_clears _ kind

variable {R : Type} {m : Module} {spell : Lean.Name → String} {pre : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {trace : Wasm.Store Host → Array ConcreteExternalEvent}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior ConcreteExternalEvent R ExhaustionWitness}
  {classify : Nat → Wasm.Store Host → Behavior ConcreteExternalEvent R ExhaustionWitness}

theorem step_marker (adapted : FirTalos.adapt m spell = .ok pre)
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) {t : Nat} {a b : StructuredWasmState Host}
    (step : targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env t a = .inr b)
    (empty : a.store.host.failure? = none) :
    b.store.host.failure? = none ∧ b.store.host.externals = a.store.host.externals := by
  obtain ⟨st, control, fr⟩ := a
  dsimp only at empty
  cases control with
  | halted | returning =>
    cases fr <;> (try rename_i f _; cases f) <;>
      simp only [targetStepWithTerminal] at step <;> cases step <;> exact ⟨empty, rfl⟩
  | breaking l =>
    cases l <;> cases fr <;> (try rename_i f _; cases f) <;>
      simp only [targetStepWithTerminal] at step <;> cases step <;> exact ⟨empty, rfl⟩
  | running ls p =>
    cases p with
    | nil =>
      cases fr <;> (try rename_i f _; cases f) <;>
        simp only [targetStepWithTerminal] at step <;> cases step <;> exact ⟨empty, rfl⟩
    | cons i p =>
      by_cases flat : Flat i
      · rw [step_atomic flat] at step
        split at step
        · next yes =>
          cases e : Wasm.execOne 1 pre.wasmModule st ls i hosts.env <;> rw [e] at step <;>
            simp only [settle] at step <;> cases step
          have same := execOne_hostedAtomic_preserves_host yes e
          dsimp only
          rw [same]
          exact ⟨empty, rfl⟩
        · cases step
      · cases i <;> try exact absurd trivial flat
        case call k =>
          cases imp : pre.wasmModule.imports[k]? with
          | none =>
            simp only [targetStepWithTerminal, imp] at step
            split at step <;> cases step
            exact ⟨empty, rfl⟩
          | some x =>
            rw [step_import imp] at step
            cases host : hosts.env.funcs[k]? with
            | none =>
              obtain ⟨msg, e⟩ := host_call_none (st := st) (ls := ls) imp host
              rw [e] at step
              cases step
            | some h =>
              rw [host_call imp host] at step
              rw [import_at adapted] at imp
              obtain ⟨i, at_, _⟩ := Option.map_eq_some_iff.mp imp
              cases r : h.invoke st (ls.values.take x.params.length).reverse <;> rw [r] at step <;>
                simp only [settle] at step <;> cases step
              exact resolved_clears resolved at_ host r
        case ret => cases step; exact ⟨empty, rfl⟩
        case br => cases step; exact ⟨empty, rfl⟩
        case block ps rs =>
          cases ps <;> cases rs <;> cases step
          exact ⟨empty, rfl⟩
        case loop ps rs =>
          cases ps <;> cases rs <;> cases step
          exact ⟨empty, rfl⟩
        case iff ps rs =>
          cases ps <;> cases rs <;> simp only [targetStepWithTerminal] at step <;> (repeat' split at step) <;>
            cases step <;> exact ⟨empty, rfl⟩

theorem marker_empty (adapted : FirTalos.adapt m spell = .ok pre)
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) {start : StructuredWasmState Host}
    (empty : start.store.host.failure? = none) (t : Nat) :
    ∀ {a}, atTime (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env) start t =
      .inr a → a.store.host.failure? = none ∧ a.store.host.externals = start.store.host.externals := by
  induction t with
  | zero => intro a h; cases h; exact ⟨empty, rfl⟩
  | succ t ih =>
    intro a h
    rw [atTime_succ] at h
    split at h
    · cases h
    · next s before =>
      obtain ⟨a, b⟩ := ih before
      obtain ⟨c, d⟩ := step_marker adapted resolved h a
      exact ⟨c, d.trans b⟩

/-! ## Words without a counter -/

/-- No counter belongs to this word: a small number, the zero word, or a number
that is in the heap but is not counted. -/
def Uncounted (heap : MemoryState) (w : Word32) : Prop :=
  w.classify = .immediate ∨ w.classify = .sentinel ∨
    w.classify = .heap ∧ ∃ header, heap.readLiveHeader w = .ok header ∧ header.isPromotedTag = true

theorem Uncounted.once {heap : MemoryState} {w : Word32} (h : Uncounted heap w) (ds : ClosureDescriptorTable) :
    decrementReferenceOnce heap w true ds = .ok heap := by
  unfold decrementReferenceOnce
  rw [decrementReferenceOnceFuel]
  obtain h | h | ⟨h, header, read, tag⟩ := h
  · simp [h]; rfl
  · simp [h]; rfl
  · simp [h, read, tag, liftMemory, bind, Except.bind, pure, Except.pure]

theorem Uncounted.many {heap : MemoryState} {w : Word32} (h : Uncounted heap w) (amount : Nat)
    (ds : ClosureDescriptorTable) : decrementReference heap w amount true ds = .ok heap := by
  unfold decrementReference
  induction amount with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldlM_cons, h.once]
    exact ih

/-- The checked call returns and changes nothing. -/
theorem Uncounted.call {st : Wasm.Store Host} {w : UInt32} (empty : st.host.failure? = none)
    (h : Uncounted st.host.runtime.heap (Word32.ofUInt32 w)) (amount : Nat) (fields : Option Nat) :
    (decrementFn amount true fields).invoke st [.i32 w] = .Return [] st := by
  have clear : clearFailure st = st := by
    obtain ⟨⟩ := st
    simp only [clearFailure]
    congr 1
    rw [← empty]
  simp only [decrementFn, decrementStep, clear, h.many, replaceHeap]

end FirTalos.DecrementPass

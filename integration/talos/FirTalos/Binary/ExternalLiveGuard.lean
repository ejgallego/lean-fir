module

public import FirTalos.Binary.ExternalGuardGrowth

/-!
# Live arguments at external calls

An arbitrary physical i32 need not denote a live object. Restrict the
intermediate hosted machine to argument vectors with a source explanation
in the heap *before* the call. The ordinary source simulation always has
that explanation. Neither the binary nor its public oracle performs a
test. This predicate is used only in the proof.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalOracleBridge

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete
open Fir.Compiler.Primitives Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete FirTalos.HostedSteps FirTalos.Linking.Headroom

/-- The witnesses required for a single call, with the actual argument
words, allocation map and released blocks. -/
def LiveCall (m : Spec.Module) (tables : ClosureTables) (n : Name)
    (args : Array ConcreteValue) (s : MemoryState) : Prop :=
  ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (am : AddrMap),
    n = q.name ∧ q.wellFormed m ∧ LiveArgs h q.args ∧
    MemRel true tables h s am ∧ TraceRel (SpecValueRel am) args q.args

noncomputable def liveTarget (m : Spec.Module) (tables : ClosureTables)
    (tgt : TargetOracle) : TargetOracle := by
  classical
  exact fun n args s w =>
    if LiveCall m tables n args s then tgt n args s w
    else .refuse "no related live arguments"

variable {m : Spec.Module} {tables : ClosureTables}
  {tgt : TargetOracle} {src : Spec.ExternalOracle .bits32}

theorem live_oracleRel (rel : OracleRel m (MemRel true tables) src tgt) :
    OracleRel m (MemRel true tables) src (liveTarget m tables tgt) := by
  intro q h s am args w wf typed live mem vals
  have ok : LiveCall m tables q.name args s := ⟨q, h, am, rfl, wf, live, mem, vals⟩
  simpa only [liveTarget, ok, ↓reduceIte] using rel q h s am args w wf typed live mem vals

theorem live_frugal (cost : Frugal m (MemRel true tables) src tgt) :
    Frugal m (MemRel true tables) src (liveTarget m tables tgt) := by
  intro q h s am args w wf typed live mem vals
  have ok : LiveCall m tables q.name args s := ⟨q, h, am, rfl, wf, live, mem, vals⟩
  simpa only [liveTarget, ok, ↓reduceIte] using cost q h s am args w wf typed live mem vals

theorem call_of_live {req : ConcreteExternalRequest} {rt : ConcreteRuntimeState}
    {resp : ConcreteExternalResponse}
    (ok : (hostedServices.externals (liveTarget m tables tgt)).call req rt = .ok resp) :
    (hostedServices.externals tgt).call req rt = .ok resp := by
  cases panic : req.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using ok
  | false =>
    by_cases pass : LiveCall m tables req.name (req.args.map ConcreteValue.ofLaneValue) rt.heap
    · simpa only [hostedServices, panic, ExternalOracleReply, liveTarget, pass, ↓reduceIte] using ok
    · simp [hostedServices, panic, ExternalOracleReply, liveTarget, pass] at ok

theorem live_cursorGrow {Ext : Name → Prop}
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt)) :
    ExternalCallCursorGrow Ext (hostedServices.externals (liveTarget m tables tgt)) := by
  intro req rt resp member ok
  exact grows member (call_of_live ok)

theorem live_observe_none {e : ConcreteExternalEvent}
    (silent : hostedServices.observe tgt e = none) :
    hostedServices.observe (liveTarget m tables tgt) e = none := by
  cases panic : e.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using silent
  | false =>
    by_cases pass : LiveCall m tables e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
    · simpa only [hostedServices, panic, liveTarget, pass, ↓reduceIte] using silent
    · simp [hostedServices, panic, liveTarget, pass]

/-- Recover live source arguments at a returning physical call, without
assuming well-formedness for other addresses or all states of the machine. -/
theorem live_of_return {a a' : Wasm.Store Host} {op : ExternalOperation}
    {kind : Fir.Wasm.AbiKind} {args vs : List Wasm.Value} {lanes : List LaneValue}
    (pinned : a.host.externals = hostedServices.externals (liveTarget m tables tgt))
    (ordinary : op.isPanicCore = false)
    (decoded : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    LiveCall m tables op.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
  by_contra bad
  have refused : a.host.externals.call (concreteExternalRequest op kind lanes.toArray)
      a.host.runtime = .error (.source (.externalFailure op.name "no related live arguments")) := by
    rw [pinned]
    simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
      ↓reduceIte, ExternalOracleReply, liveTarget, bad]
  simp [externalFn, externalStep, decoded, ConcreteExternalImpl.invoke, refused, trap] at ran

end FirTalos.Binary.ExternalOracleBridge

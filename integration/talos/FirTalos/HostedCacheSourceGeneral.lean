import FirTalos.HostedCacheProgress

/-! General source semantics for a nullary closed lazy call.  This layer does
not constrain the result representation or initializer body.  The body return
is an induction boundary, and heap persistence is exposed as its own premise. -/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {mod : Spec.Module} {entry name : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32}
  {rt : Spec.Runtime .bits32} {frames : List (Spec.Frame .bits32)}
  {body tail : Spec.Code} {resultTy : ImpureType} {n k : Nat}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl}
  {v : Spec.Value .bits32}

/-- Source facts for a nullary, closed-lazy declaration call. The result type
is fully general: object and tagged results follow the same cache path as
scalars. -/
structure GeneralLazyCall (mod : Spec.Module) (name : Name)
    (d : LCNF.LetDecl .impure) (decl : Spec.Decl) (resultTy : ImpureType) : Prop where
  value : d.value = .fap name #[]
  type : ImpureType.ofExpr? d.type = some resultTy
  found : mod.program.findDecl? name = some decl
  nullary : decl.params = #[]
  result : ImpureType.ofExpr? decl.type = some resultTy
  lazy : (mod.metaOf name).initClass = .closedLazy
  eager : (mod.metaOf name).eager = false

private theorem advance_atTime
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {start : Spec.State .bits32}
    {n : Nat} {before after : Spec.State .bits32}
    (reached : Spec.atTime m policy oracle start n = .inr before)
    (step : Spec.step m policy oracle before = .inr after) :
    Spec.atTime m policy oracle start (n + 1) = .inr after := by
  simp [Spec.atTime, reached, step]

private theorem resume_let
    (returned : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) k =
        .inr ⟨.ret v, .bind sc d.fvarId resultTy tail :: frames, rt⟩)
    (typed : Spec.checkedValue v resultTy = .ok v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (k + 1) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, frames, rt⟩ := by
  rw [Spec.atTime, returned]
  simp [Spec.step, Spec.advance, Spec.continueLet, Spec.boundScope, typed]

theorem GeneralLazyCall.suspend
    (call : GeneralLazyCall mod name d decl resultTy)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail), frames, rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) =
        .inr ⟨.call name #[],
          .bind sc d.fvarId resultTy tail :: frames, rt⟩ := by
  rw [Spec.atTime, reached]
  simp [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet,
    call.value, call.type, Spec.need, Bind.bind, Except.bind, pure, Except.pure]

/-- A hit returns any cached value that already satisfies the declared result
type, including a heap pointer. -/
theorem GeneralLazyCall.hit
    (call : GeneralLazyCall mod name d decl resultTy)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail), frames, rt⟩)
    (cached : rt.globals.lookup name = some v)
    (typed : Spec.checkedValue v resultTy = .ok v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 3) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, frames, rt⟩ := by
  have suspended := call.suspend reached
  have returned : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 2) =
        .inr ⟨.ret v, .bind sc d.fvarId resultTy tail :: frames, rt⟩ := by
    rw [Spec.atTime, suspended]
    simp [Spec.step, Spec.advance, Spec.invoke, call.found, call.nullary,
      call.result, call.lazy, cached, Spec.bindParams,
      Spec.need, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
  exact resume_let returned typed

/-- A cold call enters the initializer body and exposes the real cache frame.
Its body and eventual return are left to the general initializer induction. -/
theorem GeneralLazyCall.missStart
    (call : GeneralLazyCall mod name d decl resultTy)
    (code : decl.value = .code body)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail), frames, rt⟩)
    (empty : rt.globals.lookup name = none) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 2) =
        .inr ⟨.code {env := [], result := some resultTy} body,
          .cache name :: .bind sc d.fvarId resultTy tail :: frames, rt⟩ := by
  have suspended := call.suspend reached
  have notIo : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := by decide
  rw [Spec.atTime, suspended]
  simp [Spec.step, Spec.advance, Spec.invoke, call.found, call.nullary,
    call.result, call.lazy, call.eager, notIo, empty, code, Spec.bindParams,
    Spec.need, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]

/-- Turn a successful `persistAt` into the exact cache result, including the
new lookup at the head of globals and unchanged trace/world. -/
theorem cache_of_persist
    {heapAfter : Spec.Heap .bits32}
    (persisted : Spec.persistAt rt.heap.size rt.heap v = .ok heapAfter) :
    ∃ afterCache : Spec.Runtime .bits32,
      Spec.cache rt name v = .ok afterCache ∧
      afterCache.heap = heapAfter ∧
      afterCache.globals.lookup name = some v ∧
      afterCache.trace = rt.trace ∧ afterCache.world = rt.world := by
  refine ⟨{rt with heap := heapAfter, globals := (name, v) :: rt.globals}, ?_, rfl, ?_, rfl, rfl⟩
  · simp [Spec.cache, persisted]
  · simp

/-- Once an initializer returns at any later time, the cache frame persists
its value and the original caller bind resumes in two source steps. `afterCache`
records the heap change caused by persistence. -/
theorem GeneralLazyCall.missResume
    (_call : GeneralLazyCall mod name d decl resultTy)
    (returned : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) k =
        .inr ⟨.ret v,
          .cache name :: .bind sc d.fvarId resultTy tail :: frames, rt⟩)
    (cached : Spec.cache rt name v = .ok afterCache)
    (typed : Spec.checkedValue v resultTy = .ok v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (k + 1) =
        .inr ⟨.ret v, .bind sc d.fvarId resultTy tail :: frames, afterCache⟩ ∧
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (k + 2) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, frames, afterCache⟩ := by
  have cacheStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret v, .cache name :: .bind sc d.fvarId resultTy tail :: frames, rt⟩ =
      .inr ⟨.ret v, .bind sc d.fvarId resultTy tail :: frames, afterCache⟩ := by
    simp [Spec.step, Spec.advance, cached]
  have afterFrame := advance_atTime returned cacheStep
  have resumeStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret v, .bind sc d.fvarId resultTy tail :: frames, afterCache⟩ =
      .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, frames, afterCache⟩ := by
    simp [Spec.step, Spec.advance, Spec.continueLet, Spec.boundScope, typed]
  exact ⟨afterFrame, advance_atTime afterFrame resumeStep⟩

end FirTalos.HostedSteps

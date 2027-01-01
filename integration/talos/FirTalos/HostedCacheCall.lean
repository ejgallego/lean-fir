module

public import FirTalos.HostedCacheProgress

/-!
# Local lazy calls at an arbitrary reached source binding

A hit returns directly to the bind frame. A miss pushes the cache frame,
evaluates exactly once, publishes the scalar and then resumes that same
binding. The resulting environment and runtime are explicit in both cases.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {mod : Spec.Module} {entry name : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32}
  {rt : Spec.Runtime .bits32} {frames : List (Spec.Frame .bits32)}
  {body tail : Spec.Code} {ty : ScalarType} {n count : Nat}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {s : Spec.ScalarValue .bits32}

/-- The source facts needed at a nullary closed call. -/
structure LazyCall (mod : Spec.Module) (name : Name) (d : LCNF.LetDecl .impure)
    (decl : Spec.Decl) (ty : ScalarType) : Prop where
  value : d.value = .fap name #[]
  type : ImpureType.ofExpr? d.type = some (.scalar ty)
  found : mod.program.findDecl? name = some decl
  nullary : decl.params = #[]
  result : ImpureType.ofExpr? decl.type = some (.scalar ty)
  lazy : (mod.metaOf name).initClass = .closedLazy
  eager : (mod.metaOf name).eager = false

theorem LazyCall.suspend
    (call : LazyCall mod name d decl ty)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail),frames,rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n+1) =
        .inr ⟨.call name #[],.bind sc d.fvarId (.scalar ty) tail :: frames,rt⟩ := by
  rw [Spec.atTime, reached]
  simp [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, call.value, call.type,
    Spec.need, Bind.bind, Except.bind, pure, Except.pure]

private theorem resume_let {x : FVarId}
    (returned : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.ret (.scalar s),.bind sc x (.scalar s.type) tail :: frames,rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n+1) =
        .inr ⟨.code (Spec.boundScope sc x (.scalar s)) tail,frames,rt⟩ := by
  have same : (ImpureType.scalar s.type == ImpureType.scalar s.type) = true := by cases s <;> rfl
  have kept : ((ImpureType.scalar s.type == .erased) || (ImpureType.scalar s.type == .void)) = false := rfl
  rw [Spec.atTime, returned]
  simp only [Spec.step, Spec.advance, Spec.continueLet, Spec.checkedValue, Spec.boundScope,
    Spec.Value.matchesType, Spec.ensure, same, kept, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]

theorem LazyCall.hit
    (call : LazyCall mod name d decl ty)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail),frames,rt⟩)
    (cached : rt.globals.lookup name = some (.scalar s)) (type : s.type = ty) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n+3) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId (.scalar s)) tail,frames,rt⟩ := by
  subst ty
  apply resume_let
  rw [Spec.atTime, call.suspend reached]
  simp [Spec.step, Spec.advance, Spec.invoke, call.found, call.nullary, call.result,
    call.lazy, cached, Spec.bindParams, Spec.need, Spec.ensure,
    Bind.bind, Except.bind, pure, Except.pure]

def cacheScalar (rt : Spec.Runtime .bits32) (name : Name) (s : Spec.ScalarValue .bits32) :
    Spec.Runtime .bits32 := {rt with globals := (name,.scalar s) :: rt.globals}

/-- On a miss, retain both boundaries of the nested evaluator for the
simulation of the generated declaration call. -/
theorem LazyCall.miss
    (call : LazyCall mod name d decl ty) (code : decl.value = .code body)
    (chain : ScalarBody body count)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail),frames,rt⟩)
    (empty : rt.globals.lookup name = none) :
    let start := Spec.start mod entry input.args input.rt
    let inside := Spec.Frame.cache name :: .bind sc d.fvarId (.scalar ty) tail :: frames
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n+2) =
        .inr ⟨.code {result := some (.scalar ty)} body,inside,rt⟩ ∧
    ∃ s : Spec.ScalarValue .bits32, s.type = ty ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n+2+count+1) =
        .inr ⟨.ret (.scalar s),inside,rt⟩ ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n+2+count+3) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId (.scalar s)) tail,frames,cacheScalar rt name s⟩ := by
  intro start inside
  have entered : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n+2) =
      .inr ⟨.code {result := some (.scalar ty)} body,inside,rt⟩ := by
    have notIo : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := by decide
    unfold start
    rw [Spec.atTime, call.suspend reached]
    simp [Spec.step, Spec.advance, Spec.invoke, call.found, call.nullary, call.result,
      call.lazy, notIo, empty, call.eager, code, inside, Spec.bindParams, Spec.need,
      Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨v,type,returned⟩ := chain.evaluateScalar evidence entered rfl
  refine ⟨entered,v,type,returned,?_⟩
  apply resume_let
  rw [Spec.atTime, returned]
  simp [Spec.step, Spec.advance, inside, Spec.cache, Spec.ensure, Spec.deepLive, Spec.persistAt, cacheScalar,
    type, Bind.bind, Except.bind, pure, Except.pure]

end FirTalos.HostedSteps

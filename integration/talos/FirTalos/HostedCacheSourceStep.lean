module

public import FirTalos.HostedCacheProgress
public import FirTalos.HostedInstanceImage

/-! Source-side decomposition of nullary calls at an arbitrary reached let.
The receiver type and the callee's declared result type are deliberately
separate: a cache hit bypasses the latter and is checked only at the bind. -/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {mod : Spec.Module} {entry name : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32}
  {rt : Spec.Runtime .bits32} {frames : List (Spec.Frame .bits32)}
  {tail body : Spec.Code} {receiverTy calleeTy : ImpureType} {n : Nat}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl}
  {v : Spec.Value .bits32}

/-- Every call handled here has a declaration type and a distinct receiver
binding type. No relation between those types is presumed. -/
structure NullaryCallFacts (mod : Spec.Module) (name : Name)
    (d : LCNF.LetDecl .impure) (decl : Spec.Decl)
    (receiverTy calleeTy : ImpureType) : Prop where
  value : d.value = .fap name #[]
  receiverType : ImpureType.ofExpr? d.type = some receiverTy
  found : mod.program.findDecl? name = some decl
  nullary : decl.params = #[]
  calleeType : ImpureType.ofExpr? decl.type = some calleeTy

theorem NullaryCallFacts.suspend
    (call : NullaryCallFacts mod name d decl receiverTy calleeTy)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail), frames, rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) =
        .inr ⟨.call name #[],
          .bind sc d.fvarId receiverTy tail :: frames, rt⟩ := by
  rw [Spec.atTime, reached]
  simp [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet,
    call.value, call.receiverType, Spec.need, Bind.bind, Except.bind,
    pure, Except.pure]

/-- The call state for a cache hit returns the looked-up value regardless of
the declaration's result type. The caller checks its own binding type on the next step. -/
theorem NullaryCallFacts.hit_return
    (call : NullaryCallFacts mod name d decl receiverTy calleeTy)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail), frames, rt⟩)
    (classCase : (mod.metaOf name).initClass = .simpleGround ∨
      (mod.metaOf name).initClass = .closedLazy ∨
      (mod.metaOf name).initClass = .ioInit)
    (cached : rt.globals.lookup name = some v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 2) =
        .inr ⟨.ret v, .bind sc d.fvarId receiverTy tail :: frames, rt⟩ := by
  rw [Spec.atTime, call.suspend reached]
  rcases classCase with classEq | classEq | classEq
  · simp [Spec.step, Spec.advance, Spec.invoke, call.found, call.nullary,
      call.calleeType, classEq, cached, Spec.bindParams, Spec.need,
      Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
  · simp [Spec.step, Spec.advance, Spec.invoke, call.found, call.nullary,
      call.calleeType, classEq, cached, Spec.bindParams, Spec.need,
      Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
  · simp [Spec.step, Spec.advance, Spec.invoke, call.found, call.nullary,
      call.calleeType, classEq, cached, Spec.bindParams, Spec.need,
      Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]

/-- A cold ground or closed-lazy code declaration enters its body after two steps. The
body scope uses the callee's result type; the caller bind keeps its own type. -/
theorem NullaryCallFacts.cold_code
    (call : NullaryCallFacts mod name d decl receiverTy calleeTy)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail), frames, rt⟩)
    (kind : (mod.metaOf name).initClass = .simpleGround ∨
      ((mod.metaOf name).initClass = .closedLazy ∧ (mod.metaOf name).eager = false))
    (empty : rt.globals.lookup name = none)
    (code : decl.value = .code body) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 2) =
        .inr ⟨.code {env := [], result := some calleeTy} body,
          .cache name :: .bind sc d.fvarId receiverTy tail :: frames, rt⟩ := by
  rw [Spec.atTime, call.suspend reached]
  rcases kind with ground | ⟨lazy, notEager⟩
  · simp [Spec.step, Spec.advance, Spec.invoke, call.found, call.nullary,
      call.calleeType, ground, empty, code, Spec.bindParams,
      Spec.need, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
  · have notIo : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := by decide
    simp [Spec.step, Spec.advance, Spec.invoke, call.found, call.nullary,
      call.calleeType, lazy, notIo, empty, notEager, code, Spec.bindParams,
      Spec.need, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]

/-- Four guard instructions and the local assignment resume the same
continuation, with the payload read at the statically selected row.
No quota or heap premise is needed. -/
theorem InstanceImage.loadLocal
    {art : HostedArtifact} {init : TargetInit} {am : AddrMap}
    {store : Wasm.Store Host} {slot evalId setId dest time : Nat}
    {kind : AbiKind} {fn : Fir.Wasm.Function} {ls : Wasm.Locals}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {start : StructuredWasmState Host} {last outer program : Wasm.Program}
    {rest : List StructuredWasmFrame} {x : FVarId}
    (slots : InstanceImage art init am rt.globals store)
    (selected : (cacheDeclarations art.symbolic)[slot]? = some (name, kind))
    (hit : rt.globals.lookup name = some v)
    (evalCall : callIndex? art.symbolic (.declaration name) = some evalId)
    (setCall : callIndex? art.symbolic (.runtime (.cacheSet name kind)) = some setId)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (empty : ls.values = [])
    (localIndex : findFVar? (fn.params.toList ++ fn.locals.toList) x = some dest)
    (shape : program = cacheGuardProgram slot evalId setId ++ [.localSet dest] ++ last)
    (atGuard : atTime (returnMachine cache trap wm env) start time =
      .inr ⟨store, .running ls (program ++ outer), rest⟩) :
    ValueMatchesKind kind v ∧
    ∃ after, atTime (returnMachine cache trap wm env) start (time + 5) =
        .inr ⟨store, .running after (last ++ outer), rest⟩ ∧
      after.values = [] ∧
      Nonempty (LocalImage am (Spec.boundScope sc x v) (fun _ => True) fn after) := by
  obtain ⟨c, val, published⟩ := slots.slot_hit selected hit
  refine ⟨slots.typed _ _ _ (List.mem_of_getElem? selected) hit, ?_⟩
  simp only [shape, List.append_assoc, List.cons_append, List.nil_append] at atGuard
  have atSet := published.load evalCall setCall atGuard
  exact CodeImage.resumeEffectLocal image empty localIndex (.refl _) val atSet

end FirTalos.HostedSteps

import FirBlueprint.Targets.RootedPureCall
import Batteries.Tactic.OpenPrivate

/-! Follow a paid external call from validated code through staging,
the resolved import and local write. The original validator supplies
the continuation and the caller stack retains its root result kind. -/

open private externalNamedResultCompiledForValidation from FirTalos.ConcreteStructuredValidation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.Rooted

variable {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {impl : ExternalImpl} {rt after : RuntimeState}
  {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure} {val : Value}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {locals : Wasm.Locals}
  {s t : MachineState} {physical : StructuredWasmState Host} {reserve : Nat}
  {op : FirTalos.ExternalOperation} {kind : AbiKind} {args : List Wasm.Value}
  {shape : PureExternalResultShape}

theorem pureAdvance
    (site : ExternalCallShape ctx impl rt env decl after val)
    (result : site.resultKind = shape.resultKind)
    (response : site.response = shape.response rt)
    (fits : shape.cost ≤ reserve)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical) :
    let resumed := sourceCodeState ctx after (bind env decl.fvarId val) tail
    ExecSteps impl 3 (sourceCodeState ctx rt env (.let decl tail)) resumed ∧
    ∃ prefixLength last, FinitePath (StructuredWasmStep target.wasmModule hosts.env)
      (prefixLength + 1 + 1) physical last ∧
      Focus spec impl resumed tail (reserve - shape.cost) last ∧
      last.store.host.externals = physical.store.host.externals ∧
      last.store.host.runtime.heap.heapCursor = physical.store.host.runtime.heap.heapCursor + shape.cost := by
  let s := sourceCodeState ctx rt env (.let decl tail)
  obtain ⟨entry, initial, entryW, facts, st, ls, tape, witness, current, rooted⟩ := aligned
  obtain ⟨args, op, kind, imp, idx, slot, prefixCode, rest, stage', calling, first, path, ready⟩ :=
    current.core.core.focus.advance_external_stage_of_shape spec site spec.localsAligned
  have old := current.core.core.resources
  obtain ⟨store, next, word, evidence, frame, cursor⟩ :=
    callEvidence ready old.current.budgetedPureExternal result response fits
  obtain ⟨resume', binding, second, ran, dest⟩ := ready.advance_call evidence
  have scope := old.current.afterExternalCall (stepCost := shape.cost) frame dest.stateRelated evidence
  have compiled : ∀ {locals kind}, supportedLetDeclKind? program locals decl = some kind →
      getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, kind) := by
    intro locals k accepted
    apply externalNamedResultCompiledForValidation site.valueEq site.declarationFound
      site.declarationExternal site.valueKind site.parameterSignature site.resultCompiled
    simpa only [spec.contextProgram] using accepted
  obtain ⟨_, _, _, _, validated⟩ := current.core.validation.letContinuation compiled
  let bound : ConcreteStructuredValidatedExternalBindOutcome program ctx body sym fn target hosts
      spec impl [] entry initial entryW spec.sourceResultKind none facts (reserve - shape.cost)
      after env val decl.fvarId tail s.joins s.frames store ls ls.values rest physical.frames
      next site.resultKind word slot resume' binding :=
    ⟨rfl, current.contextCaches, ⟨dest, scope, old.suspended⟩, validated, current.frames,
      current.agrees, current.validationAgrees⟩
  have root : ConcreteStructuredValidationAgreesAtRoot spec.sourceResultKind
      bound.agrees bound.frames.validation := rooted
  obtain ⟨finish, _, _, _, restore, _, _, _, code, joins, frames, _⟩ :=
    dest.advance (externals := impl) (module := target.wasmModule) (hostEnv := hosts.env)
  have eq : finish = sourceCodeState ctx after (bind env decl.fvarId val) tail := by
    have a := code.sourceProgramEq
    have b := code.sourceControlEq
    have c := code.sourceEnvEq
    have d := code.sourceRuntimeEq
    cases finish
    simp only [sourceCodeState] at joins frames a b c d
    subst_vars
    rfl
  rw [eq] at restore
  obtain ⟨last, _, write, active, finalRoot, _⟩ := bound.advance_codeAtRoot_of_step root restore
  refine ⟨.step first (.step second (.step restore (.refl _))), _, last,
    (path.trans ran).trans write, focus active finalRoot, ?_⟩
  rw [active.core.core.focus.targetStoreEq,current.core.core.focus.targetStoreEq]
  exact ⟨evidence.externalsPreserved,cursor⟩

end FirBlueprint.Targets.Rooted

import FirBlueprint.Targets.RootedDirectCursor
import FirBlueprint.Targets.SourceFuel

/-! A source derivation using current compiler data and actual
handler responses. No argument-row equality, target trace or
source transition sequence is an input. -/

open private executeStep_source_return executeStep_source_let from FirTalos.Correctness.Program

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

inductive PaidBody (ctx : Fir.Wasm.Context) (impl : ExternalImpl) (root : AbiKind) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Nat → Nat → Prop
  | ret {rt env id v actual}
      (read : lookup env id = some v)
      (compiled : getLocal ctx id = .ok (.localGet id, actual))
      (compat : actual.leanCompatible root = true)
      (typed : SemanticValueAtAbi root v) :
      PaidBody ctx impl root rt env (.return id) rt v 1 0
  | direct {rt env decl tail next v final result steps cost}
      (supported : ∀ facts, ReuseBudgetedDirectSupported ctx facts decl)
      (made : SourceLetResult ctx rt env decl next v)
      (later : PaidBody ctx impl root next (bind env decl.fvarId v) tail final result steps cost) :
      PaidBody ctx impl root rt env (.let decl tail) final result (steps+1)
        (directLetAllocationCost decl + cost)
  | call {rt env decl tail next v final result steps cost}
      (site : ExternalCallShape ctx impl rt env decl next v)
      (shape : PureExternalResultShape)
      (kind : site.resultKind = shape.resultKind)
      (response : site.response = shape.response rt)
      (later : PaidBody ctx impl root next (bind env decl.fvarId v) tail final result steps cost) :
      PaidBody ctx impl root rt env (.let decl tail) final result (steps+3) (shape.cost + cost)

variable {steps cost : Nat}

theorem PaidBody.follow
    (path : PaidBody ctx impl spec.sourceResultKind rt env body' after val steps cost)
    (aligned : Focus spec impl (sourceCodeState ctx rt env body') body' reserve physical)
    (fits : cost ≤ reserve) :
    ∃ src n last witness,
      ExecSteps impl steps (sourceCodeState ctx rt env body') src ∧
      src.runtime = after ∧ executeStep impl src = .done (ReturnedObservation after val) ∧
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) n physical last ∧
      ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl
        spec.sourceResultKind witness src last ∧
      (Priced body' → last.store.host.runtime.heap.heapCursor =
        physical.store.host.runtime.heap.heapCursor + cost) := by
  induction path generalizing reserve physical with
  | @ret rt env id v actual read compiled compat typed =>
    have step := executeStep_source_return impl ctx rt env id v read
    obtain ⟨_, _, _, _, _, _, _, _, related, rooted⟩ := aligned
    obtain ⟨_, _, _, path, next, nextRoot, _⟩ :=
      related.advance_returnPreciseAtRoot_of_step rfl rooted
        (.ret compiled compat (fun eq => Option.some.inj (read.symm.trans eq) ▸ typed)) step
    refine ⟨_, _, _, _, .step step (.refl _), rfl, rfl, path, .returned next nextRoot, ?_⟩
    intro _
    rw [next.yielded.targetStoreEq,related.core.core.focus.targetStoreEq,Nat.add_zero]
  | @direct rt env decl tail next v final result steps cost supported made _ ih =>
    have step := executeStep_source_let impl ctx rt next env decl tail v made
    obtain ⟨_,_,prefixPath,resumed,_,move⟩ := directAdvance aligned supported (by omega) made step
    obtain ⟨_, _, _, _, src, final, done, later, terminal, cursor⟩ := ih resumed (by omega)
    refine ⟨_, _, _, _, .step step src, final, done, prefixPath.trans later, terminal, ?_⟩
    intro priced
    rw [Priced] at priced
    rw [cursor priced.2,move priced.1,Nat.add_assoc]
  | call site repr kind response _ ih =>
    obtain ⟨prefixSteps, _, _, prefixPath, resumed, _, move⟩ :=
      pureAdvance site kind response (by omega) aligned
    obtain ⟨_, _, _, _, src, final, done, later, terminal, cursor⟩ := ih resumed (by omega)
    refine ⟨_, _, _, _, ?_, final, done, prefixPath.trans later, terminal, ?_⟩
    case refine_2 =>
      intro priced
      rw [Priced] at priced
      rw [cursor priced.2,move,Nat.add_assoc]
    cases prefixSteps with | step first rest =>
      cases rest with | step second rest =>
        cases rest with | step third rest =>
          cases rest
          exact .step first (.step second (.step third src))

end FirBlueprint.Targets.Rooted

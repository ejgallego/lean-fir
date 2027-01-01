module

public import FirTalos.HostedReadOnly
public import FirTalos.HostedReadFaults
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import all FirTalos.HostedReads
import all FirTalos.HostedConstants
import all Fir.Compiler.HeapLiterals

/-!
# Resource safety of a read-only compiled entry

Even if a source read violates the upstream data-shape contract,
execution of the concrete entry still cannot run out of memory.
This proof follows the emitted code from arbitrary physical locals.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open ReadSafety

/-- The fallback handles ordinary traps. Allocation exhaustion has
already been classified independently at the concrete limit check. -/
def OrdinaryTraps (fallback : Nat → Wasm.Store Host → HostedOutcome) : Prop :=
  ∀ n store tr w ev, fallback n store ≠ .exhausted tr w ev

variable {wm : Wasm.Module} {env : Wasm.HostEnv Host}
  {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
  {initial : StructuredWasmState Host} {ls : Wasm.Locals} {store : Wasm.Store Host}
  {time : Nat} {program outer : Wasm.Program}

private theorem no_shortage (ordinary : OrdinaryTraps fallback) (ok : Plain store)
    {n : Nat} (tr w ev) :
    classifyHeapTrap (viewEvents id) fallback n store ≠ .exhausted tr w ev := by
  unfold classifyHeapTrap
  split
  · rename_i requestedEnd eq
    exact False.elim (ok (.allocation requestedEnd) eq)
  · rename_i witness eq
    exact False.elim (ok (.external witness) eq)
  · exact ordinary _ _ _ _ _

private inductive ReadCode (wm : Wasm.Module) (env : Wasm.HostEnv Host) :
    Wasm.Program → Prop where
  | ret {p} : ReadCode wm env (.ret :: p)
  | load {p} (i) (rest : ReadCode wm env p) : ReadCode wm env (.localGet i :: p)
  | save {p} (i) (rest : ReadCode wm env p) : ReadCode wm env (.localSet i :: p)
  | i32 {p} (v) (rest : ReadCode wm env p) : ReadCode wm env (.const v :: p)
  | i64 {p} (v) (rest : ReadCode wm env p) : ReadCode wm env (.constI64 v :: p)
  | jump {p} (i k) (rest : ReadCode wm env p) : ReadCode wm env (transfer i k :: p)
  | call {p i imp hf}
      (imported : wm.imports[i]? = some imp) (chosen : env.funcs[i]? = some hf)
      (safe : PlainInvoke hf) (rest : ReadCode wm env p) :
      ReadCode wm env (.call i :: p)

private def Ends (machine : Nat → StructuredWasmState Host →
    Sum HostedOutcome (StructuredWasmState Host)) (initial : StructuredWasmState Host) :=
  ∃ n out, atTime machine initial n = .inl out ∧ ∀ tr w ev, out ≠ .exhausted tr w ev

private theorem ReadCode.ends (safe : ReadCode wm env program)
    (ordinary : OrdinaryTraps fallback)
    (reached : atTime (returnMachine cache fallback wm env) initial time =
      .inr ⟨store,.running ls program,[]⟩) :
    Ends (returnMachine cache fallback wm env) initial := by
  induction safe generalizing time ls store with
  | ret =>
    refine ⟨time+3, readReturn cache store ls.values, ?_, ?_⟩
    · rw [atTime_succ, atTime_succ, atTime_succ, reached]
      rfl
    · unfold readReturn
      split
      · split <;> intro _ _ _ eq <;> cases eq
      · intro _ _ _ eq; cases eq
  | i32 v rest ih =>
    apply ih (time := time+1) (store := store) (ls := {ls with values := .i32 v :: ls.values})
    rw [atTime_succ, reached]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, Wasm.execOne.eq_def]
  | i64 v rest ih =>
    apply ih (time := time+1) (store := store) (ls := {ls with values := .i64 v :: ls.values})
    rw [atTime_succ, reached]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, Wasm.execOne.eq_def]
  | load i rest ih =>
    cases val : ls.get i with
    | none =>
      refine ⟨time+1, .goesWrong store.host.runtime.trace, ?_, by intro _ _ _ eq; cases eq⟩
      rw [atTime_succ, reached]
      simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
        Wasm.execOne.eq_def, val]
    | some v =>
      apply ih (time := time+1) (store := store) (ls := {ls with values := v :: ls.values})
      rw [atTime_succ, reached]
      simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
        Wasm.execOne.eq_def, val]
  | save i rest ih =>
    cases vals : ls.values with
    | nil =>
      refine ⟨time+1, .goesWrong store.host.runtime.trace, ?_, by intro _ _ _ eq; cases eq⟩
      rw [atTime_succ, reached]
      simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
        Wasm.execOne.eq_def, vals]
    | cons v vs =>
      cases saved : ls.set? i v with
      | none =>
        refine ⟨time+1, .goesWrong store.host.runtime.trace, ?_, by intro _ _ _ eq; cases eq⟩
        rw [atTime_succ, reached]
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
          Wasm.execOne.eq_def, vals, saved]
      | some out =>
        apply ih (time := time+1) (store := store) (ls := {out with values := vs})
        rw [atTime_succ, reached]
        simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
          Wasm.execOne.eq_def, vals, saved]
  | jump i k rest ih =>
    have exited := transfer_step reached
    cases moved : passLocal i k ls with
    | none =>
      rw [moved] at exited
      exact ⟨_,_,exited,by intro _ _ _ eq; cases eq⟩
    | some out =>
      rw [moved] at exited
      exact ih exited
  | @call p i imp hf imported chosen safe rest ih =>
    have ok := safe store (ls.values.take imp.params.length).reverse
    cases invoked : hf.invoke store (ls.values.take imp.params.length).reverse with
    | Return results last =>
      apply ih (time := time+1) (store := last) (ls := {ls with
        values := results.take imp.results.length ++ ls.values.drop imp.params.length})
      rw [atTime_succ, reached]
      simp only [returnMachine, targetStepWithTerminal, imported, Wasm.execOne.eq_def,
        Wasm.run.eq_def, chosen, invoked]
    | Trap last msg =>
      rw [invoked] at ok
      refine ⟨time+1, classifyHeapTrap (viewEvents id) fallback time last, ?_,
        no_shortage ordinary ok⟩
      rw [atTime_succ, reached]
      simp only [returnMachine, targetStepWithTerminal, imported, Wasm.execOne.eq_def,
        Wasm.run.eq_def, chosen, invoked]
    | Throw last tag xs =>
      refine ⟨time+1, .goesWrong store.host.runtime.trace, ?_, by intro _ _ _ eq; cases eq⟩
      rw [atTime_succ, reached]
      simp only [returnMachine, targetStepWithTerminal, imported, Wasm.execOne.eq_def,
        Wasm.run.eq_def, chosen, invoked]

open private split_program from FirTalos.HostedContinuation
open private Elided.lower from FirTalos.HostedContinuation
open private return_compiled from FirTalos.HostedReturn
open private split_read from FirTalos.HostedReads
open private Push scalar_shape from FirTalos.HostedConstants
open private literal_compiled from Fir.Compiler.HeapLiterals

variable {src : Fir.Wasm.Module} {target : AdaptedModule} {spell : Name → String}
  {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
  {code : List Fir.Wasm.Instruction} {ctx : Fir.Wasm.Context}
  {count cost : Nat} {body : Spec.Code} {op : RuntimeOp} {hf : Wasm.HostFn Host}

private theorem ReadOp.safe (read : ReadOp op)
    (selected : FirTalos.Concrete.hostFn? op = some hf) : PlainInvoke hf := by
  cases read with
  | object => cases selected; exact objectProj_safe _
  | usize => cases selected; exact usizeProj_safe _
  | shared => cases selected; exact isShared_safe
  | scalar =>
    simp only [FirTalos.Concrete.hostFn?] at selected
    split at selected <;> cases selected
    exact scalarProj_safe _ _ _
  | unbox k =>
    simp only [FirTalos.Concrete.hostFn?, Option.map_eq_some_iff] at selected
    obtain ⟨_,_,rfl⟩ := selected
    exact unbox_safe _

private theorem ReadBody.physical (chain : ReadBody body count cost)
    (compiled : compileCode ctx body = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts) :
    ReadCode target.wasmModule hosts.env (program ++ outer) := by
  induction chain generalizing ctx code program with
  | done x =>
    rw [return_compiled compiled] at emitted
    simp only [instructions, instruction, bind, Except.bind, pure, Except.pure] at emitted
    cases found : findFVar? (fn.params.toList ++ fn.locals.toList) x with
    | none => simp [found, throw] at emitted
    | some i =>
      simp only [found, Except.ok.injEq] at emitted
      subst program
      exact .load i .ret
  | join params _ _ ih =>
    obtain ⟨i,k,last,rest,_,_,body,tail,rfl⟩ := forward_adapt params compiled emitted
    exact .jump i k (ih body tail)
  | persistent skip _ ih =>
    rw [Elided.lower skip] at compiled
    exact ih compiled emitted
  | @literal d lit _ _ _ rhs scalar _ ih =>
    obtain ⟨value,rest,head,last,rfl⟩ := compileCode_let_inv compiled
    obtain ⟨first,tail,pre,post,rfl⟩ := split_program emitted
    obtain ⟨k,_,_,rfl⟩ := literal_compiled rhs head
    have inline : ∃ v, Spec.literal (#[] : Spec.Heap .bits32) lit = .ok (#[],v) := by
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ => exact ⟨_,rfl⟩
    obtain ⟨_,val⟩ := inline
    obtain ⟨i,inst,c,_,_,_,rfl,push⟩ := scalar_shape (fun _ => none) scalar val pre
    rw [List.append_assoc]
    generalize physicalOfLane c.toLaneValue = lane at push
    cases push with
    | i32 => exact .i32 _ (.save i (ih last post))
    | i64 => exact .i64 _ (.save i (ih last post))
  | ctor rhs tag bound _ _ ih =>
    obtain ⟨value,rest,head,last,rfl⟩ := compileCode_let_inv compiled
    obtain ⟨first,tail,pre,post,rfl⟩ := split_program emitted
    obtain ⟨k,rfl⟩ := enum_compiled rhs head
    obtain ⟨id,dest,called,_,rfl⟩ := adapted_call_set pre
    obtain ⟨imp,imported,chosen,_,_⟩ := resolved_call
      (hf := allocCtorFn _ #[] k) adapted resolved called rfl
    exact .call imported chosen (enum_safe tag bound k) (.save dest (ih last post))
  | read kind _ ih =>
    obtain ⟨value,rest,head,last,rfl⟩ := compileCode_let_inv compiled
    obtain ⟨first,tail,pre,post,rfl⟩ := split_program emitted
    obtain ⟨x,op,read,rfl⟩ := kind.lower head
    obtain ⟨ld,callSet,load,cs,rfl⟩ := split_read pre
    obtain ⟨id,dest,called,_,rfl⟩ := adapted_call_set cs
    obtain ⟨si, found, key⟩ := runtimeImport_at_of_callIndex called
    obtain ⟨host, _, picked, _⟩ := resolveHosts_runtime_at resolved found key
    obtain ⟨imp, imported, chosen, _, _⟩ := resolved_call adapted resolved called picked
    simp only [instructions, instruction, bind, Except.bind, pure, Except.pure] at load
    cases idx : findFVar? (fn.params.toList ++ fn.locals.toList) x with
    | none => simp [idx, throw] at load
    | some i =>
      simp only [idx, Except.ok.injEq] at load
      subst ld
      simp only [List.cons_append, List.nil_append]
      exact .load i (.call imported chosen (read.safe picked) (.save dest (ih last post)))


open Fir.Compiler.Primitives
variable {mod : Spec.Module} {entry : Name} {entries : Array Name}
  {decl : Spec.Decl} {init : TargetInit}

/-- All initial memories, locals and cursors are allowed. A read may
fail, but the emitted code can only report an ordinary trap or stop. -/
theorem ReadBody.noExhaustion (chain : ReadBody body count cost)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular) (isCode : decl.value = .code body)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt)) (tr w ev) :
    ¬ (hostedModel services).Behaves tgt art.artifact art.exportSymbol init (.exhausted tr w ev) := by
  obtain ⟨_,_,f,selected,translated⟩ := compiled_function art
  have lower := chain.lowered art accepted found regular isCode
  have unique := checkedModule_declarationParams_nodup accepted.start.1 found
  obtain ⟨_,compiled⟩ := regular_lower unique isCode lower
  unfold FirTalos.function at translated
  cases prog : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
      art.exportSymbol.symbolicFunction.body with
  | error => simp [prog, bind, Except.bind] at translated
  | ok code =>
    simp [prog, bind, Except.bind, pure, Except.pure] at translated
    let store := entryStore art.artifact init (services.externals tgt)
    have physical := chain.physical (outer :=
      functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction)
      compiled prog art.artifact.adaptedFromSource resolved
    have entry : ReadCode art.artifact.adapted.wasmModule hosts.env f.body := by
      subst f
      exact physical
    obtain ⟨_,b,terminal,ok⟩ := entry.ends (time := 0) (store := store)
      (ls := entryLocals f init) (initial := entryFrame store f init) (cache := fun _ => init.state.caches) ordinary rfl
    rw [hostedModel.behaves_empty services tgt art resolved empty,
      localBehaves_iff_terminal resolved selected terminal]
    cases b with
    | exhausted t z e => exact False.elim (ok t z e rfl)
    | reacts events =>
      intro eq
      simp only [filterMapEvents] at eq
      split at eq <;> contradiction
    | _ => intro eq; cases eq


end FirTalos.HostedSteps

import FirBlueprint.Targets.ScalarRouting.Runs

/-!
# What is saved at a code boundary

Only call frames count towards call depth. The validated focus also
identifies the current local values and lets us reason about the active
code with the caller stacks removed.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)

namespace Fir.Scalar

def binds (fs : List Frame) : Nat :=
  (fs.filter fun f => match f with | .bind .. => true | _ => false).length

def isCall : StructuredWasmFrame → Bool
  | .call .. => true
  | _ => false

def depth (fs : List StructuredWasmFrame) : Nat := (fs.filter isCall).length

private theorem labels {n r below rest} :
    (List.replicate n (.label r below rest)).filter isCall = [] := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [List.replicate_succ, isCall, ih]

theorem callDepth {p sym target hosts result expected src dst}
    (stack : ConcreteStructuredSupportedFrameStack p sym target hosts result expected src dst) :
    depth dst = binds src := by
  unfold depth binds
  have casesEmpty : ∀ a b n, (structuredWasmCaseLabels a b n).filter isCall = [] := by
    rintro a b (_|n)
    · rfl
    · simp [structuredWasmCaseLabels, isCall]
  induction stack <;>
    first
    | rfl
    | (simp only [List.filter_append, casesEmpty, labels, List.nil_append, List.filter_cons, isCall]
       simp [*])

variable {p : ImpureProgram} {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {root : AbiKind} {impl : ExternalImpl}
  {w : RefinementWitness} {s : MachineState} {t : StructuredWasmState Host}

structure CodeView (p : ImpureProgram) (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (impl : ExternalImpl) (w : RefinementWitness)
    (s : MachineState) (t : StructuredWasmState Host) : Prop where
  calls : depth t.frames = binds s.frames
  clear : t.store.host.failure? = none
  locals : ∃ l body fn, fn ∈ sym.functions ∧ t.control = .running l body ∧
    EnvLocalsRelated w (functionBindings fn) s.env l
  isolate : ∃ result, ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl result w
    {s with frames := []} {t with frames := []}

/-- When isolating the activation its result kind becomes the root result
kind. Both stacks become empty, including any case labels. The paired states retain the exact
current resources, validation, store, runtime and witness. -/
theorem atCode {code}
    (paired : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt p sym target hosts impl root w s t)
    (active : s.control = .code code) :
    CodeView p sym target hosts impl w s t := by
  cases paired with
  | code atResult rel _ =>
    rename_i ctx fnCode fn spec labels entryRt rt entrySt st entryW result caller
      facts remaining env sourceCode locals body _
    let f := rel.core.core.focus
    refine ⟨callDepth rel.frames.supported, ?_, ?_, result, withoutCallers atResult rel⟩
    · rw [f.targetStoreEq]
      exact f.stateRelated.2.1
    · rw [f.sourceEnvEq]
      exact ⟨_, _, _, Array.mem_of_getElem? spec.sourceFunctionFound, f.targetControlEq,
        f.stateRelated.2.2⟩
  | directReady r _ | saturatedReady r _ | lazyReady r _ | externalReady r _ =>
    have bad := r.core.ready.sourceControlEq
    rw [active] at bad
    cases bad
  | externalBind r _ =>
    have bad := r.core.bindFocus.sourceControlEq
    rw [active] at bad
    cases bad
  | returned r _ =>
    have bad := r.yielded.sourceControlEq
    rw [active] at bad
    cases bad

theorem physicalWord {k v x} (rel : PhysicalValueRel w k v (.scalar (.uint64 x))) :
    v = .i64 x := by
  cases rel <;> rename_i rel <;> cases rel
  rfl

theorem physicalByte {k v x} (rel : PhysicalValueRel w k v (.scalar (.uint8 x))) :
    v = .i32 (UInt32.ofNat x.toNat) := by
  cases rel <;> rename_i rel <;> cases rel
  case uint8 eq => rw [eq]

theorem local64 {l bs x id env₀}
    (env : EnvLocalsRelated w bs env₀ l)
    (lookupX : lookup env₀ id = some (.scalar (.uint64 x))) :
    ∃ i, FirTalos.findFVar? bs id = some i ∧ l.get i = some (.i64 x) := by
  obtain ⟨i, _, _, index, _, found, holds⟩ := env lookupX
  rw [physicalWord holds] at found
  exact ⟨i, index, found⟩

theorem local8 {l bs x id env₀}
    (env : EnvLocalsRelated w bs env₀ l)
    (lookupX : lookup env₀ id = some (.scalar (.uint8 x))) :
    ∃ i, FirTalos.findFVar? bs id = some i ∧ l.get i = some (.i32 (UInt32.ofNat x.toNat)) := by
  obtain ⟨i, _, _, index, _, found, holds⟩ := env lookupX
  rw [physicalByte holds] at found
  exact ⟨i, index, found⟩

end Fir.Scalar

module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.HostedClosureMatches
public import FirTalos.Binary.RuntimeOperations
import all FirTalos.Binary.HostedClosureMatches

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.Endless FirTalos.Resident.Reuse
open private NotExhaustedErr readLiveHeader_not_exhausted notExhaustedErr_ofMemory
  writeLiveHeader_not_exhausted from FirTalos.Binary.HostedClosureMatches

/-- The placed resolver for `.closureMatches` installs the concrete reusing implementation. -/
theorem reusingFn?_closureMatches_eq (function : Lean.Name) (arity fixed : Nat) :
    reusingFn? (.closureMatches function arity fixed) =
      some { closureMatchesFn function arity fixed with
        invoke := closureMatchesReuse function arity fixed } := by
  simp [FirTalos.Concrete.reusingFn?, FirTalos.Concrete.hostFn?,
    FirTalos.Concrete.reuseStep?]

/-- Recover the exact concrete reusing `.closureProj` host from its resolver entry. -/
theorem reusingFn?_closureProj_of_some
    {function : Lean.Name} {arity fixed index : Nat} {result : AbiKind}
    {hf : Wasm.HostFn FirTalos.Concrete.Host}
    (h : reusingFn? (.closureProj function arity fixed index result) = some hf) :
    hf = { closureProjFn function arity fixed index result with
      invoke := closureProjReuse function arity fixed index result } := by
  simp only [FirTalos.Concrete.reusingFn?, FirTalos.Concrete.hostFn?,
    FirTalos.Concrete.reuseStep?] at h
  split at h
  · simp only [Option.map_some, Option.some.injEq] at h
    cases h
    rfl
  · cases h

private theorem finish_safe {heap : MemoryState} {w : Word32} {e : ConcreteError}
    (failed : finishApplicationIn (heap, heap.released) w = .error e) :
    NotExhaustedErr e := by
  unfold finishApplicationIn at failed
  cases live : heap.readLiveHeader w with
  | error err =>
    simp only [live, liftMemory, Bind.bind, Except.bind, Except.error.injEq] at failed
    subst failed
    exact notExhaustedErr_ofMemory (readLiveHeader_not_exhausted live)
  | ok hdr =>
    simp only [live, liftMemory, Bind.bind, Except.bind] at failed
    split at failed
    · cases failed
    unfold deleteIn at failed
    cases del : deleteObject heap w with
    | ok => simp [del, Except.map] at failed
    | error err =>
      simp only [del, Except.map, Except.error.injEq] at failed
      subst failed
      unfold deleteObject at del
      split at del
      · cases del
      split at del
      · simp only [live, liftMemory, Bind.bind, Except.bind] at del
        split at del
        · cases del; constructor <;> (intro _ h; cases h)
        · exact writeLiveHeader_not_exhausted del
      · cases del; constructor <;> (intro _ h; cases h)

private theorem project_safe {app : ClosureApplication} {w : Word32} {fn : Name}
    {arity fixed index : Nat} {kind : AbiKind} {e : ConcreteError}
    (failed : app.project w fn arity fixed index kind = .error e) :
    NotExhaustedErr e := by
  unfold ClosureApplication.project at failed
  repeat' first | split at failed | cases failed
  all_goals constructor <;> (intro _ h; cases h)

private theorem projectionReuse_trap {fn : Name} {arity fixed index : Nat} {kind : AbiKind}
    {a a' : Store Host} {args : List Value} {msg : String}
    (ran : closureProjReuse fn arity fixed index kind a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  have safeTrap (st : Store Host) (e : ConcreteError) (safe : NotExhaustedErr e)
      (h : trap st (.runtime e.toTrap) = .Trap a' msg) : ¬ HostedExhausted a' := by
    simp only [trap, Wasm.HostResult.Trap.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rintro (⟨r, h⟩ | ⟨w, h⟩)
    · exact safe.1 r (HostFailure.runtime.inj (Option.some.inj h))
    · exact safe.2 w (HostFailure.runtime.inj (Option.some.inj h))
  unfold closureProjReuse at ran
  dsimp only at ran
  split at ran
  · split at ran
    · split at ran
      · split at ran
        · split at ran
          · cases ran
          · next err failure => exact safeTrap _ err (finish_safe failure) ran
        · cases ran
      · next err failure => exact safeTrap _ err (project_safe failure) ran
    · exact safeTrap _ (.target .closureMetadataMismatch) (by constructor <;> (intro _ h; cases h)) ran
  all_goals
    simp only [trap, Wasm.HostResult.Trap.injEq] at ran
    obtain ⟨rfl, _⟩ := ran
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

theorem placed_closureProj_hostedStoreRel_trap
    {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {l arity fixed index fuel : Nat} {kind : AbiKind} {fn : Name}
    {srcImp : Fir.Wasm.Import} {imp : ImportDecl}
    {a a' : Store Host} {s : Locals} {msg : String}
    (hostsOk : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.closureProj fn arity fixed index kind))
    (trapped : execOne fuel hosted.adapted.wasmModule a s (.call l) hosts.env = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  obtain ⟨hf, selected, host, _, _, _⟩ := host_runtime_at_strict hostsOk hImp hSrc hKey
  have eq := reusingFn?_closureProj_of_some selected
  subst hf
  cases fuel with
  | zero => rw [execOne.eq_def] at trapped; cases trapped
  | succ fuel =>
    rw [execOne_call_eq] at trapped
    split at trapped
    case h_2 st msg' ran =>
      cases trapped
      simp only [Wasm.run, hImp, host] at ran
      split at ran
      case h_2 st' msg'' invoked =>
        cases ran
        rcases strict_trap invoked with rfl | ⟨_, raw⟩
        · exact hostedExhausted_not_refused a
        · exact projectionReuse_trap (fn := fn) (arity := arity) (fixed := fixed)
            (index := index) (kind := kind) raw
      all_goals cases ran
    all_goals cases trapped

end FirTalos.Linking

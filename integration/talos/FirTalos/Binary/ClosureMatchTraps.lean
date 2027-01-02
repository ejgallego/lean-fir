module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.HostedClosureMatches
public import FirTalos.Binary.RuntimeOperations
import all FirTalos.Binary.HostedClosureMatches

/-! A match under the list allocator can reject an unfinished application
or write a live header. Neither adds an exhaustion outcome. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.Endless FirTalos.Resident.Reuse
open private NotExhaustedErr readClosureMetadata_not_exhausted writeLiveHeader_not_exhausted
  from FirTalos.Binary.HostedClosureMatches

private theorem begin_failure {heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {w : Word32} {e : ConcreteError}
    (failed : beginApplicationIn (heap, heap.released) dispatch descriptors w = .error e) :
    takeClosureApplication heap dispatch descriptors w = .error e ∨ NotExhaustedErr e := by
  unfold beginApplicationIn at failed
  simp only [Bind.bind, Except.bind] at failed
  cases md : readClosureMetadata heap dispatch descriptors w with
  | error err =>
    rw [md] at failed
    cases failed
    exact .inr (readClosureMetadata_not_exhausted md)
  | ok m =>
    rw [md] at failed
    cases take : takeClosureApplication heap dispatch descriptors w with
    | error err =>
      simp only [take, Except.error.injEq] at failed
      exact .inl (congrArg Except.error failed)
    | ok taken =>
      obtain ⟨after, app⟩ := taken
      simp only [take, pure, Except.pure] at failed
      split at failed
      · cases failed
      split at failed
      · cases failed
      split at failed
      · next err eq => cases failed; exact .inr (writeLiveHeader_not_exhausted eq)
      · cases failed

private theorem matchReuse_trap {fn : Name} {arity fixed : Nat}
    {a a' : Store Host} {args : List Value} {msg : String}
    (ran : closureMatchesReuse fn arity fixed a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  have original : closureMatchesStep fn arity fixed a args = .Trap a' msg → ¬ HostedExhausted a' :=
    fun h => closureMatchesFn_not_hostedExhausted fn arity fixed h
  unfold closureMatchesStep at original
  unfold closureMatchesReuse at ran
  dsimp only at original ran
  split at ran
  · next bits =>
    dsimp only at original
    split at ran
    · next matched tested =>
      rw [tested] at original
      split at ran
      · cases ran
      · next matchedNe =>
        simp only [matchedNe] at original
        split at ran
        · simp only [trap, Wasm.HostResult.Trap.injEq] at ran
          obtain ⟨rfl, _⟩ := ran
          rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
        · split at ran
          · cases ran
          · next err failure =>
            rcases begin_failure failure with take | safe
            · rw [take] at original
              exact original ran
            · simp only [trap, Wasm.HostResult.Trap.injEq] at ran
              obtain ⟨rfl, _⟩ := ran
              rintro (⟨r, h⟩ | ⟨w, h⟩)
              · exact safe.1 r (HostFailure.runtime.inj (Option.some.inj h))
              · exact safe.2 w (HostFailure.runtime.inj (Option.some.inj h))
    · next err tested => rw [tested] at original; exact original ran
  all_goals
    simp only [trap, Wasm.HostResult.Trap.injEq] at ran
    obtain ⟨rfl, _⟩ := ran
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

theorem placed_closureMatches_hostedStoreRel_trap
    {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {l arity fixed fuel : Nat} {fn : Name}
    {srcImp : Fir.Wasm.Import} {imp : ImportDecl}
    {a a' : Store Host} {s : Locals} {msg : String}
    (hostsOk : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.closureMatches fn arity fixed))
    (trapped : execOne fuel hosted.adapted.wasmModule a s (.call l) hosts.env = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  obtain ⟨hf, selected, host, _, _, _⟩ := host_runtime_at_strict hostsOk hImp hSrc hKey
  change some { closureMatchesFn fn arity fixed with invoke := closureMatchesReuse fn arity fixed } =
    some hf at selected
  cases selected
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
        · exact matchReuse_trap (fn := fn) (arity := arity) (fixed := fixed) raw
      all_goals cases ran
    all_goals cases trapped

end FirTalos.Linking

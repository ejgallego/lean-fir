import FirTalos.Binary.Outside.ScreenRuns

/-!
# Bounded runs with no panic events

The bounded host checks memory, then the auxiliary environment checks
the returned trace. Each check succeeds on the actual next store by
the corresponding prefix invariant.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Wasm Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Concrete Headroom
open private bounded_step clean_run from FirTalos.Binary.RuntimeHeadroomTransfer

variable {m : Wasm.Module} {env : HostEnv Host} {ordinary : Nat → Prop} {cache : CacheProjection}
  {fallback : Nat → Store Host → HostedOutcome} {s t x : StructuredWasmState Host} {i k : Nat}
variable {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts} {n : Wasm.Module} {T : Table}
  {R : Store Host → Store Unit → Prop} {init : TargetInit} {slots : List Lean.Name} {tgt : TargetOracle}
open private guarded_step from FirTalos.Binary.JointIdle

theorem screened_step {allow : TraceCheck} {y : StructuredWasmState Host} {b : StructuredWasmState Unit} (rel : Related T m R x b)
    (step : StructuredWasmStep m env x y) (good : allow (hostedTrace y)) :
    StructuredWasmStep m (screen env allow) x y := by
  cases step with
  | @atomic fuel _ _ _ _ _ _ _ atomic executed =>
    obtain ⟨_, _, _⟩ := b
    obtain ⟨_, _, ctrl, _⟩ := rel
    cases ctrl with
    | running _ code =>
      cases code with
      | plain p _ =>
        apply StructuredWasmStep.atomic (fuel := fuel) atomic
        cases p <;> cases fuel <;> rw [execOne.eq_def] at executed ⊢ <;> exact executed
      | _ => exact atomic.elim
  | @importedCall fuel l imp a a' ls ls' _ _ imported executed =>
    apply StructuredWasmStep.importedCall (fuel := fuel) imported
    change allow a'.host.runtime.trace at good
    cases at_ : env.funcs[l]? with
    | none =>
      cases fuel with
      | zero => rw [execOne.eq_def] at executed; cases executed
      | succ fuel =>
        rw [execOne_call_eq] at executed
        simp only [Wasm.run, imported, at_] at executed
        cases executed
    | some f =>
      obtain ⟨_, inv, _⟩ := execOne_host imported at_ executed
      cases fuel with
      | zero => rw [execOne.eq_def] at executed; cases executed
      | succ fuel =>
        rw [execOne_call_eq] at executed ⊢
        simpa only [Wasm.run, imported, screen_row at_ allow, at_, screenFn, inv, good, ↓reduceIte] using executed
  | enterCall h g => exact .enterCall h g
  | enterIffThen h => exact .enterIffThen h
  | enterIffElse => exact .enterIffElse
  | enterBlock => exact .enterBlock
  | enterLoop => exact .enterLoop
  | leaveLabel => exact .leaveLabel
  | leaveLoop => exact .leaveLoop
  | leaveCall => exact .leaveCall
  | beginBreak => exact .beginBreak
  | breakLabelZero => exact .breakLabelZero
  | breakLabelSucc => exact .breakLabelSucc
  | breakLoopZero => exact .breakLoopZero
  | breakLoopSucc => exact .breakLoopSucc
  | beginReturn => exact .beginReturn
  | returnLabel => exact .returnLabel
  | returnLoop => exact .returnLoop
  | returnCall => exact .returnCall
  | haltFallthrough => exact .haltFallthrough
  | haltReturn => exact .haltReturn

/-- A clean bounded hosted run rules out binary exhaustion. -/
theorem bounded_no_exhaust_screen {b : StructuredWasmState Unit} {o : Observer Observed RawTargetResult}
    {d : RawTargetBehavior}
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (link : Linked T hosted.adapted.wasmModule n (idleEnv ordinary (screen (boundedEnv hosts.env))) R (shows o)
      (fun _ => False) (fun _ => False))
    (emitted : Emitted n) (entry : Related T hosted.adapted.wasmModule R s b) (fit : Fits b)
    (noFull : ∀ {s t}, R s t → ¬ o.full t)
    (noReturn : ∀ {s t vs tr w e}, R s t → o.returned t vs ≠ .exhausted tr w e)
    (enough : ∀ i x, atTime (returnMachine cache (hostedServices.trap tgt) hosted.adapted.wasmModule hosts.env) s i =
      .inr x → Supplied hosted.adapted.wasmModule x)
    (bound : ∀ i, Bounded (atTime (returnMachine cache (hostedServices.trap tgt)
      hosted.adapted.wasmModule hosts.env) s i))
    (idle : IdleRun hosted.adapted.wasmModule hosts.env ordinary cache (hostedServices.trap tgt) s)
    (clean : CleanRun hosted.adapted.wasmModule hosts.env cache (hostedServices.trap tgt) s)
    (binary : o.Runs n b d) : ∀ tr w e, d ≠ .exhausted tr w e := by
  obtain ⟨out, run⟩ := HostedRuntimeLaws.resolvedHostedTraceRuns_total
    (terminal := readReturn cache)
    (classifyTrap := classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
    hosted.adaptedFromSource resolved s
  obtain ⟨safe, ordinary_⟩ := clean_run bound run
  refine not_exhausted_of_leg (p := hostedIdeal cache (hostedServices.trap tgt))
    (env := hosts.env) (c := out) entry fit ?_ noFull noReturn run safe ordinary_ binary
  intro i x y z atX here next
  have fitNext := bound (i+1)
  rw [atTime_succ, ← hostedIdeal_step_eq, atX] at fitNext
  change (hostedIdeal cache (hostedServices.trap tgt)).step _ _ i x = .inr y at next
  simp only [next] at fitNext
  have good := clean (i+1) y (by
    rw [atTime_succ, ← hostedIdeal_step_eq, atX]
    exact next)
  rcases link.leg emitted here (enough i x atX)
      (guarded_step here.related (idle i x atX)
        (screened_step here.related (bounded_step here.related (targetStepWithTerminal_sound next) fitNext) good)) with leg | out
  · exact leg
  · obtain ⟨_, _, _, _, _, impossible, _⟩ := out
    exact impossible.elim

end FirTalos.Linking.Joint

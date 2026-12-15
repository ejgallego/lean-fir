import FirBlueprint.Targets.PapFuelMatcher
import FirBlueprint.Targets.PapFuelStore
import FirBlueprint.Targets.PapResumeRank

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets


variable {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function} {labels : LabelContext}
  {m : Wasm.Module} {spec : Wasm.HostSpec Host} {initial final : Wasm.Store Host}
  {closureId : FVarId} {ci : Nat} {addr : Word32} {host : Wasm.HostEnv Host}
  {locals updated : Wasm.Locals}

local notation "Candidate" => ClosureCandidateCase sm sf labels m spec initial closureId ci addr

/-- A sharp interpreter bound. The outcome at the threshold persists at every
larger fuel. Every smaller budget exhausts the interpreter. -/
def ExecThreshold (m : Wasm.Module) (host : Wasm.HostEnv Host)
    (st : Wasm.Store Host) (locals : Wasm.Locals) (code : Wasm.Program)
    (limit : Nat) (out : Wasm.Continuation Host) : Prop :=
  ∀ fuel, Wasm.exec fuel m st locals code host =
    if limit ≤ fuel then out else .OutOfFuel

private theorem exec_localGet_cons
    {α : Type} {m : Wasm.Module} {env : Wasm.HostEnv α}
    {st : Wasm.Store α} {s : Wasm.Locals} {i : Nat} {v : Wasm.Value}
    {rest : Wasm.Program} {f : Nat}
    (hGet : s.get i = some v) :
    Wasm.exec (f + 1) m st s (.localGet i :: rest) env =
      Wasm.exec (f + 1) m st { s with values := v :: s.values } rest env := by
  simp only [Wasm.exec, Wasm.execOne.eq_def, hGet]

private def exitTest (locals : Wasm.Locals) : Wasm.Continuation Host → Wasm.Continuation Host
  | .Break 0 st s | .Fallthrough st s => .Fallthrough st { s with values := locals.values }
  | .Break (k + 1) st s => .Break k st s
  | other => other

private theorem exec_test (c : Candidate) (cs : List Candidate)
    (read : locals.get ci = some (.i32 (UInt32.ofNat addr.value)))
    (hosts : host.Satisfies m spec) (f : Nat) :
    Wasm.exec (f + 1) m initial locals (resolvedClosureCandidateChain (c :: cs)) host =
      exitTest locals (Wasm.exec f m c.nextStore locals
        (if c.matched ≠ 0 then c.targetBody else resolvedClosureCandidateChain cs) host) := by
  change Wasm.exec (f + 1) m initial locals
    [.localGet ci, .call c.matcherIndex, .iff 0 0 c.targetBody (resolvedClosureCandidateChain cs)] host = _
  rw [exec_localGet_cons read, Wasm.exec_call_cons]
  simp only [closureCandidate_run_matcher c hosts]
  rw [Wasm.exec_iff_cons (c := c.matched) (vs := locals.values) rfl]
  simp only [Wasm.exec, List.take_zero, List.drop_zero, List.nil_append]
  cases Wasm.exec f m c.nextStore locals
      (if c.matched ≠ 0 then c.targetBody else resolvedClosureCandidateChain cs) host with
  | Break n _ _ => cases n <;> rfl
  | _ => rfl

private theorem exec_test_threshold (c : Candidate) (cs : List Candidate)
    (read : locals.get ci = some (.i32 (UInt32.ofNat addr.value)))
    (hosts : host.Satisfies m spec)
    {limit : Nat} {out : Wasm.Continuation Host}
    (inner : ExecThreshold m host c.nextStore locals
      (if c.matched ≠ 0 then c.targetBody else resolvedClosureCandidateChain cs) limit out)
    (same : exitTest locals out = out) :
    ExecThreshold m host initial locals (resolvedClosureCandidateChain (c :: cs)) (limit + 1) out := by
  intro f
  cases f with
  | zero =>
    rw [ite_eq_right (by omega)]
    simp only [resolvedClosureCandidateChain, List.foldr_cons, Wasm.exec, Wasm.execOne.eq_def]
  | succ f =>
    rw [exec_test c cs read hosts f, inner]
    simp only [Nat.add_le_add_iff_right]
    split
    · exact same
    · rfl

private theorem exec_failed_prefix (before tail : List Candidate)
    (read : locals.get ci = some (.i32 (UInt32.ofNat addr.value)))
    (hosts : host.Satisfies m spec) (clear : clearFailure initial = initial)
    (miss : ∀ c ∈ before, c.matched = 0)
    {limit : Nat} {out : Wasm.Continuation Host}
    (inner : ExecThreshold m host initial locals (resolvedClosureCandidateChain tail) limit out)
    (same : exitTest locals out = out) :
    ExecThreshold m host initial locals (resolvedClosureCandidateChain (before ++ tail))
      (limit + before.length) out := by
  induction before with
  | nil => exact inner
  | cons c cs ih =>
    rw [List.cons_append, List.length_cons, ← Nat.add_assoc]
    apply exec_test_threshold c _ read hosts _ same
    have zero := miss c List.mem_cons_self
    rw [closureCandidate_nextStore_eq_of_matched_zero c zero clear, ite_eq_right (by simp [zero])]
    exact ih fun d hd => miss d (List.mem_cons_of_mem _ hd)

/-- No candidate succeeds. Even the final unreachable instruction
needs a positive budget, and no continuation can mask the trap. -/
theorem exec_all_miss (cs : List Candidate)
    (read : locals.get ci = some (.i32 (UInt32.ofNat addr.value)))
    (hosts : host.Satisfies m spec) (clear : clearFailure initial = initial)
    (miss : ∀ c ∈ cs, c.matched = 0) (rest : Wasm.Program) :
    ExecThreshold m host initial locals (resolvedClosureCandidateChain cs ++ rest)
      (cs.length + 1) (.Trap initial "unreachable") := by
  have empty : ExecThreshold m host initial locals
      (resolvedClosureCandidateChain ([] : List Candidate)) 1 (.Trap initial "unreachable") := by
    intro fuel
    cases fuel <;> simp [resolvedClosureCandidateChain, Wasm.exec, Wasm.execOne.eq_def]
  have result := exec_failed_prefix cs [] read hosts clear miss empty rfl
  rw [List.append_nil, Nat.add_comm] at result
  intro f
  rw [exec_append, result]
  by_cases enough : cs.length + 1 ≤ f <;> simp only [enough, ↓reduceIte]

/-- Each test, including the successful one, raises the depth of the
selected body's execution by one. The suffix is never visited. -/
theorem exec_first_match (cs before : List Candidate) (c : Candidate)
    (suffix : List Candidate) (split : cs = before ++ c :: suffix)
    (read : locals.get ci = some (.i32 (UInt32.ofNat addr.value)))
    (hosts : host.Satisfies m spec) (clear : clearFailure initial = initial)
    (miss : ∀ d ∈ before, d.matched = 0) (hit : c.matched = 1)
    {limit : Nat} (body : ExecThreshold m host c.nextStore locals c.targetBody
      limit (.Fallthrough final updated))
    (same : updated.values = locals.values) :
    ExecThreshold m host initial locals (resolvedClosureCandidateChain cs)
      (testedCount cs + limit) (.Fallthrough final updated) := by
  rw [split, testedCount_append_cons_of_prefix_zero _ _ _ miss (by simp [hit]),
    show before.length + 1 + limit = limit + 1 + before.length by omega]
  have reset : exitTest locals (.Fallthrough final updated) = .Fallthrough final updated := by
    simp [exitTest, ← same]
  apply exec_failed_prefix before _ read hosts clear miss _ reset
  apply exec_test_threshold c _ read hosts _ reset
  simpa only [ite_eq_left (show c.matched ≠ 0 by simp [hit])] using body


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

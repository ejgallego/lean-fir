import FirBlueprint.Targets.ResidentArithZeroImportExecution

open FirBlueprint.Contracts.ArithFragment Fir.Wasm.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ResidentArithZeroImport

/-- Arithmetic hosts may record events in the store. Only their returned
operand lanes are shared with the resident implementation. -/
structure Imported (table : List CallRow) (m : Wasm.Module) (env : Wasm.HostEnv α) : Prop where
  literal : ∀ {i n : Nat}, table[i]? = some (.literal n) → n ≤ maxImmediatePayload →
    ∀ (s : Wasm.Store α) vs, Wasm.TerminatesWith env m i s vs
      (fun _ result => result = .i32 (word n) :: vs)
  arithmetic : ∀ {i dst : Nat} {op : NatOperation}, table[i]? = some (.arithmetic op dst) →
    ∀ (s : Wasm.Store α) a b, a ≤ maxImmediatePayload → b ≤ maxImmediatePayload →
      resultFits op a b → ∀ rest, Wasm.TerminatesWith env m i s (.i32 (word b) :: .i32 (word a) :: rest)
        (fun _ vs => vs = .i32 (resultWord op a b) :: rest)
  user : ∀ {i dst : Nat} {fn : Wasm.Function}, table[i]? = some (.localFunction fn dst) →
    m.imports[i]? = none ∧ m.funcs[i - m.imports.length]? = some fn

theorem wp_withHostImports {table : List CallRow} {m : Wasm.Module} {env : Wasm.HostEnv α}
    (imports : Imported table m env) {p : Wasm.Program} {l : Wasm.Locals} {out : List Wasm.Value}
    (run : ImmediateExecution table p l out) (s : Wasm.Store α)
    (Q : Wasm.Assertion α) (returned : ∀ final, Q (.Return final out)) :
    Wasm.wp m p Q s l env := by
  induction run generalizing s Q with
  | ret => exact Wasm.wp_ret_cons.mpr (returned s)
  | get read _ ih => simpa only [Wasm.wp_localGet_cons, read] using ih s Q returned
  | set stack write _ ih => simpa only [Wasm.wp_localSet_cons, stack, write] using ih s Q returned
  | const _ ih => exact Wasm.wp_const_cons.mpr (ih s Q returned)
  | eq stack _ ih => simpa only [Wasm.wp_eq_cons, stack] using ih s Q returned
  | branch stack _ ih =>
    apply Wasm.wp_iff_cons stack
    apply ih
    exact returned
  | literal row small _ ih =>
    apply Wasm.wp_call_tw (imports.literal row small s _)
    rintro next _ rfl
    exact ih next Q returned
  | @arithmetic _ rest _ _ _ _ _ _ _ row stack left right fits _ ih =>
    have tw := imports.arithmetic row s _ _ left right fits rest
    rw [← stack] at tw
    apply Wasm.wp_call_tw tw
    rintro next _ rfl
    exact ih next Q returned
  | @localCall i calleeOut tail l out fn dst row _ _ bodyIH nextIH =>
    let post := fun (_ : Wasm.Store α) vs =>
      vs = calleeOut.take fn.results.length ++ l.values.drop fn.numParams
    have tw : Wasm.TerminatesWith env m i s l.values post := by
      apply terminatesWith_of_wp_body_at (imports.user row).1 (imports.user row).2
      exact bodyIH s _ (fun _ => rfl)
    apply Wasm.wp_call_tw tw
    rintro next _ rfl
    exact nextIH next Q returned

/-- The same finite recursive execution yields the same lanes on both
modules. Host and resident stores can even use different host-state types. -/
theorem hostElimination {table : List CallRow} {before after : Wasm.Module}
    {env : Wasm.HostEnv α} (imports : Imported table before env) (installed : Installed table after)
    {i dst : Nat} {fn : Wasm.Function} (row : table[i]? = some (.localFunction fn dst))
    (args out : List Wasm.Value)
    (run : ImmediateExecution table fn.body (fn.toLocals (args.take fn.numParams).reverse) out)
    (old : Wasm.Store α) (fresh : Wasm.Store β) :
    Wasm.TerminatesWith env before i old args
      (fun _ vs => vs = out.take fn.results.length ++ args.drop fn.numParams) ∧
    Wasm.TerminatesWith Wasm.HostEnv.empty after dst fresh args (fun final vs =>
      final = fresh ∧ vs = out.take fn.results.length ++ args.drop fn.numParams) := by
  refine ⟨?_, terminatesWith_replaceHostImportsWithDefined installed row fresh args out run⟩
  apply terminatesWith_of_wp_body_at (imports.user row).1 (imports.user row).2
  exact wp_withHostImports imports run old _ (fun _ => rfl)

/-- Transport a host-side weakest precondition across relocation. Only its
successful return observation must imply the requested resident postcondition. -/
theorem wp_hostElimination {table : List CallRow} {before after : Wasm.Module}
    {env : Wasm.HostEnv α} (imports : Imported table before env) (installed : Installed table after)
    {p : Wasm.Program} {l : Wasm.Locals} {out : List Wasm.Value} (run : ImmediateExecution table p l out)
    (old : Wasm.Store α) (fresh : Wasm.Store β) {P : Wasm.Assertion α} {Q : Wasm.Assertion β}
    (original : Wasm.wp before p P old l env)
    (rel : ∀ final, P (.Return final out) → Q (.Return fresh out)) (suffix : Wasm.Program) :
    Wasm.wp after (relocate table p ++ suffix) Q fresh l Wasm.HostEnv.empty := by
  unfold Wasm.wp at original
  obtain ⟨n, spec⟩ := original
  have exactWP := wp_withHostImports imports run old
    (fun c => ∃ final, c = .Return final out) (fun final => ⟨final, rfl⟩)
  unfold Wasm.wp at exactWP
  obtain ⟨k, returned⟩ := exactWP
  obtain ⟨final, result⟩ := returned (max n k) (Nat.le_max_right ..)
  exact wp_replaceHostImportsWithDefined installed run fresh Q
    (rel final (result ▸ spec (max n k) (Nat.le_max_left ..))) suffix

/-- Any predicate on the host's returned lanes carries over to the empty
environment. The resident run additionally returns its input store. -/
theorem terminatesWith_hostElimination {table : List CallRow} {before after : Wasm.Module}
    {env : Wasm.HostEnv α} (imports : Imported table before env) (installed : Installed table after)
    {i dst : Nat} {fn : Wasm.Function} (row : table[i]? = some (.localFunction fn dst))
    (args out : List Wasm.Value)
    (run : ImmediateExecution table fn.body (fn.toLocals (args.take fn.numParams).reverse) out)
    (old : Wasm.Store α) (fresh : Wasm.Store β) {P : List Wasm.Value → Prop}
    (original : Wasm.TerminatesWith env before i old args (fun _ vs => P vs)) :
    Wasm.TerminatesWith Wasm.HostEnv.empty after dst fresh args (fun final vs => final = fresh ∧ P vs) := by
  obtain ⟨⟨n, beforeRuns⟩, ⟨k, afterRuns⟩⟩ := hostElimination imports installed row args out run old fresh
  obtain ⟨vs, st, ran, eq⟩ := beforeRuns n (Nat.le_refl n)
  have post := original.toPartiallyMeets n vs st ran
  rw [eq] at post
  refine ⟨k, fun fuel hf => ?_⟩
  obtain ⟨words, final, success, same, lanes⟩ := afterRuns fuel hf
  exact ⟨words, final, success, same, lanes ▸ post⟩

end FirBlueprint.Targets.ResidentArithZeroImport

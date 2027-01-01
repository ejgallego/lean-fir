module

public import FirTalos.Binary.DecrementRuns
public import FirTalos.HostedReadResolver
import all FirTalos.ConcreteResolver
import all Fir.Wasm.Emit.ResidentRelease

/-!
# Leaving out decrements: the hosts exist

If the module before the pass has a host function for each runtime operation, then
the module after the pass has one too.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit.ResidentRelease FirTalos.Concrete FirTalos.Correctness
open private resolveImports_cons_runtime_eq_ok resolveImports_cons_external_eq_ok
  from FirTalos.ConcreteResolver
open FirTalos.Concrete (resolveImports)

/-- Each runtime operation that this code calls has a host function. -/
inductive Hosted : List Instruction → Prop
  | nil : Hosted []
  | call {t : CallTarget} {p : List Instruction} :
      (∀ op, t = .runtime op → ConcreteRuntimeImportResolves op) → Hosted p → Hosted (.call t :: p)
  | flat {i : Instruction} {p : List Instruction} : ¬ Nested i → (∀ t, i ≠ .call t) → Hosted p → Hosted (i :: p)
  | block {b : Lean.FVarId} {c p : List Instruction} : Hosted c → Hosted p → Hosted (.block b c :: p)
  | loop {b : Lean.FVarId} {c p : List Instruction} : Hosted c → Hosted p → Hosted (.loop b c :: p)
  | ifElse {c d p : List Instruction} : Hosted c → Hosted d → Hosted p → Hosted (.ifElse c d :: p)

theorem imports_resolve {l : List Import} : ∀ {offset : Nat} {r : List FirTalos.Concrete.ResolvedHost},
    resolveImports .frontier offset l = .ok r → ∀ {i : Import} {op : RuntimeOp}, i ∈ l → i.key = .runtime op →
      ConcreteRuntimeImportResolves op := by
  induction l with
  | nil => intro _ _ _ i op h; cases h
  | cons x l ih =>
    intro offset r h i op mem key
    cases keyx : x.key with
    | runtime op' =>
      have ok := h
      simp only [resolveImports, keyx, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h
      obtain ⟨_, tail, _, _, rest, _⟩ := resolveImports_cons_runtime_eq_ok keyx ok
      obtain rfl | mem := List.mem_cons.mp mem
      · rw [keyx] at key
        cases key
        split at h
        · cases h
        split at h
        · next fn selected =>
          split at h
          · cases h
          · next shape =>
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at shape
            exact ⟨fn, selected, shape.1, shape.2⟩
        · cases h
      · exact ih rest mem key
    | external name =>
      obtain ⟨_, _, tail, _, _, _, rest, _⟩ := resolveImports_cons_external_eq_ok keyx h
      obtain rfl | mem := List.mem_cons.mp mem
      · rw [keyx] at key
        cases key
      · exact ih rest mem key

theorem import_resolves {m : Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) {i : Import} {op : RuntimeOp}
    (mem : i ∈ m.imports.toList) (key : i.key = .runtime op) : ConcreteRuntimeImportResolves op := by
  unfold FirTalos.Concrete.resolveHosts FirTalos.Concrete.resolveHostsIn at resolved
  split at resolved
  · simp only [bind, Except.bind, pure, Except.pure] at resolved
    split at resolved
    · cases resolved
    · next ok => exact imports_resolve ok mem key
  · cases resolved

theorem hosted_of_adapt {m : Module} {f : Function} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) {p : List Instruction} :
    ∀ {labels : LabelContext} {ws : Wasm.Program}, FirTalos.instructions m f labels p = .ok ws → Hosted p := by
  induction size : sizeOf p using Nat.strongRecOn generalizing p with
  | _ size ih =>
  subst size
  intro labels ws h
  cases p with
  | nil => exact .nil
  | cons i p =>
    obtain ⟨w, rest, _, one, h⟩ := adapt_cons h
    have tail := ih _ (by simp +arith) rfl h
    by_cases call : ∃ t, i = .call t
    · obtain ⟨t, rfl⟩ := call
      obtain ⟨k, index, _⟩ := adapt_call one
      refine .call (fun op e => ?_) tail
      subst e
      simp only [callIndex?, findImportTarget?, array_index] at index
      obtain ⟨x, at_, key, _⟩ := first_index index
      refine import_resolves resolved (List.mem_of_getElem? at_) (op := op) ?_
      cases e : x.key <;> simp [Import.operation?, e] at key
      rw [key]
    · cases i
      case block =>
        obtain ⟨_, inner, _⟩ := adapt_block one
        exact .block (ih _ (by simp +arith) rfl inner) tail
      case loop =>
        obtain ⟨_, inner, _⟩ := adapt_loop one
        exact .loop (ih _ (by simp +arith) rfl inner) tail
      case ifElse =>
        obtain ⟨_, _, yes, no, _⟩ := adapt_if one
        exact .ifElse (ih _ (by simp +arith) rfl yes) (ih _ (by simp +arith) rfl no) tail
      all_goals exact .flat id (fun t e => call ⟨t, e⟩) tail

theorem Spec.hosted {l : LocalKinds} {p q : List Instruction} (h : Spec l p q) : Hosted p → Hosted q := by
  induction h with
  | nil => exact id
  | drop _ _ ih =>
    intro h
    cases h with | flat _ _ h => ?_
    cases h with
    | call _ h => exact ih h
    | flat _ no _ => exact absurd rfl (no _)
  | keep flat _ ih =>
    intro h
    cases h with
    | call a h => exact .call a (ih h)
    | flat a b h => exact .flat a b (ih h)
    | block | loop | ifElse => exact absurd trivial flat
  | block _ _ inner ih =>
    intro h
    cases h with
    | block a h => exact .block (inner a) (ih h)
    | flat a => exact absurd trivial a
  | loop _ _ inner ih =>
    intro h
    cases h with
    | loop a h => exact .loop (inner a) (ih h)
    | flat a => exact absurd trivial a
  | ifElse _ _ _ left right ih =>
    intro h
    cases h with
    | ifElse a b h => exact .ifElse (left a) (right b) (ih h)
    | flat a => exact absurd trivial a

/-! ## The operations of a module -/

theorem Hosted.collected {p : List Instruction} (h : Hosted p) :
    ∀ s : Array RuntimeOp × Std.HashSet RuntimeOp, (∀ op ∈ s.1, ConcreteRuntimeImportResolves op) →
      ∀ op ∈ (p.foldl collectRuntimeOpsFrom.collectInstruction s).1, ConcreteRuntimeImportResolves op := by
  induction h with
  | nil => exact fun _ ok => ok
  | @call t p host _ ih =>
    intro s ok
    rw [List.foldl_cons]
    refine ih _ ?_
    rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
    cases t with
    | declaration => exact ok
    | runtime op =>
      dsimp only
      split
      · exact ok
      · intro op' mem
        obtain mem | rfl := Array.mem_push.mp mem
        · exact ok _ mem
        · exact host _ rfl
  | @flat i p flat nocall _ ih =>
    intro s ok
    rw [List.foldl_cons]
    refine ih _ ?_
    rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
    cases i <;> first
      | exact ok
      | exact absurd trivial flat
      | exact absurd rfl (nocall _)
  | block _ _ inner ih | loop _ _ inner ih =>
    intro s ok
    rw [List.foldl_cons]
    refine ih _ ?_
    rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
    exact inner _ ok
  | ifElse _ _ _ left right ih =>
    intro s ok
    rw [List.foldl_cons]
    refine ih _ ?_
    rw [collectRuntimeOpsFrom.collectInstruction.eq_def]
    exact right _ (left _ ok)

theorem collected {fs : Array Function} (h : ∀ f ∈ fs, Hosted f.body) :
    ∀ op ∈ collectRuntimeOps fs, ConcreteRuntimeImportResolves op := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  have go : ∀ (l : List Function), (∀ f ∈ l, Hosted f.body) →
      ∀ s : Array RuntimeOp × Std.HashSet RuntimeOp, (∀ op ∈ s.1, ConcreteRuntimeImportResolves op) →
        ∀ op ∈ (l.foldl (fun s f => f.body.foldl collectRuntimeOpsFrom.collectInstruction s) s).1,
          ConcreteRuntimeImportResolves op := by
    intro l
    induction l with
    | nil => exact fun _ _ ok => ok
    | cons f l ih =>
      intro h s ok
      rw [List.foldl_cons]
      exact ih (fun f m => h f (List.mem_cons_of_mem _ m)) _ ((h f List.mem_cons_self).collected s ok)
  exact go _ (fun f mem => h f (by simpa using mem)) _ (fun op mem => by simp at mem)

/-- The hosts of the module after the pass exist. -/
theorem pass_resolves {g : Function → Function} {m : Module} {spell : Lean.Name → String} {pre post : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} (bodies : ∀ f, (g f).body = f.body)
    (adapted : FirTalos.adapt m spell = .ok pre) (adapted' : FirTalos.adapt (pass g m) spell = .ok post)
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) :
    ∃ hosts', FirTalos.Concrete.resolveHosts (pass g m) = .ok hosts' := by
  refine resolveHosts_ok_of_validated _ (valid_of_adapt adapted') fun op mem => ?_
  refine collected (fs := (pass g m).functions) (fun f mem => ?_) op (by simpa [pass, specializeCheckedDecrements] using mem)
  rw [pass_functions, Array.mem_map] at mem
  obtain ⟨f, mem, rfl⟩ := mem
  obtain ⟨j, at_⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨w, _, ok, _⟩ := (functions_at adapted).2 at_
  obtain ⟨ws, code, _⟩ := function_preserves_body ok
  have h := hosted_of_adapt resolved code
  rw [← bodies] at h
  exact (spec_specialize _ _).hosted h

end FirTalos.DecrementPass

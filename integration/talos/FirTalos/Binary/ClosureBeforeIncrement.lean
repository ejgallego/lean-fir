import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.HelperStays

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (bind_ok)

open private applyStep applySteps isTailCallStep from Fir.Wasm.Emit.ResidentLinker

private def CallsIncrement (f : Function) : Prop :=
  Calls (fun n => isHelper n = true) f.body (fun op => op = .inc 1 true)

private def SameStay (a b : Array Function) : Prop :=
  ∀ f ∈ a, CallsIncrement f → ∃ g ∈ b, Same f g

private theorem SameStay.refl (a : Array Function) : SameStay a a := by
  intro f hf _
  exact ⟨f, hf, Same.refl f⟩

private theorem SameStay.trans {a b c : Array Function}
    (ab : SameStay a b) (bc : SameStay b c) : SameStay a c := by
  intro f hf calls
  obtain ⟨g, hg, fg⟩ := ab f hf calls
  have callsG : CallsIncrement g := by
    unfold CallsIncrement
    rw [fg.body]
    exact calls
  obtain ⟨h, hh, gh⟩ := bc g hg callsG
  exact ⟨h, hh, fg.trans gh⟩

private theorem SameStay.map {a : Array Function} {φ : Function → Function}
    (fixed : ∀ f, CallsIncrement f → Same f (φ f)) : SameStay a (a.map φ) := by
  intro f hf calls
  exact ⟨φ f, Array.mem_map_of_mem hf, fixed f calls⟩

private theorem SameStay.append {a b : Array Function} (c : Array Function)
    (h : SameStay a b) : SameStay a (b ++ c) := by
  intro f hf calls
  obtain ⟨g, hg, same⟩ := h f hf calls
  exact ⟨g, Array.mem_append_left _ hg, same⟩

private theorem SameStay.push {a b : Array Function} (f : Function)
    (h : SameStay a b) : SameStay a (b.push f) := by
  intro g hg calls
  obtain ⟨k, hk, same⟩ := h g hg calls
  exact ⟨k, Array.mem_push_of_mem _ hk, same⟩

private theorem SameStay.foldlM {ε α : Type}
    {φ : Array Function → α → Except ε (Array Function)}
    (each : ∀ a x b, φ a x = .ok b → SameStay a b)
    {xs : Array α} {a b : Array Function}
    (ok : xs.foldlM φ a = .ok b) : SameStay a b := by
  rw [← Array.foldlM_toList] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact SameStay.refl _
  | cons x xs ih =>
      intro a ok
      rw [List.foldlM_cons] at ok
      obtain ⟨c, first, rest⟩ := bind_ok ok
      exact (each a x c first).trans (ih rest)

private theorem SameStay.forIn {ε α : Type}
    {φ : α → Array Function → Except ε (ForInStep (Array Function))}
    (each : ∀ x a r, φ x a = .ok r → SameStay a r.value)
    {xs : Array α} {a b : Array Function}
    (ok : forIn xs a φ = .ok b) : SameStay a b := by
  rw [← Array.toArray_toList (xs := xs)] at ok
  simp only [List.forIn_toArray] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact SameStay.refl _
  | cons x xs ih =>
      intro a ok
      rw [List.forIn_cons] at ok
      obtain ⟨r, first, rest⟩ := bind_ok ok
      have one := each x a r first
      cases r with
      | done c => cases rest; exact one
      | yield c => exact one.trans (ih rest)

private theorem same_of_rewriter {φ : Instruction → Instruction}
    (w : Rewriter φ)
    (calls : ∀ n, isHelper n = true → φ (.call (.declaration n)) = .call (.declaration n))
    (runs : ∀ op, op = .inc 1 true → φ (.call (.runtime op)) = .call (.runtime op))
    (f : Function) (h : CallsIncrement f) :
    Same f { f with body := f.body.map φ } := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  exact w.fixed calls runs f.body h

section Constructors
open private installBinding rewriteFunction rewriteInstruction from Fir.Wasm.Emit.ResidentConstructor

private theorem constructor_install_same {a b : Array Function} {binding : _}
    (ok : installBinding a binding = .ok b) : SameStay a b := by
  unfold installBinding at ok
  split at ok
  · cases ok
  · cases ok
    exact SameStay.push _ (SameStay.refl _)

private theorem constructor_rewrite_same {r : _} {f : Function}
    (free : ∀ op, op = .inc 1 true → r.get? op = none)
    (calls : CallsIncrement f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } := by
  exact same_of_rewriter (by rewriter rewriteInstruction)
    (fun _ _ => by rw [rewriteInstruction] <;> simp)
    (fun op h => by rw [rewriteInstruction, free op h]) f calls

private theorem constructors_same
    (free : Spares (fun op => op = .inc 1 true) ResidentConstructor.isConstructor) :
    ∀ m, Post (fun out => SameStay m.functions out.functions)
      (ResidentConstructor.internalizeConstructors m false) := by
  intro m
  unfold ResidentConstructor.internalizeConstructors
  simp only [Bool.false_eq_true, ite_false]
  post
  refine (SameStay.map (fun f calls => constructor_rewrite_same ?_ calls)).trans
    (SameStay.foldlM (fun _ _ _ => constructor_install_same) (by assumption))
  entries free
end Constructors

section Literals
open private installBinding rewriteFunction rewriteInstruction internalizeMatching
  from Fir.Wasm.Emit.ResidentLiteral

private theorem literal_install_same {a b : Array Function} {binding : _}
    (ok : installBinding a binding = .ok b) : SameStay a b := by
  unfold installBinding at ok
  split at ok
  · cases ok
  · cases ok
    exact SameStay.push _ (SameStay.refl _)

private theorem literal_rewrite_same {r : _} {f : Function}
    (free : ∀ op, op = .inc 1 true → r.get? op = none)
    (calls : CallsIncrement f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } := by
  exact same_of_rewriter (by rewriter rewriteInstruction)
    (fun _ _ => by rw [rewriteInstruction] <;> simp)
    (fun op h => by rw [rewriteInstruction, free op h]) f calls

private theorem literals_same
    (free : Spares (fun op => op = .inc 1 true) ResidentLiteral.isNaturalLiteral) :
    ∀ m, Post (fun out => SameStay m.functions out.functions)
      (ResidentLiteral.internalizeImmediateNaturals m false) := by
  intro m
  unfold ResidentLiteral.internalizeImmediateNaturals internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  post
  refine (SameStay.map (fun f calls => literal_rewrite_same ?_ calls)).trans
    (SameStay.foldlM (fun _ _ _ => literal_install_same) (by assumption))
  entries free
end Literals

section PartialApplications
open private rewriteInstructions rewriteInstruction RewriteBinding
  from Fir.Wasm.Emit.ResidentClosureAllocation

private theorem partial_rewrite_same {r : Std.HashMap RuntimeOp RewriteBinding}
    (free : ∀ op, op = .inc 1 true → r.get? op = none)
    {f : Function} (calls : CallsIncrement f) :
    Same f { f with body := rewriteInstructions r f.body } := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have w : RewriterMany (rewriteInstructions r) (rewriteInstruction r) := by
    rewriterMany rewriteInstructions rewriteInstruction
  exact w.fixed
    (fun _ _ => by rw [rewriteInstruction] <;> simp)
    (fun op h => by rw [rewriteInstruction, free op h]) f.body calls

private theorem partialApplications_same
    (free : Spares (fun op => op = .inc 1 true)
      ResidentClosureAllocation.isPartialApplication) :
    ∀ m, Post (fun out => SameStay m.functions out.functions)
      (ResidentClosureAllocation.internalizePartialApplications m false) := by
  intro m
  unfold ResidentClosureAllocation.internalizePartialApplications
  simp only [Bool.false_eq_true, ite_false]
  post
  exact SameStay.append _ (SameStay.map (fun f calls =>
    partial_rewrite_same (closure_table free (by assumption)) calls))
end PartialApplications

section Setters
open private internalizeBindings Binding Binding.operation rewriteInstruction
  from Fir.Wasm.Emit.ResidentMutation

private theorem mutation_rewrite_same {r : Std.HashMap RuntimeOp Name}
    (free : ∀ op, op = .inc 1 true → r.get? op = none)
    {f : Function} (calls : CallsIncrement f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } := by
  exact same_of_rewriter (by rewriter rewriteInstruction)
    (fun _ _ => by rw [rewriteInstruction] <;> simp)
    (fun op h => by rw [rewriteInstruction, free op h]) f calls

private theorem mutation_bindings_same {bs : Array Binding} {p : RuntimeOp → Bool}
    (free : Spares (fun op => op = .inc 1 true) p)
    (all : ∀ b ∈ bs, p (Binding.operation b)) (m : Fir.Wasm.Module) :
    Post (fun out => SameStay m.functions out.functions) (internalizeBindings bs m) := by
  unfold internalizeBindings
  post
  refine (SameStay.map (fun f calls => mutation_rewrite_same (no_entry free all) calls)).trans
    (SameStay.forIn (fun x a r ok => ?_) (by assumption))
  · revert r
    change Post (fun r : ForInStep (Array Function) => SameStay a r.value) _
    post
    exact SameStay.push _ (SameStay.refl _)

private theorem mutation_bindings_collect {bs : Array Binding} (m : Fir.Wasm.Module) :
    Post (fun out => out.runtimeOperations = Fir.Wasm.collectRuntimeOps out.functions)
      (internalizeBindings bs m) := by
  unfold internalizeBindings
  post

private theorem setters_same
    (free : Spares (fun op => op = .inc 1 true) ResidentMutation.isSetter) :
    ∀ m, Post (fun out => SameStay m.functions out.functions)
      (ResidentMutation.internalizeSetters m false) := by
  intro m
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  refine mutation_bindings_same free (mapM_every (by assumption) fun x mem => ?_) _ _ ‹_›
  have good := numbered (List.mem_toArray.mp mem)
  post
  exact good

private theorem setters_collect (m : Fir.Wasm.Module) :
    Post (fun out => out.runtimeOperations = Fir.Wasm.collectRuntimeOps out.functions)
      (ResidentMutation.internalizeSetters m false) := by
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  exact mutation_bindings_collect m _ ‹_›

end Setters

private theorem SameStay.bindPost {ε : Type}
    {fs : Array Function} {x : Except ε Fir.Wasm.Module}
    {next : Fir.Wasm.Module → Except ε Fir.Wasm.Module}
    (first : Post (fun a => SameStay fs a.functions) x)
    (rest : ∀ a, Post (fun b => SameStay a.functions b.functions) (next a)) :
    Post (fun b => SameStay fs b.functions) (x >>= next) := by
  refine Post.bind _ first (fun a ha b hb => ?_)
  exact ha.trans (rest a b hb)

private theorem applyStep_constructors_same (m : Fir.Wasm.Module) :
    Post (fun out => SameStay m.functions out.functions)
      (applyStep false .constructors m) := by
  unfold applyStep
  dsimp only
  exact FirTalos.Binary.HelperExports.transform_post (constructors_same (by
    intro op h; subst op; rfl) m)

private theorem applyStep_naturals_same (m : Fir.Wasm.Module) :
    Post (fun out => SameStay m.functions out.functions)
      (applyStep false .immediateNaturals m) := by
  unfold applyStep
  dsimp only
  exact FirTalos.Binary.HelperExports.transform_post (literals_same (by
    intro op h; subst op; rfl) m)

private theorem applyStep_partial_same (m : Fir.Wasm.Module) :
    Post (fun out => SameStay m.functions out.functions)
      (applyStep false .partialApplications m) := by
  unfold applyStep
  dsimp only
  exact FirTalos.Binary.HelperExports.transform_post (partialApplications_same (by
    intro op h; subst op; rfl) m)

private theorem applyStep_setters_same (m : Fir.Wasm.Module) :
    Post (fun out => SameStay m.functions out.functions)
      (applyStep false .setters m) := by
  unfold applyStep
  dsimp only
  exact FirTalos.Binary.HelperExports.transform_post (setters_same (by
    intro op h; subst op; rfl) m)

private theorem applyStep_setters_collect (m : Fir.Wasm.Module) :
    Post (fun out => out.runtimeOperations = Fir.Wasm.collectRuntimeOps out.functions)
      (applyStep false .setters m) := by
  unfold applyStep
  dsimp only
  exact FirTalos.Binary.HelperExports.transform_post (setters_collect m)

private theorem preIncrementSteps_same (m : Fir.Wasm.Module) :
    Post (fun out => SameStay m.functions out.functions)
      (applySteps false [.constructors, .immediateNaturals, .partialApplications, .setters] m) := by
  rw [applySteps.eq_def]
  exact SameStay.bindPost (applyStep_constructors_same m) (fun m₁ => by
    rw [applySteps.eq_def]
    exact SameStay.bindPost (applyStep_naturals_same m₁) (fun m₂ => by
      rw [applySteps.eq_def]
      exact SameStay.bindPost (applyStep_partial_same m₂) (fun m₃ => by
        simpa [applySteps.eq_def] using applyStep_setters_same m₃)))

private theorem Post.trivial {ε α : Type} {x : Except ε α} : Post (fun _ => True) x := by
  intro _ _
  trivial

private theorem preIncrementSteps_collect (m : Fir.Wasm.Module) :
    Post (fun out => out.runtimeOperations = Fir.Wasm.collectRuntimeOps out.functions)
      (applySteps false [.constructors, .immediateNaturals, .partialApplications, .setters] m) := by
  rw [applySteps.eq_def]
  exact Post.bind _ Post.trivial (fun m₁ _ => by
    rw [applySteps.eq_def]
    exact Post.bind _ Post.trivial (fun m₂ _ => by
      rw [applySteps.eq_def]
      exact Post.bind _ Post.trivial (fun m₃ _ => by
        simpa [applySteps.eq_def] using applyStep_setters_collect m₃)))

theorem before_increments_take {m out : Fir.Wasm.Module} {f : Function}
    (ok : applySteps false [.constructors, .immediateNaturals,
      .partialApplications, .setters] m = .ok out)
    (mem : f ∈ m.functions)
    (calls : Calls (fun n => isHelper n = true) f.body (· = .inc 1 true)) :
    ∃ g ∈ out.functions, Same f g := by
  have kept := preIncrementSteps_same m out ok
  exact kept f mem calls

theorem before_increments_collect {m out : Fir.Wasm.Module}
    (ok : applySteps false [.constructors, .immediateNaturals,
      .partialApplications, .setters] m = .ok out) :
    out.runtimeOperations = Fir.Wasm.collectRuntimeOps out.functions := by
  exact preIncrementSteps_collect m out ok

end FirTalos.Binary.HelperStays

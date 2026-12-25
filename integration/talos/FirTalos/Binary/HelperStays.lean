import FirTalos.Binary.LinkerFinal
import FirTalos.Binary.HelperExports
import FirTalos.Binary.LinkerClosureTables

/-!
# Helpers stay as they are installed

The code of a helper calls other helpers only. Every later step of the linker
replaces calls of runtime operations and of external Lean declarations, so it
leaves the code of the helper alone.
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (slots refineLocals_keeps)
open private refineLoop from FirTalos.Binary.LinkerKeep
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

/-- The name of a linker helper: one component that starts with `fir_`. The step for big numbers replaces
the calls of the operations on small numbers, so those do not count. -/
def isHelper : Name → Bool
  | .str .anonymous s => "fir_".toList.isPrefixOf s.toList &&
      !(ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).contains (.str .anonymous s)
  | _ => false

mutual
/-- Every call in the code is a call of a declaration in `P`. -/
def Calls (P : Name → Prop) : List Instruction → Prop
  | [] => True
  | i :: is => CallsOne P i ∧ Calls P is
termination_by is => sizeOf is
def CallsOne (P : Name → Prop) : Instruction → Prop
  | .call (.declaration n) => P n
  | .call (.runtime _) => False
  | .block _ b => Calls P b
  | .loop _ b => Calls P b
  | .ifElse a b => Calls P a ∧ Calls P b
  | _ => True
termination_by i => sizeOf i
end

mutual
theorem Calls.imp {P Q : Name → Prop} (h : ∀ n, P n → Q n) : ∀ p, Calls P p → Calls Q p
  | [], _ => by rw [Calls]; trivial
  | i :: is, ok => by rw [Calls] at ok ⊢; exact ⟨CallsOne.imp h i ok.1, Calls.imp h is ok.2⟩
termination_by p => sizeOf p
theorem CallsOne.imp {P Q : Name → Prop} (h : ∀ n, P n → Q n) : ∀ i, CallsOne P i → CallsOne Q i
  | i, ok => by
    cases i
    case call t => cases t <;> rw [CallsOne] at ok ⊢ <;> first | exact h _ ok | exact ok
    case block l b => rw [CallsOne] at ok ⊢; exact Calls.imp h b ok
    case loop l b => rw [CallsOne] at ok ⊢; exact Calls.imp h b ok
    case ifElse a b => rw [CallsOne] at ok ⊢; exact ⟨Calls.imp h a ok.1, Calls.imp h b ok.2⟩
    all_goals (rw [CallsOne] <;> simp)
termination_by i => sizeOf i
end

/-- A rewriter that goes through the code and changes calls only. -/
structure Rewriter (φ : Instruction → Instruction) : Prop where
  block : ∀ l b, φ (.block l b) = .block l (b.map φ)
  loop : ∀ l b, φ (.loop l b) = .loop l (b.map φ)
  ifElse : ∀ a b, φ (.ifElse a b) = .ifElse (a.map φ) (b.map φ)
  other : ∀ i, (∀ t, i ≠ .call t) → (∀ l b, i ≠ .block l b) → (∀ l b, i ≠ .loop l b) → (∀ a b, i ≠ .ifElse a b) → φ i = i

variable {P : Name → Prop} {φ : Instruction → Instruction}

mutual
theorem Rewriter.fixed (w : Rewriter φ) (calls : ∀ n, P n → φ (.call (.declaration n)) = .call (.declaration n)) :
    ∀ p : List Instruction, Calls P p → p.map φ = p
  | [], _ => rfl
  | i :: is, ok => by
    rw [Calls] at ok
    rw [List.map_cons, w.fixedOne calls i ok.1, w.fixed calls is ok.2]
termination_by p => sizeOf p
theorem Rewriter.fixedOne (w : Rewriter φ) (calls : ∀ n, P n → φ (.call (.declaration n)) = .call (.declaration n)) :
    ∀ i : Instruction, CallsOne P i → φ i = i
  | .call (.declaration n), ok => by rw [CallsOne] at ok; exact calls n ok
  | .call (.runtime _), ok => by rw [CallsOne] at ok; exact ok.elim
  | .block l b, ok => by rw [CallsOne] at ok; rw [w.block, w.fixed calls b ok]
  | .loop l b, ok => by rw [CallsOne] at ok; rw [w.loop, w.fixed calls b ok]
  | .ifElse a b, ok => by rw [CallsOne] at ok; rw [w.ifElse, w.fixed calls a ok.1, w.fixed calls b ok.2]
  | i, ok => by
    cases i
    case call t => cases t <;> rw [CallsOne] at ok <;> first | exact calls _ ok | exact ok.elim
    case block l b => rw [CallsOne] at ok; rw [w.block, w.fixed calls b ok]
    case loop l b => rw [CallsOne] at ok; rw [w.loop, w.fixed calls b ok]
    case ifElse a b => rw [CallsOne] at ok; rw [w.ifElse, w.fixed calls a ok.1, w.fixed calls b ok.2]
    all_goals exact w.other _ (by simp) (by simp) (by simp) (by simp)
termination_by i => sizeOf i
end

macro "rewriter" f:ident : tactic => `(tactic| (
  constructor
  · intros; rw [$f:ident]
  · intros; rw [$f:ident]
  · intros; rw [$f:ident]
  · intro i a b c d; cases i <;> first
      | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _)) | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
      | (rw [$f:ident] <;> simp)))


/-- The code of a helper: it calls helpers only. -/
structure Settled (f : Function) : Prop where
  name : f.name ≠ ResidentAllocator.rewindName
  calls : Calls (fun n => isHelper n = true) f.body
  /-- The function does not call itself at its end. -/
  tail : containsDirectSelfTailCall f f.body = false

/-- The same function, up to the kinds of the locals. -/
structure Same (f g : Function) : Prop where
  name : g.name = f.name
  params : g.params = f.params
  results : g.results = f.results
  locals : slots g.locals = slots f.locals
  body : g.body = f.body

theorem Same.refl (f : Function) : Same f f := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans {f g h : Function} (a : Same f g) (b : Same g h) : Same f h :=
  ⟨b.name.trans a.name, b.params.trans a.params, b.results.trans a.results, b.locals.trans a.locals, b.body.trans a.body⟩

mutual
theorem tail_congr {f g : Function} (name : g.name = f.name) (results : g.results = f.results) :
    ∀ p, containsDirectSelfTailCall g p = containsDirectSelfTailCall f p
  | p => by
    unfold containsDirectSelfTailCall
    split
    · rw [name]
    · rw [name, results]
    · next i is _ _ => rw [tail_congrOne name results i, tail_congr name results is]
    · rfl
termination_by p => sizeOf p
theorem tail_congrOne {f g : Function} (name : g.name = f.name) (results : g.results = f.results) :
    ∀ i, instructionContainsDirectSelfTailCall g i = instructionContainsDirectSelfTailCall f i
  | .block _ b | .loop _ b => by simp only [instructionContainsDirectSelfTailCall]; exact tail_congr name results b
  | .ifElse a b => by simp only [instructionContainsDirectSelfTailCall]; rw [tail_congr name results a, tail_congr name results b]
  | i => by cases i <;> first
      | (simp only [instructionContainsDirectSelfTailCall]; done)
      | (rename_i b; simp only [instructionContainsDirectSelfTailCall]; exact tail_congr name results b)
      | (rename_i a b; simp only [instructionContainsDirectSelfTailCall]; rw [tail_congr name results a, tail_congr name results b])
termination_by i => sizeOf i
end

theorem Same.settled {f g : Function} (same : Same f g) (ok : Settled f) : Settled g where
  name := by rw [same.name]; exact ok.name
  calls := by rw [same.body]; exact ok.calls
  tail := by rw [same.body, tail_congr same.name same.results]; exact ok.tail

theorem tail_same (f : Function) (ok : Settled f) : Same f (TailCall.rewriteFunction f).1 := by
  unfold TailCall.rewriteFunction
  rw [ok.tail]
  exact .refl f

/-- Every helper of `a` is in `b`. -/
def Stay (a b : Array Function) : Prop := ∀ f ∈ a, Settled f → ∃ g ∈ b, Same f g

theorem Stay.refl (a : Array Function) : Stay a a := fun f mem _ => ⟨f, mem, .refl f⟩
theorem Stay.trans {a b c : Array Function} (x : Stay a b) (y : Stay b c) : Stay a c := fun f mem ok => by
  obtain ⟨g, mem, same⟩ := x f mem ok
  obtain ⟨h, mem, same'⟩ := y g mem (same.settled ok)
  exact ⟨h, mem, same.trans same'⟩
theorem Stay.sub {a b c : Array Function} (x : Stay a b) (sub : ∀ f ∈ b, f ∈ c) : Stay a c := fun f mem ok =>
  let ⟨g, mem, same⟩ := x f mem ok
  ⟨g, sub g mem, same⟩
theorem Stay.append {a b : Array Function} (c : Array Function) (x : Stay a b) : Stay a (b ++ c) :=
  x.sub fun _ mem => Array.mem_append_left _ mem
theorem Stay.push {a b : Array Function} (c : Function) (x : Stay a b) : Stay a (b.push c) :=
  x.sub fun _ mem => Array.mem_push_of_mem _ mem
theorem Stay.map {a : Array Function} {φ : Function → Function} (same : ∀ f, Settled f → Same f (φ f)) : Stay a (a.map φ) :=
  fun f mem ok => ⟨φ f, Array.mem_map_of_mem mem, same f ok⟩
theorem mapM_image {ε α β : Type} {φ : α → Except ε β} {a : Array α} {b : Array β} (ok : a.mapM φ = .ok b) :
    ∀ f ∈ a, ∃ g ∈ b, φ f = .ok g := by
  intro f mem
  rw [Array.mapM_eq_mapM_toList] at ok
  cases e : a.toList.mapM φ with
  | error _ => rw [e] at ok; cases ok
  | ok ys =>
    rw [e] at ok; cases ok
    have key : ∀ (xs : List α) (ys : List β), xs.mapM φ = .ok ys → ∀ f ∈ xs, ∃ g ∈ ys, φ f = .ok g := by
      intro xs
      induction xs with
      | nil => intro _ _ f mem; cases mem
      | cons x xs ih =>
        intro ys ok f mem
        rw [List.mapM_cons] at ok
        obtain ⟨y, hy, ok⟩ := FirTalos.Linker.bind_ok ok
        obtain ⟨zs, hz, ok⟩ := FirTalos.Linker.bind_ok ok
        cases ok
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨y, by simp, hy⟩
        · obtain ⟨g, at_, eq⟩ := ih zs hz f mem
          exact ⟨g, by simp [at_], eq⟩
    obtain ⟨g, at_, eq⟩ := key _ _ e f (by simpa using mem)
    exact ⟨g, by simpa using at_, eq⟩
theorem Stay.mapM {ε : Type} {a b : Array Function} {φ : Function → Except ε Function}
    (same : ∀ f g, Settled f → φ f = .ok g → Same f g) (ok : a.mapM φ = .ok b) : Stay a b := fun f mem settled =>
  let ⟨g, at_, eq⟩ := mapM_image ok f mem
  ⟨g, at_, same f g settled eq⟩
theorem Stay.foldlM {ε α : Type} {φ : Array Function → α → Except ε (Array Function)}
    (each : ∀ a x b, φ a x = .ok b → Stay a b) {xs : Array α} {a b : Array Function} (ok : xs.foldlM φ a = .ok b) : Stay a b := by
  rw [← Array.foldlM_toList] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact .refl _
  | cons x xs ih =>
    intro a ok
    rw [List.foldlM_cons] at ok
    obtain ⟨c, first, ok⟩ := FirTalos.Linker.bind_ok ok
    exact (each _ _ _ first).trans (ih ok)

theorem Rewriter.same (w : Rewriter φ) (calls : ∀ n, isHelper n = true → φ (.call (.declaration n)) = .call (.declaration n))
    (f : Function) (ok : Settled f) : Same f { f with body := f.body.map φ } :=
  ⟨rfl, rfl, rfl, rfl, w.fixed calls _ ok.calls⟩

/-- A list of declarations without helpers. -/
theorem absent {ds : Array Name} (none : ds.all (fun n => !isHelper n) = true) {n : Name} (h : isHelper n = true) : ds.contains n = false := by
  rw [Bool.eq_false_iff]
  intro mem
  have := Array.all_eq_true_iff_forall_mem.mp none n (by simpa using mem)
  simp [h] at this
theorem absent_filter {ds : Array Name} (none : ds.all (fun n => !isHelper n) = true) (p : Name → Bool) :
    (ds.filter p).all (fun n => !isHelper n) = true := by
  rw [Array.all_eq_true_iff_forall_mem] at none ⊢
  exact fun n mem => none n (Array.mem_filter.mp mem).1

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentRelease
theorem ResidentRelease_rewrites (r : List (RuntimeOp × Name)) (f : Function) (ok : Settled f) : Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n _ => by rw [rewriteInstruction] <;> simp) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentCache
theorem ResidentCache_rewrites (r : List (RuntimeOp × Name)) (f : Function) (ok : Settled f) : Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n _ => by rw [rewriteInstruction] <;> simp) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentConstructor
theorem ResidentConstructor_rewrites (r : Std.HashMap RuntimeOp Name) (f : Function) (ok : Settled f) : Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n _ => by rw [rewriteInstruction] <;> simp) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentLiteral
theorem ResidentLiteral_rewrites (r : Std.HashMap RuntimeOp Name) (f : Function) (ok : Settled f) : Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n _ => by rw [rewriteInstruction] <;> simp) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentMutation
theorem ResidentMutation_rewrites (r : Std.HashMap RuntimeOp Name) (f : Function) (ok : Settled f) : Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n _ => by rw [rewriteInstruction] <;> simp) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount
theorem ResidentReferenceCount_rewrites (r : Std.HashMap RuntimeOp Name) (f : Function) (ok : Settled f) : Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n _ => by rw [rewriteInstruction] <;> simp) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNumeric
theorem ResidentNumeric_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentFallback
theorem ResidentFallback_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentByteArray
theorem ResidentByteArray_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentHash
theorem ResidentHash_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic
theorem ResidentNatArithmetic_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentArray
theorem ResidentArray_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentString
theorem ResidentString_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize
theorem ResidentUSize_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentFixedWidth
theorem ResidentFixedWidth_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatMod
theorem ResidentNatMod_rewrites (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map rewriteInstruction } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by
    rw [rewriteInstruction, ite_eq_right]
    intro e; rw [beq_iff_eq.mp e] at h; revert h; decide) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform
theorem ResidentPlatform_rewrites (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map rewriteInstruction } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by
    rw [rewriteInstruction, ite_eq_right]
    intro e; rw [beq_iff_eq.mp e] at h; revert h; decide) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentName
theorem ResidentName_rewrites (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map rewriteInstruction } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by
    rw [rewriteInstruction, ite_eq_right]
    intro e; rw [beq_iff_eq.mp e] at h; revert h; decide) f ok
end
section
open private rewriteRuntimeInstruction rewriteRuntimeInstructionBatch from Fir.Wasm.Emit.ResidentRuntime
theorem runtime_rewrites (op : RuntimeOp) (name : Name) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteRuntimeInstruction op name) } :=
  Rewriter.same (by rewriter rewriteRuntimeInstruction) (fun n _ => by rw [rewriteRuntimeInstruction] <;> simp) f ok
theorem runtimeBatch_rewrites (r : Std.HashMap RuntimeOp Name) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteRuntimeInstructionBatch r) } :=
  Rewriter.same (by rewriter rewriteRuntimeInstructionBatch) (fun n _ => by rw [rewriteRuntimeInstructionBatch] <;> simp) f ok
end
section
open private rewriteRuntimeInstruction rewriteExternalInstruction from Fir.Wasm.Emit.ResidentFloat
theorem float_rewrites (op : RuntimeOp) (name : Name) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteRuntimeInstruction op name) } :=
  Rewriter.same (by rewriter rewriteRuntimeInstruction) (fun n _ => by rw [rewriteRuntimeInstruction] <;> simp) f ok
theorem floatExternal_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteExternalInstruction r) } :=
  Rewriter.same (by rewriter rewriteExternalInstruction) (fun n h => by rw [rewriteExternalInstruction, absent none h]; rfl) f ok
end
section
open private rewriteInstruction Binding from Fir.Wasm.Emit.ResidentScalarBox
theorem box_rewrites (r : Array Binding) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction r) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, absent (by simp [ResidentScalarBox.externalDeclarations, isHelper]) h]; rfl) f ok
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift
theorem shift_rewrites (a b : Bool) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteInstruction a b) } :=
  Rewriter.same (by rewriter rewriteInstruction) (fun n h => by
    rw [rewriteInstruction, ite_eq_right, ite_eq_right] <;> intro e <;> rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).2] at h <;> revert h <;> decide) f ok
end

/-! ### Rewriters of another shape -/

/-- A rewriter that can put more than one instruction in the place of a call. -/
structure RewriterMany (ψ : List Instruction → List Instruction) (φ : Instruction → List Instruction) : Prop where
  list : ∀ p, ψ p = p.flatMap φ
  block : ∀ l b, φ (.block l b) = [.block l (ψ b)]
  loop : ∀ l b, φ (.loop l b) = [.loop l (ψ b)]
  ifElse : ∀ a b, φ (.ifElse a b) = [.ifElse (ψ a) (ψ b)]
  other : ∀ i, (∀ t, i ≠ .call t) → (∀ l b, i ≠ .block l b) → (∀ l b, i ≠ .loop l b) → (∀ a b, i ≠ .ifElse a b) → φ i = [i]

mutual
theorem RewriterMany.fixed {ψ φ} (w : RewriterMany ψ φ) (calls : ∀ n, P n → φ (.call (.declaration n)) = [.call (.declaration n)]) :
    ∀ p : List Instruction, Calls P p → ψ p = p
  | [], _ => by rw [w.list]; rfl
  | i :: is, ok => by
    rw [Calls] at ok
    have rest := w.fixed calls is ok.2
    rw [w.list] at rest ⊢
    rw [List.flatMap_cons, w.fixedOne calls i ok.1, rest]; rfl
termination_by p => sizeOf p
theorem RewriterMany.fixedOne {ψ φ} (w : RewriterMany ψ φ) (calls : ∀ n, P n → φ (.call (.declaration n)) = [.call (.declaration n)]) :
    ∀ i : Instruction, CallsOne P i → φ i = [i]
  | i, ok => by
    cases i
    case call t => cases t <;> rw [CallsOne] at ok <;> first | exact calls _ ok | exact ok.elim
    case block l b => rw [CallsOne] at ok; rw [w.block, w.fixed calls b ok]
    case loop l b => rw [CallsOne] at ok; rw [w.loop, w.fixed calls b ok]
    case ifElse a b => rw [CallsOne] at ok; rw [w.ifElse, w.fixed calls a ok.1, w.fixed calls b ok.2]
    all_goals exact w.other _ (by simp) (by simp) (by simp) (by simp)
termination_by i => sizeOf i
end

macro "rewriterMany" g:ident f:ident : tactic => `(tactic| (
  constructor
  · intros; rw [$g:ident]
  · intros; rw [$f:ident]
  · intros; rw [$f:ident]
  · intros; rw [$f:ident]
  · intro i a b c d; cases i <;> first
      | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _)) | (exact absurd rfl (c _ _)) | (exact absurd rfl (d _ _))
      | (rw [$f:ident] <;> simp)))

section
open private rewriteInstructions rewriteInstruction RewriteBinding from Fir.Wasm.Emit.ResidentClosureAllocation
theorem closure_rewrites (r : Std.HashMap RuntimeOp RewriteBinding) (f : Function) (ok : Settled f) :
    Same f { f with body := rewriteInstructions r f.body } :=
  ⟨rfl, rfl, rfl, rfl, RewriterMany.fixed (φ := rewriteInstruction r) (by rewriterMany rewriteInstructions rewriteInstruction)
    (fun n _ => by rw [rewriteInstruction] <;> simp) _ ok.calls⟩
end

section
open private rewriteInstructions rewriteInstruction rewriteFunction instructionCalls from Fir.Wasm.Emit.ResidentCallSite

/-- No rewrite is for calls of a helper. -/
def Outside (r : Array ResidentCallSite.Rewrite) : Prop := ∀ x ∈ r, ∀ n, isHelper n = true → x.target ≠ .declaration n

mutual
theorem no_call {t : CallTarget} (out : ∀ n, isHelper n = true → t ≠ .declaration n) :
    ∀ p : List Instruction, Calls (fun n => isHelper n = true) p → p.any (instructionCalls t) = false
  | [], _ => rfl
  | i :: is, ok => by
    rw [Calls] at ok
    rw [List.any_cons, no_callOne out i ok.1, no_call out is ok.2]; rfl
termination_by p => sizeOf p
theorem no_callOne {t : CallTarget} (out : ∀ n, isHelper n = true → t ≠ .declaration n) :
    ∀ i : Instruction, CallsOne (fun n => isHelper n = true) i → instructionCalls t i = false
  | i, ok => by
    cases i
    case call u =>
      cases u <;> rw [CallsOne] at ok
      · rw [instructionCalls, beq_eq_false_iff_ne]; exact fun e => out _ ok e.symm
      · exact ok.elim
    case block l b => rw [CallsOne] at ok; rw [instructionCalls]; exact no_call out b ok
    case loop l b => rw [CallsOne] at ok; rw [instructionCalls]; exact no_call out b ok
    case ifElse a b => rw [CallsOne] at ok; rw [instructionCalls, no_call out a ok.1, no_call out b ok.2]; rfl
    all_goals rw [instructionCalls] <;> simp
termination_by i => sizeOf i
end

theorem reserve_same {r : Array ResidentCallSite.Rewrite} (out : Outside r) {f g : Function} (ok : Settled f)
    (h : ResidentCallSite.reserveLocals r f = .ok g) : g = f := by
  unfold ResidentCallSite.reserveLocals at h
  obtain ⟨req, loop, h⟩ := FirTalos.Linker.bind_ok h
  cases h
  have none : req = #[] := by
    have key : ∀ (xs : List ResidentCallSite.Rewrite), (∀ x ∈ xs, x ∈ r) → ∀ {φ : ResidentCallSite.Rewrite → Array (Lean.FVarId × AbiKind) → Except ResidentCallSite.Error (ForInStep (Array (Lean.FVarId × AbiKind)))},
        (∀ x ∈ r, φ x #[] = .ok (.yield #[])) → forIn xs #[] φ = .ok req → req = #[] := by
      intro xs
      induction xs with
      | nil => intro _ _ _ h; cases h; rfl
      | cons x xs ih =>
        intro sub φ each h
        rw [List.forIn_cons, each x (sub x (by simp))] at h
        exact ih (fun y mem => sub y (by simp [mem])) each h
    rw [← Array.toArray_toList (xs := r)] at loop
    simp only [List.forIn_toArray] at loop
    refine key r.toList (fun x mem => by simpa using mem) (fun x mem => ?_) loop
    rw [no_call (out x mem) _ ok.calls]; rfl
  subst none
  simp

theorem refine_same (r : Array ResidentCallSite.Rewrite) (f : Function) : Same f (ResidentCallSite.refineFunctionLocals r f) := by
  unfold ResidentCallSite.refineFunctionLocals
  extract_lets start
  obtain ⟨a, b, c, d, e⟩ := refineLoop r (f.locals.size * (r.size + 1)) start
  exact ⟨a, b, c, e, d⟩

theorem callSite_rewrites {r : Array ResidentCallSite.Rewrite} (out : Outside r) (f g : Function) (ok : Settled f)
    (h : rewriteFunction r f = .ok g) : Same f g := by
  unfold rewriteFunction at h
  obtain ⟨x, first, h⟩ := FirTalos.Linker.bind_ok h
  cases h
  have same := refine_same r f
  have settled := same.settled ok
  cases reserve_same out settled first
  refine same.trans ⟨rfl, rfl, rfl, rfl, RewriterMany.fixed (φ := rewriteInstruction r) (by rewriterMany rewriteInstructions rewriteInstruction)
    (fun n h => ?_) _ settled.calls⟩
  rw [rewriteInstruction]
  have none : r.find? (·.target == .declaration n) = none := by
    rw [Array.find?_eq_none]
    exact fun x mem e => out x mem n h (beq_iff_eq.mp e)
  rw [none]

theorem callSites {r : Array ResidentCallSite.Rewrite} (out : Outside r) {m : Fir.Wasm.Module} {b : Array Function}
    (ok : ResidentCallSite.rewriteModuleFunctions r m = .ok b) : Stay m.functions b := by
  unfold ResidentCallSite.rewriteModuleFunctions at ok
  obtain ⟨_, _, ok⟩ := FirTalos.Linker.bind_ok ok
  exact Stay.mapM (callSite_rewrites out) ok
end

section
open private specializeCheckedDecrementInstructions from Fir.Wasm.Emit.ResidentRelease
theorem specialize_fixed (ls : LocalKinds) : ∀ p, Calls (fun n => isHelper n = true) p → specializeCheckedDecrementInstructions ls p = p
  | [], _ => by rw [specializeCheckedDecrementInstructions]
  | i :: is, ok => by
    rw [Calls] at ok
    have rest := specialize_fixed ls is ok.2
    have away : ∀ a o q, is ≠ .call (.runtime (.dec a true o)) :: q := by
      intro a o q e
      have := ok.2
      rw [e, Calls, CallsOne] at this
      exact this.1
    cases i
    case block l b =>
      have one := ok.1
      rw [CallsOne] at one
      rw [specializeCheckedDecrementInstructions, rest, specialize_fixed ls b one]
    case loop l b =>
      have one := ok.1
      rw [CallsOne] at one
      rw [specializeCheckedDecrementInstructions, rest, specialize_fixed ls b one]
    case ifElse a b =>
      have one := ok.1
      rw [CallsOne] at one
      rw [specializeCheckedDecrementInstructions, rest, specialize_fixed ls a one.1, specialize_fixed ls b one.2]
    all_goals
      rw [specializeCheckedDecrementInstructions, rest] <;>
        first | (intros; contradiction) | (intros; exact away _ _ _ (by assumption))
termination_by p => sizeOf p
theorem specialize_same (f : Function) (ok : Settled f) : Same f (ResidentRelease.specializeCheckedDecrementFunction f) :=
  ⟨rfl, rfl, rfl, rfl, specialize_fixed _ _ ok.calls⟩
end

theorem not_small (d : Name) (mem : d ∈ ResidentNumeric.externalDeclarations) : isHelper (ResidentNumeric.externalName d) ≠ true := by
  intro h
  unfold isHelper at h
  split at h
  · next s e =>
    rw [← e] at h
    have : (ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).contains (ResidentNumeric.externalName d) = true := by
      simpa using ⟨d, mem, rfl⟩
    rw [this] at h; simp at h
  · cases h

section
open private rewriteInstruction rewriteFunction replacementNames from Fir.Wasm.Emit.ResidentBigNumeric
theorem replaced (n : Name) (h : isHelper n = true) : replacementNames.get? n = none := by
  have out : ∀ d ∈ ResidentNumeric.externalDeclarations, ResidentNumeric.externalName d ≠ n := fun d mem e =>
    not_small d mem (e ▸ h)
  unfold replacementNames
  rw [← Array.foldl_toList]
  have key : ∀ (xs : List Name) (a : Std.HashMap Name Name), (∀ d ∈ xs, ResidentNumeric.externalName d ≠ n) → a.get? n = none →
      (xs.foldl (fun names d => names.insert (ResidentNumeric.externalName d) (ResidentBigNumeric.externalName d)) a).get? n = none := by
    intro xs
    induction xs with
    | nil => intro a _ h; exact h
    | cons x xs ih =>
      intro a out h
      refine ih _ (fun d mem => out d (by simp [mem])) ?_
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      have := out x (by simp)
      simpa [this] using h
  exact key _ _ (fun d mem => out d (by simpa using mem)) (by simp)
theorem big_rewrites (f : Function) (ok : Settled f) : Same f (rewriteFunction f) :=
  Rewriter.same (φ := rewriteInstruction replacementNames) (by rewriter rewriteInstruction) (fun n h => by rw [rewriteInstruction, replaced n h]) f ok
end

/-! ## The steps -/

/-- The step keeps every helper. -/
abbrev Keeps {ε : Type} (link : Fir.Wasm.Module → Except ε Fir.Wasm.Module) : Prop :=
  ∀ m, Post (fun out => Stay m.functions out.functions) (link m)

theorem Post.imp {ε α : Type} {P Q : α → Prop} {x : Except ε α} (h : Post P x) (f : ∀ {a}, P a → Q a) : Post Q x :=
  fun a e => f (h a e)

macro "post" : tactic => `(tactic| repeat' with_reducible first
  | exact Post.throw
  | exact Post.error
  | refine Post.pure ?_
  | refine Post.ok ?_
  | refine Post.ite (fun _ => ?_) (fun _ => ?_)
  | exact Post.throwBind
  | refine Post.pureBind ?_
  | refine Post.keep fun _ _ => ?_
  | split
  | dsimp only)


/-- A loop whose state has the functions in it. -/
theorem Stay.forInOf {ε α σ : Type} (π : σ → Array Function) {φ : α → σ → Except ε (ForInStep σ)}
    (each : ∀ x a r, φ x a = .ok r → Stay (π a) (π r.value)) {xs : Array α} {a b : σ} (ok : forIn xs a φ = .ok b) : Stay (π a) (π b) := by
  rw [← Array.toArray_toList (xs := xs)] at ok
  simp only [List.forIn_toArray] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact .refl _
  | cons x xs ih =>
    intro a ok
    rw [List.forIn_cons] at ok
    obtain ⟨r, first, ok⟩ := FirTalos.Linker.bind_ok ok
    have one := each _ _ _ first
    cases r with
    | done c => cases ok; exact one
    | yield c => exact one.trans (ih ok)
theorem Stay.forIn {ε α : Type} {φ : α → Array Function → Except ε (ForInStep (Array Function))}
    (each : ∀ x a r, φ x a = .ok r → Stay a r.value) {xs : Array α} {a b : Array Function} (ok : forIn xs a φ = .ok b) : Stay a b :=
  Stay.forInOf id each ok

/-- Go through the functions that a step adds. -/
macro "added" : tactic => `(tactic| repeat' first
  | with_reducible exact Stay.refl _
  | refine Stay.append _ ?_
  | refine Stay.push _ ?_
  | split)

theorem allocator : Keeps (ResidentAllocator.install · false) := by
  intro m
  unfold ResidentAllocator.install
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals added
section
open private installBinding from Fir.Wasm.Emit.ResidentConstructor
theorem ResidentConstructor_installs {a b : Array Function} {x : _} (ok : installBinding a x = .ok b) : Stay a b := by
  have : Post (fun b => Stay a b) (installBinding a x) := by
    unfold installBinding
    post
    all_goals added
  exact this _ ok
theorem constructors : Keeps (ResidentConstructor.internalizeConstructors · false) := by
  intro m
  unfold ResidentConstructor.internalizeConstructors
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine .trans (Stay.map (ResidentConstructor_rewrites _)) (Stay.foldlM (fun _ _ _ => ResidentConstructor_installs) (by assumption))
end
section
open private installBinding from Fir.Wasm.Emit.ResidentLiteral
theorem ResidentLiteral_installs {a b : Array Function} {x : _} (ok : installBinding a x = .ok b) : Stay a b := by
  have : Post (fun b => Stay a b) (installBinding a x) := by
    unfold installBinding
    post
    all_goals added
  exact this _ ok
open private internalizeMatching from Fir.Wasm.Emit.ResidentLiteral
theorem literals (p : RuntimeOp → Bool) (m : Fir.Wasm.Module) :
    Post (fun out => Stay m.functions out.functions) (internalizeMatching p m false) := by
  unfold internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine .trans (Stay.map (ResidentLiteral_rewrites _)) (Stay.foldlM (fun _ _ _ => ResidentLiteral_installs) (by assumption))
theorem immediateNaturals : Keeps (ResidentLiteral.internalizeImmediateNaturals · false) := fun _ => literals _ _
theorem strings : Keeps (ResidentLiteral.internalizeStrings · false) := fun _ => literals _ _
end
section
open private installBinding from Fir.Wasm.Emit.ResidentScalarBox
theorem ResidentScalarBox_installs {a b : Array Function} {x : _} (ok : installBinding a x = .ok b) : Stay a b := by
  have : Post (fun b => Stay a b) (installBinding a x) := by
    unfold installBinding
    post
    all_goals added
  exact this _ ok
theorem boxes (m : Fir.Wasm.Module) (ops : Array RuntimeOp) :
    Post (fun out => Stay m.functions out.functions) (ResidentScalarBox.internalizeOperations m ops false) := by
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals refine .trans (Stay.map (box_rewrites _)) (Stay.foldlM (fun _ _ _ => ResidentScalarBox_installs) (by assumption))
theorem scalarBoxes : Keeps (ResidentScalarBox.internalizeAvailable · false) := fun _ => boxes _ _
end
theorem increments : Keeps (ResidentReferenceCount.internalizeIncrements · false) := by
  intro m
  unfold ResidentReferenceCount.internalizeIncrements
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine ((Stay.refl _).push _).trans ((Stay.map (ResidentReferenceCount_rewrites _)).trans (Stay.forIn (fun x a r ok => ?_) (by assumption)))
    revert r
    change Post (fun r : ForInStep (Array Function) => Stay a r.value) _
    post
    all_goals added
/-- The registries of external declarations have no helpers. -/
theorem Numeric_none : (ResidentNumeric.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem Hash_none : (ResidentHash.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem String_none : (ResidentString.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem NatArithmetic_none : (ResidentNatArithmetic.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem USize_none : (ResidentUSize.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem FixedWidth_none : (ResidentFixedWidth.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem Float_none : (ResidentFloat.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem Array_available_none : (ResidentArray.availableExternalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem String_available_none : (ResidentString.availableExternalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem Array_none : (ResidentArray.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem ByteArray_none : (ResidentByteArray.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem Fallback_none : (ResidentFallback.externalDeclarations.all fun n => !isHelper n) = true := by decide +kernel
theorem numeric : Keeps (ResidentNumeric.internalize · false) := by
  intro m
  unfold ResidentNumeric.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Stay.map (ResidentNumeric_rewrites (absent_filter Numeric_none _))
theorem numeric_available : Keeps (ResidentNumeric.internalizeAvailable · false) := by
  intro m
  unfold ResidentNumeric.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Stay.map (ResidentNumeric_rewrites (absent_filter Numeric_none _))
theorem natMod : Keeps (ResidentNatMod.internalize · false) := by
  intro m
  unfold ResidentNatMod.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Stay.map ResidentNatMod_rewrites
theorem natMod_available : Keeps (ResidentNatMod.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Stay.map ResidentNatMod_rewrites
theorem platform : Keeps (ResidentPlatform.internalizeAvailable · false) := by
  intro m
  unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Stay.map ResidentPlatform_rewrites
theorem ensure (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => Stay m.functions out.functions) (ResidentString.ensureHelpers m ds) := by
  unfold ResidentString.ensureHelpers
  post
  all_goals added
theorem name_available : Keeps (ResidentName.internalizeAvailable · false) := by
  intro m
  unfold ResidentName.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (ensure _ _) _ (by assumption)).trans (Stay.map ResidentName_rewrites)
theorem hash_available : Keeps (ResidentHash.internalizeAvailable · false) := by
  intro m
  unfold ResidentHash.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals first
      | exact Stay.map (ResidentHash_rewrites (absent_filter Hash_none _))
      | exact (Post.mapError (ensure _ _) _ (by assumption)).trans (Stay.map (ResidentHash_rewrites (absent_filter Hash_none _)))
theorem releases : Keeps (ResidentRelease.internalizeReleases · false) := by
  intro m
  unfold ResidentRelease.internalizeReleases
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Stay.map specialize_same).trans (Stay.map (ResidentRelease_rewrites _))
theorem partialApplications : Keeps (ResidentClosureAllocation.internalizePartialApplications · false) := by
  intro m
  unfold ResidentClosureAllocation.internalizePartialApplications
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Stay.map (closure_rewrites _)
/-- The same as a computation. -/
theorem outside_of {r : Array ResidentCallSite.Rewrite}
    (h : (r.all fun x => match x.target with | .declaration n => !isHelper n | _ => true) = true) : Outside r := by
  intro x mem n helper e
  have := Array.all_eq_true_iff_forall_mem.mp h x mem
  rw [e] at this
  simp [helper] at this
open private internalCallSiteRewrites from Fir.Wasm.Emit.ResidentBigNumeric in
theorem big_outside : Outside internalCallSiteRewrites := by
  intro x mem n h e
  have out : ∃ d ∈ ResidentNumeric.externalDeclarations, x.target = .declaration (ResidentNumeric.externalName d) := by
    simp only [internalCallSiteRewrites, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨`Nat.add, by decide +kernel, rfl⟩
    · exact ⟨`Nat.sub, by decide +kernel, rfl⟩
    · exact ⟨`Nat.decEq, by decide +kernel, rfl⟩
    · exact ⟨`Nat.decLt, by decide +kernel, rfl⟩
    · exact ⟨`Nat.decLe, by decide +kernel, rfl⟩
  obtain ⟨d, mem, eq⟩ := out
  cases eq.symm.trans e
  exact not_small d mem h
theorem runtime_outside : Outside ResidentRuntime.callSiteRewrites := outside_of (by decide +kernel)
theorem arithmetic_outside : Outside ResidentNatArithmetic.callSiteRewrites := outside_of (by decide +kernel)
theorem shift_outside : Outside ResidentNatShift.callSiteRewrites := outside_of (by decide +kernel)
theorem usize_outside : Outside ResidentUSize.callSiteRewrites := outside_of (by decide +kernel)
theorem array_outside : Outside ResidentArray.trustedCallSiteRewrites := outside_of (by decide +kernel)
theorem Outside.filter {r : Array ResidentCallSite.Rewrite} (out : Outside r) (p : ResidentCallSite.Rewrite → Bool) : Outside (r.filter p) :=
  fun x mem => out x (Array.mem_filter.mp mem).1
theorem outside_nil : Outside #[] := fun x mem => by simp at mem
theorem Outside.ite {r : Array ResidentCallSite.Rewrite} (out : Outside r) (c : Bool) : Outside (if c then r else #[]) := by
  cases c
  · exact outside_nil
  · exact out
theorem bigNumeric : Keeps (ResidentBigNumeric.internalize · false) := by
  intro m
  unfold ResidentBigNumeric.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (P := fun b => Stay m.functions b) (fun _ => callSites big_outside) _ (by assumption)).trans (Stay.map big_rewrites)
theorem natArithmetic : Keeps (ResidentNatArithmetic.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatArithmetic.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (P := fun b => Stay m.functions b) (fun _ => callSites (arithmetic_outside.filter _)) _ (by assumption)).trans (Stay.map (ResidentNatArithmetic_rewrites (absent_filter NatArithmetic_none _)))
theorem natShift : Keeps (ResidentNatShift.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatShift.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (P := fun b => Stay m.functions b) (fun _ => callSites (shift_outside.ite _)) _ (by assumption)).trans (Stay.map (shift_rewrites _ _))
theorem usize : Keeps (ResidentUSize.internalizeAvailable · false) := by
  intro m
  unfold ResidentUSize.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (P := fun b => Stay m.functions b) (fun _ => callSites (usize_outside.filter _)) _ (by assumption)).trans (Stay.map (ResidentUSize_rewrites (absent_filter USize_none _)))
section
open private internalizeSelected from Fir.Wasm.Emit.ResidentFallback
theorem Fallback_selected (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Stay m.functions out.functions) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Stay.map (ResidentFallback_rewrites none)
theorem fallbacks : Keeps (ResidentFallback.internalize · false) := by
  intro m
  unfold ResidentFallback.internalize
  post
  all_goals first | exact Fallback_selected _ _ Fallback_none | added
theorem fallbacks_available : Keeps (ResidentFallback.internalizeAvailable · false) := by
  intro m
  unfold ResidentFallback.internalizeAvailable
  post
  all_goals first | exact Fallback_selected _ _ (absent_filter Fallback_none _) | added
end
section
open private internalizeSelected from Fir.Wasm.Emit.ResidentFixedWidth
theorem FixedWidth_selected (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Stay m.functions out.functions) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Stay.map (ResidentFixedWidth_rewrites none)
theorem fixedWidth : Keeps (ResidentFixedWidth.internalizeAvailable · false) := by
  intro m
  unfold ResidentFixedWidth.internalizeAvailable
  post
  all_goals first | exact FixedWidth_selected _ _ (absent_filter FixedWidth_none _) | added
end
section
open private internalizeSelected from Fir.Wasm.Emit.ResidentByteArray
theorem ByteArray_selected (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) (c : _) :
    Post (fun out => Stay m.functions out.functions) (internalizeSelected m ds c false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Stay.map (ResidentByteArray_rewrites none)
theorem byteArrays : Keeps (ResidentByteArray.internalizeAvailable · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailable
  post
  all_goals first
    | with_reducible exact Stay.refl _
    | exact ByteArray_selected _ _ (absent_filter ByteArray_none _) _
    | exact Post.imp (ByteArray_selected _ _ (absent_filter ByteArray_none _) _) fun h => (Post.mapError (boxes _ _) _ (by assumption)).trans h
theorem byteArrays_trusted : Keeps (ResidentByteArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailableTrusted
  post
  all_goals first
    | with_reducible exact Stay.refl _
    | exact ByteArray_selected _ _ (absent_filter ByteArray_none _) _
    | exact Post.imp (ByteArray_selected _ _ (absent_filter ByteArray_none _) _) fun h => (Post.mapError (boxes _ _) _ (by assumption)).trans h
end
section
open private internalizeSelected from Fir.Wasm.Emit.ResidentArray
theorem Array_selected (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) (c : _) :
    Post (fun out => Stay m.functions out.functions) (internalizeSelected m ds c false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals
      refine (Post.mapError (P := fun b => Stay m.functions b) (fun _ => callSites ?_) _ (by assumption)).trans (Stay.map (ResidentArray_rewrites none))
      first | exact outside_nil | exact array_outside.filter _ | (split <;> first | exact array_outside.filter _ | exact outside_nil)
theorem arrays : Keeps (ResidentArray.internalize · false) := by
  intro m
  unfold ResidentArray.internalize
  post
  all_goals exact Array_selected _ _ Array_none _
theorem arrays_trusted : Keeps (ResidentArray.internalizeTrusted · false) := by
  intro m
  unfold ResidentArray.internalizeTrusted
  post
  all_goals exact Array_selected _ _ Array_none _
theorem arrays_available : Keeps (ResidentArray.internalizeAvailable · false) := by
  intro m
  unfold ResidentArray.internalizeAvailable
  post
  all_goals first | with_reducible exact Stay.refl _ | exact Array_selected _ _ (absent_filter Array_available_none _) _
theorem arrays_availableTrusted : Keeps (ResidentArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentArray.internalizeAvailableTrusted
  post
  all_goals first | with_reducible exact Stay.refl _ | exact Array_selected _ _ (absent_filter Array_available_none _) _
end
section
open private internalizeBindings Binding from Fir.Wasm.Emit.ResidentMutation
theorem bindings (bs : Array Binding) (m : Fir.Wasm.Module) :
    Post (fun out => Stay m.functions out.functions) (internalizeBindings bs m) := by
  unfold internalizeBindings
  post
  all_goals
    refine (Stay.map (ResidentMutation_rewrites _)).trans (Stay.forIn (fun x a r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep (Array Function) => Stay a r.value) _
    post
    all_goals added
theorem setters : Keeps (ResidentMutation.internalizeSetters · false) := by
  intro m
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals exact bindings _ _ _ ‹_›
theorem tagSetters : Keeps (ResidentMutation.internalizeTagSetters · false) := by
  intro m
  unfold ResidentMutation.internalizeTagSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals exact bindings _ _ _ ‹_›
end

section
open private internalizeOperation internalizeOperationWithCallSiteRewrites
  internalizeOperationUnchecked internalizeOperationsUnchecked validateOutput
  installClosureApplicationGlobals RuntimeBinding from Fir.Wasm.Emit.ResidentRuntime
theorem output {a : Array Function} (m : Fir.Wasm.Module) (h : Stay a m.functions) :
    Post (fun out => Stay a out.functions) (validateOutput false m) := by
  unfold validateOutput
  simp only [Bool.false_eq_true, ite_false]
  exact .pure h
theorem getObjTagNat : Keeps (ResidentRuntime.internalizeGetObjTagNat · false) := by
  intro m
  unfold ResidentRuntime.internalizeGetObjTagNat
  post
  all_goals first | exact output _ ((Stay.refl _).push _) | added
theorem operation (op : RuntimeOp) (n : Name) (f : Function) (m : Fir.Wasm.Module) :
    Post (fun out => Stay m.functions out.functions) (internalizeOperationUnchecked op n f m) := by
  unfold internalizeOperationUnchecked
  post
  all_goals
    added
    all_goals exact Stay.map (runtime_rewrites _ _)
theorem getTag : Keeps (ResidentRuntime.internalizeGetTag · false) := by
  intro m
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
  post
  rename_i first _ e
  have kept := operation _ _ _ _ _ e
  exact output _ ((Post.mapError (P := fun b => Stay m.functions b) (fun _ => callSites runtime_outside) _ (by assumption)).trans kept)
theorem isShared : Keeps (ResidentRuntime.internalizeIsShared · false) := by
  intro m
  unfold ResidentRuntime.internalizeIsShared internalizeOperation
  post
  exact output _ (operation _ _ _ _ _ ‹_›)
theorem batch (bs : Array RuntimeBinding) (m : Fir.Wasm.Module) :
    Post (fun out => Stay m.functions out.functions) (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (.refl _)) (fun _ => ?_)
  post
  all_goals
    refine (Stay.map (runtimeBatch_rewrites _)).trans (Stay.forInOf Prod.fst (fun x a r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep _ => Stay _ _) _
    post
    all_goals first | exact Stay.refl _ | exact (Stay.refl _).push _
theorem readProjections : Keeps (ResidentRuntime.internalizeReadProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeReadProjections
  post
  exact output _ (batch _ _ _ ‹_›)
theorem closureProjections : Keeps (ResidentRuntime.internalizeClosureProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureProjections
  have same : ∀ (c : Bool) g, (if c then installClosureApplicationGlobals m else (m, g)).1.functions = m.functions := by
    intro c g; cases c <;> rfl
  post
  all_goals
    have kept := batch _ _ _ ‹_›
    rw [same] at kept
    exact output _ kept
theorem closureMatches : Keeps (ResidentRuntime.internalizeClosureMatches · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureMatches
  post
  all_goals first
    | with_reducible exact Stay.refl _
    | rename_i e
      have kept := batch _ _ _ e
      first | exact output _ kept | exact output _ (((Stay.refl _).push _).trans kept)
end

section
open private internalizeSelected from Fir.Wasm.Emit.ResidentString
theorem String_selected (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Stay m.functions out.functions) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals first
      | exact Stay.map (ResidentString_rewrites none)
      | exact ((Post.mapError (increments _) _ (by assumption)).trans (Post.mapError (boxes _ _) _ (by assumption))).trans (Stay.map (ResidentString_rewrites none))
      | exact (Post.mapError (increments _) _ (by assumption)).trans (Stay.map (ResidentString_rewrites none))
      | exact (Post.mapError (boxes _ _) _ (by assumption)).trans (Stay.map (ResidentString_rewrites none))
theorem string_strict : Keeps (ResidentString.internalize · false) := fun _ => String_selected _ _ String_none
theorem string_available : Keeps (ResidentString.internalizeAvailable · false) := by
  intro m
  unfold ResidentString.internalizeAvailable
  post
  all_goals first | exact String_selected _ _ (absent_filter String_available_none _) | added
end

section
open private internalizeRuntimeOne internalizeRuntime from Fir.Wasm.Emit.ResidentFloat
theorem float_one (m : Fir.Wasm.Module) (op : RuntimeOp) :
    Post (fun out => Stay m.functions out.functions) (internalizeRuntimeOne m op) := by
  unfold internalizeRuntimeOne
  post
  all_goals
    added
    all_goals exact Stay.map (float_rewrites _ _)
theorem float_runtime (m : Fir.Wasm.Module) : Post (fun out => Stay m.functions out.functions) (internalizeRuntime m) := by
  unfold internalizeRuntime
  intro out ok
  dsimp only at ok
  rw [← Array.foldlM_toList] at ok
  revert ok
  generalize (Array.toList _) = xs
  intro ok
  induction xs generalizing m with
  | nil => cases ok; exact .refl _
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨c, first, ok⟩ := FirTalos.Linker.bind_ok ok
    exact (float_one _ _ _ first).trans (ih _ ok)
theorem float_strict : Keeps (ResidentFloat.internalize · false) := by
  intro m
  unfold ResidentFloat.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (float_runtime _ _ (by assumption)).trans (Stay.map (floatExternal_rewrites Float_none))
theorem float_available : Keeps (ResidentFloat.internalizeAvailable · false) := by
  intro m
  unfold ResidentFloat.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (float_runtime _ _ (by assumption)).trans (Stay.map (floatExternal_rewrites (absent_filter Float_none _)))
end

section
open private rewriteFunction installCacheAwareRewind from Fir.Wasm.Emit.ResidentCache
theorem rewind {a : Array Function} {m out : Fir.Wasm.Module} {n : Nat} (ok : installCacheAwareRewind m n = .ok out)
    (h : Stay a m.functions) : Stay a out.functions := by
  refine h.trans ?_
  revert out
  change Post (fun out : Fir.Wasm.Module => Stay m.functions out.functions) _
  unfold installCacheAwareRewind
  post
  all_goals
    refine Stay.map fun f ok => ?_
    rw [ite_eq_right (by simpa using ok.name)]
    exact .refl f
theorem cacheSets : Keeps (ResidentCache.internalizeCacheSets · false) := by
  intro m
  unfold ResidentCache.internalizeCacheSets
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | with_reducible exact Stay.refl _
    | (refine rewind (by assumption) ?_
       added
       all_goals exact Stay.map (ResidentCache_rewrites _))
    | (added
       all_goals exact Stay.map (ResidentCache_rewrites _))
end

theorem tailCalls {m : Fir.Wasm.Module} {out : TailCall.Result}
    (ok : TailCall.eliminateDirectSelfCalls m false = .ok out) : Stay m.functions out.module.functions := by
  unfold TailCall.eliminateDirectSelfCalls at ok
  cases ok
  have table := TailCall.rewriteFold m.functions
  have kept : Stay m.functions (m.functions.map fun f => (TailCall.rewriteFunction f).1) := Stay.map tail_same
  rw [← table] at kept
  exact kept

section
open private applyStep applySteps from Fir.Wasm.Emit.ResidentLinker
/-- Every step of the linker keeps every helper. -/
theorem step (step : ResidentLinker.Step) (m : Fir.Wasm.Module) :
    Post (fun out => Stay m.functions out.functions) (applyStep false step m) := by
  cases step <;> unfold applyStep <;> dsimp only
  all_goals first
    | refine HelperExports.transform_post ?_
      with_reducible first
      | exact allocator _
      | exact bigNumeric _
      | exact constructors _
      | exact natArithmetic _
      | exact natMod _
      | exact natMod_available _
      | exact natShift _
      | exact numeric _
      | exact numeric_available _
      | exact increments _
      | exact usize _
      | exact arrays _
      | exact arrays_trusted _
      | exact arrays_available _
      | exact arrays_availableTrusted _
      | exact fallbacks _
      | exact fallbacks_available _
      | exact fixedWidth _
      | exact getObjTagNat _
      | exact getTag _
      | exact isShared _
      | exact readProjections _
      | exact closureProjections _
      | exact closureMatches _
      | exact platform _
      | exact setters _
      | exact tagSetters _
      | exact immediateNaturals _
      | exact strings _
      | exact releases _
      | exact partialApplications _
      | exact scalarBoxes _
      | exact float_strict _
      | exact float_available _
      | exact string_strict _
      | exact string_available _
      | exact name_available _
      | exact hash_available _
      | exact byteArrays _
      | exact byteArrays_trusted _
      | exact cacheSets _
    | post
      all_goals exact tailCalls (FirTalos.Binary.CompiledAbi.mapError_ok ‹_›)
theorem steps : ∀ (xs : List ResidentLinker.Step) (m : Fir.Wasm.Module),
    Post (fun out => Stay m.functions out.functions) (applySteps false xs m)
  | [], m => by rw [applySteps]; exact .pure (.refl _)
  | s :: xs, m => by
    rw [applySteps]
    exact .bind _ (step s m) fun a g => fun out e => g.trans (steps xs a out e)
end

/-! ## A plan -/

/-- Helpers that call each other only. -/
def Group (fs : List Function) : Prop := ∀ f ∈ fs, Settled f ∧ Calls (fun n => ∃ g ∈ fs, g.name = n) f.body

/-- The helpers are in the module. -/
def Has (a : Array Function) (fs : List Function) : Prop := ∀ f ∈ fs, ∃ g ∈ a, Same f g

theorem Has.stay {a b : Array Function} {fs : List Function} (has : Has a fs) (group : Group fs) (stay : Stay a b) : Has b fs := fun f mem => by
  obtain ⟨g, at_, same⟩ := has f mem
  obtain ⟨h, at_, same'⟩ := stay g at_ (same.settled (group f mem).1)
  exact ⟨h, at_, same.trans same'⟩

section
open FirTalos.Linker (Code subst substOne subst_flatMap planCode batch_subst PlanResult persistentPlan planTargets_defined planTargets bind_ok)
open private rewriteFunctionBatch applyPersistentPlan RewritePlan RewritePlan.callSiteRewrites availableCallSiteRewrites callSiteRewritesForStep
  callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker

theorem subst_fixed {c : Code} (calls : ∀ n, P n → c (.declaration n) = [.call (.declaration n)]) (p : List Instruction)
    (ok : Calls P p) : subst c p = p :=
  RewriterMany.fixed (φ := substOne c) (by
    constructor
    · intro p; exact subst_flatMap c p
    · intros; rw [substOne]
    · intros; rw [substOne]
    · intros; rw [substOne]
    · intro i a b d e; cases i <;> first
        | (exact absurd rfl (a _)) | (exact absurd rfl (b _ _)) | (exact absurd rfl (d _ _)) | (exact absurd rfl (e _ _))
        | (rw [substOne] <;> simp)) (fun n h => by rw [substOne]; exact calls n h) p ok

theorem sites_outside (steps : Array ResidentLinker.Step) (m : Fir.Wasm.Module) : Outside (availableCallSiteRewrites steps m) := by
  intro x mem
  have mem := (Array.mem_filter.mp mem).1
  obtain ⟨s, _, mem⟩ := Array.mem_flatMap.mp mem
  suffices key : Outside (callSiteRewritesForStep s) from key x mem
  have big : Outside ResidentBigNumeric.callSiteRewrites := outside_of (by decide +kernel)
  cases s <;> first
    | exact outside_nil | exact runtime_outside | exact big | exact arithmetic_outside
    | exact array_outside | exact shift_outside | exact usize_outside

theorem plan_function {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult steps m n p plan)
    {fs : List Function} (has : Has m.functions fs) (group : Group fs) : Has n.functions fs := by
  intro f mem
  obtain ⟨g, at_, same⟩ := has f mem
  obtain ⟨out, mapped, eq⟩ := r.functions
  have settled := same.settled (group f mem).1
  have calls : Calls (fun n => ∃ g ∈ m.functions, g.name = n) g.body := by
    rw [same.body]
    refine Calls.imp (fun n ⟨h, at_, name⟩ => ?_) _ (group f mem).2
    obtain ⟨k, at_, same⟩ := has h at_
    exact ⟨k, at_, same.name.trans name⟩
  have one : ∀ h, rewriteFunctionBatch plan g = .ok h → Same g h := by
    intro h ok
    unfold rewriteFunctionBatch at ok
    obtain ⟨x, first, ok⟩ := bind_ok ok
    have refined := refine_same (RewritePlan.callSiteRewrites plan) g
    have first := FirTalos.Binary.CompiledAbi.mapError_ok first
    cases reserve_same (by rw [r.sites]; exact sites_outside _ _) (refined.settled settled) first
    split at ok
    · cases ok; exact refined
    · cases ok
      refine refined.trans ⟨rfl, rfl, rfl, rfl, ?_⟩
      dsimp only
      rw [batch_subst]
      refine subst_fixed (P := fun n => ∃ g ∈ m.functions, g.name = n) ?_ _ (by rw [refined.body]; exact calls)
      rintro n ⟨k, at_, rfl⟩
      rcases r.code (.declaration k.name) with keep | ⟨i, _, target, _⟩
      · exact keep
      · exact absurd (Array.mem_of_getElem? target) (planTargets_defined at_)
  obtain ⟨h, at_, ok⟩ := mapM_image mapped g at_
  exact ⟨h, by rw [eq]; exact Array.mem_append_left _ at_, same.trans (one h ok)⟩

/-- The helpers that a plan installs are in the result. -/
theorem plan_new {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult steps m n p plan)
    {fs : List Function} (has : Has p.functions fs) (real : ∀ f ∈ fs, f.body ≠ [] ∧ isHelper f.name = true) : Has n.functions fs := by
  intro f mem
  obtain ⟨g, at_, same⟩ := has f mem
  obtain ⟨out, _, eq⟩ := r.functions
  obtain ⟨body, name⟩ := real f mem
  refine ⟨g, ?_, same⟩
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp at_
  have big : m.functions.size + 1 ≤ i := by
    rcases Nat.lt_trichotomy i m.functions.size with small | rfl | big
    · have := r.headers i small
      rw [getElem!_pos p.functions i lt] at this
      exact absurd (same.body.symm.trans this) body
    · have := r.probe
      rw [getElem!_pos p.functions _ lt] at this
      rw [← same.name, this] at name
      exact absurd name (by decide +kernel)
    · exact big
  rw [eq]
  refine Array.mem_append_right _ (Array.mem_iff_getElem.mpr ⟨i - (m.functions.size + 1), by simp; omega, ?_⟩)
  rw [Array.getElem_extract]
  congr 1; omega
end

/-! ## The release helpers -/

section
theorem Calls.append {p q : List Instruction} : Calls P (p ++ q) ↔ Calls P p ∧ Calls P q := by
  induction p with
  | nil => rw [List.nil_append, Calls]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons i p ih => rw [List.cons_append, Calls, Calls, ih, and_assoc]

open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator

/-- The code has no call of `n` that is followed by the end. -/
def Open (f : Function) (p : List Instruction) : Prop := containsDirectSelfTailCall f p = false

theorem Open.cons {f : Function} {i : Instruction} {p : List Instruction} (not : ∀ n, i ≠ .call (.declaration n))
    (one : instructionContainsDirectSelfTailCall f i = false) (rest : Open f p) : Open f (i :: p) := by
  unfold Open containsDirectSelfTailCall
  split
  · next e => cases e; exact absurd rfl (not _)
  · next e => cases e; exact absurd rfl (not _)
  · next e => cases e; rw [one, rest]; rfl
  · rfl
theorem Open.call {f : Function} {n : Name} {i : Instruction} {p : List Instruction} (ret : i ≠ .ret) (set : ∀ x, i ≠ .localSet x)
    (rest : Open f (i :: p)) : Open f (.call (.declaration n) :: i :: p) := by
  unfold Open containsDirectSelfTailCall
  split
  · next e => cases e; exact absurd rfl ret
  · next e => cases e; exact absurd rfl (set _)
  · next e => cases e; rw [rest]; rfl
  · rfl

open ResidentRelease in
/-- The names that the release helpers call. -/
def releaseCall (n : Name) : Prop := n = decrementOnceName ∨ n = releaseHeaderName ∨ n = ResidentAllocator.recycleName

open ResidentRelease in
theorem finish_good (f : Function) (name : f.name = decrementOnceName) :
    Calls releaseCall (finishReleaseBody true) ∧ Open f (finishReleaseBody true) := by
  refine ⟨by simp [finishReleaseBody, Calls, CallsOne, releaseCall], ?_⟩
  unfold finishReleaseBody
  refine .cons (by simp) rfl ?_
  have other : (ResidentAllocator.recycleName == f.name) = false := by rw [name]; decide +kernel
  change containsDirectSelfTailCall f [.call (.declaration ResidentAllocator.recycleName), .ret] = false
  rw [containsDirectSelfTailCall]
  exact other

open ResidentRelease in
theorem owned_good (f : Function) (name : f.name = decrementOnceName) (d : Array AbiKind) :
    Calls releaseCall (descriptorOwnedFields d ++ finishReleaseBody true) ∧ Open f (descriptorOwnedFields d ++ finishReleaseBody true) := by
  unfold descriptorOwnedFields
  generalize d.toList.zipIdx = xs
  suffices ∀ xs : List (AbiKind × Nat), Calls releaseCall (xs.flatMap (fun (kind, index) => if kind.isObjectField then releaseCaptureChild index else []) ++ finishReleaseBody true) ∧
      Open f (xs.flatMap (fun (kind, index) => if kind.isObjectField then releaseCaptureChild index else []) ++ finishReleaseBody true) ∧
      ∃ x q, xs.flatMap (fun (kind, index) => if kind.isObjectField then releaseCaptureChild index else []) ++ finishReleaseBody true = .localGet x :: q from
    ⟨(this xs).1, (this xs).2.1⟩
  intro xs
  induction xs with
  | nil => exact ⟨(finish_good f name).1, (finish_good f name).2, _, _, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, b, y, q, eq⟩ := ih
    rw [List.flatMap_cons, List.append_assoc]
    dsimp only
    split
    · refine ⟨?_, ?_, _, _, rfl⟩
      · rw [Calls.append]
        exact ⟨by simp [releaseCaptureChild, Calls, CallsOne, releaseCall], a⟩
      · rw [eq] at b ⊢
        exact .cons (by simp) rfl (.cons (by simp) rfl (.cons (by simp) rfl (.call (by simp) (by simp) b)))
    · exact ⟨a, b, y, q, eq⟩

/-- Code that calls release helpers only and does not end in a call of `f`. -/
def Fine (f : Function) (p : List Instruction) : Prop := Calls releaseCall p ∧ Open f p

theorem Fine.nil {f : Function} : Fine f [] := ⟨by rw [Calls]; trivial, by unfold Open containsDirectSelfTailCall; rfl⟩
theorem Fine.cons {f : Function} {i : Instruction} {p : List Instruction} (plain : ∀ t, i ≠ .call t) (calls : CallsOne releaseCall i)
    (one : instructionContainsDirectSelfTailCall f i = false) (rest : Fine f p) : Fine f (i :: p) :=
  ⟨by rw [Calls]; exact ⟨calls, rest.1⟩, .cons (fun n => plain _) one rest.2⟩
theorem Fine.ifElse {f : Function} {a b p : List Instruction} (x : Fine f a) (y : Fine f b) (rest : Fine f p) : Fine f (.ifElse a b :: p) :=
  .cons (by simp) (by rw [CallsOne]; exact ⟨x.1, y.1⟩) (by rw [instructionContainsDirectSelfTailCall, x.2, y.2]; rfl) rest
theorem Fine.loop {f : Function} {l : Lean.FVarId} {b p : List Instruction} (x : Fine f b) (rest : Fine f p) : Fine f (.loop l b :: p) :=
  .cons (by simp) (by rw [CallsOne]; exact x.1) (by rw [instructionContainsDirectSelfTailCall]; exact x.2) rest
theorem Fine.call {f : Function} {n : Name} {i : Instruction} {p : List Instruction} (fine : releaseCall n) (ret : i ≠ .ret)
    (set : ∀ x, i ≠ .localSet x) (rest : Fine f (i :: p)) : Fine f (.call (.declaration n) :: i :: p) :=
  ⟨by rw [Calls, CallsOne]; exact ⟨fine, rest.1⟩, .call ret set rest.2⟩

/-- Go through code whose shape is known. -/
macro "fine" : tactic => `(tactic| repeat' first
  | assumption
  | exact Fine.nil
  | refine Fine.ifElse ?_ ?_ ?_
  | refine Fine.loop ?_ ?_
  | refine Fine.call (by simp [releaseCall]) (by simp) (by simp) ?_
  | refine Fine.cons (by simp) (by simp [CallsOne]) rfl ?_)

open ResidentRelease in
theorem slots_fine (f : Function) (name : f.name = decrementOnceName) (l : Lean.FVarId) : Fine f (slotReleaseBody l true) := by
  have last : Fine f (finishReleaseBody true) := finish_good f name
  unfold slotReleaseBody
  simp only [List.cons_append, List.nil_append]
  fine

open ResidentRelease in
theorem descriptors_fine (f : Function) (name : f.name = decrementOnceName) : ∀ (ds : List (Array AbiKind)) (i : Nat) (p : List Instruction),
    descriptorReleaseBody true ds i = .ok p → Fine f p
  | [], _, _, ok => by rw [descriptorReleaseBody] at ok; cases ok; fine
  | d :: ds, i, p, ok => by
    rw [descriptorReleaseBody] at ok
    obtain ⟨_, _, ok⟩ := FirTalos.Linker.bind_ok ok
    obtain ⟨_, _, ok⟩ := FirTalos.Linker.bind_ok ok
    obtain ⟨rest, more, ok⟩ := FirTalos.Linker.bind_ok ok
    cases ok
    have rest := descriptors_fine f name ds _ _ more
    have own : Fine f (descriptorOwnedFields d ++ finishReleaseBody true) := owned_good f name d
    simp only [equalsConst, List.cons_append, List.nil_append]
    fine

open ResidentRelease in
theorem body_fine (f : Function) (name : f.name = decrementOnceName) {ds : Array (Array AbiKind)} {p : List Instruction}
    (ok : decrementOnceBody ds true = .ok p) : Fine f p := by
  unfold decrementOnceBody alignedReleaseBody liveReleaseBody ordinaryReleaseBody lastReferenceReleaseBody ownedReleaseBody at ok
  simp only [bind_assoc, pure_bind] at ok
  obtain ⟨closure, more, ok⟩ := FirTalos.Linker.bind_ok ok
  cases ok
  have closure := descriptors_fine f name _ _ _ more
  have last : Fine f (finishReleaseBody true) := finish_good f name
  have fields : Fine f (constructorReleaseBody true) := slots_fine f name _
  have array : Fine f (arrayReleaseBody true) := slots_fine f name _
  simp only [equalsConst, opaqueReleaseBody, checkedNoop, probeCompleteHeader, persistentReleaseBody, decrementAboveOneBody,
    List.cons_append, List.nil_append]
  fine

open ResidentRelease ResidentAllocator in
/-- The helpers that release an object call each other only. -/
theorem release_group {ds : Array (Array AbiKind)} {g : Nat} {df : Function} (made : decrementOnceFunction ds true = .ok df) :
    Group [recycleFunction g, setFrontierFunction g, releaseHeaderFunction, df] ∧ df.name = decrementOnceName ∧
      ∀ f ∈ [recycleFunction g, setFrontierFunction g, releaseHeaderFunction, df], f.body ≠ [] ∧ isHelper f.name = true := by
  unfold decrementOnceFunction at made
  split at made
  · cases made
  obtain ⟨body, ok, made⟩ := FirTalos.Linker.bind_ok made
  obtain ⟨name, rfl⟩ : df.name = decrementOnceName ∧ df.body = body := by cases made; exact ⟨rfl, rfl⟩
  clear made
  have good := body_fine df name ok
  have named : ∀ n, releaseCall n → isHelper n = true := by
    rintro n (rfl | rfl | rfl) <;> decide +kernel
  have recycles : Fine (recycleFunction g) (recycleFunction g).body := by
    simp only [recycleFunction, validateCandidateBody, bucketAddressBody, List.cons_append, List.nil_append]
    fine
  have setter : Fine (setFrontierFunction g) (setFrontierFunction g).body := by
    simp only [setFrontierFunction, trapWhenTrue, requireAligned, pagesForEnd, List.cons_append, List.nil_append]
    fine
  have headers : Fine releaseHeaderFunction releaseHeaderFunction.body := by
    simp only [releaseHeaderFunction, List.cons_append, List.nil_append]
    fine
  refine ⟨?_, name, ?_⟩
  · have known : ∀ n, releaseCall n → ∃ h ∈ [recycleFunction g, setFrontierFunction g, releaseHeaderFunction, df], h.name = n := by
      rintro n (rfl | rfl | rfl)
      · exact ⟨df, by simp, name⟩
      · exact ⟨releaseHeaderFunction, by simp, rfl⟩
      · exact ⟨_, List.mem_cons_self .., rfl⟩
    intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨⟨by show ResidentAllocator.recycleName ≠ _; decide +kernel, Calls.imp named _ recycles.1, recycles.2⟩, Calls.imp known _ recycles.1⟩
    · exact ⟨⟨by show setFrontierName ≠ _; decide +kernel, Calls.imp named _ setter.1, setter.2⟩, Calls.imp known _ setter.1⟩
    · exact ⟨⟨by decide +kernel, Calls.imp named _ headers.1, headers.2⟩, Calls.imp known _ headers.1⟩
    · exact ⟨⟨by rw [name]; decide +kernel, Calls.imp named _ good.1, good.2⟩, Calls.imp known _ good.1⟩
  · intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨by simp [recycleFunction], by show isHelper recycleName = true; decide +kernel⟩
    · exact ⟨by simp [setFrontierFunction], by show isHelper setFrontierName = true; decide +kernel⟩
    · exact ⟨by simp [releaseHeaderFunction, releaseHeaderBody], by decide +kernel⟩
    · refine ⟨fun e => ?_, by rw [name]; decide +kernel⟩
      rw [e] at ok
      unfold decrementOnceBody at ok
      obtain ⟨_, _, ok⟩ := FirTalos.Linker.bind_ok ok
      cases ok

/-- A function of the module has this name, and later steps keep it. -/
def Named (m : Fir.Wasm.Module) (n : Name) : Prop := ∃ f ∈ m.functions, f.name = n ∧ Settled f

theorem Named.stay {m out : Fir.Wasm.Module} {n : Name} (h : Named m n) (stay : Stay m.functions out.functions) : Named out n :=
  let ⟨f, mem, name, ok⟩ := h
  let ⟨g, at_, same⟩ := stay f mem ok
  ⟨g, at_, same.name.trans name, same.settled ok⟩

theorem allocator_new (m : Fir.Wasm.Module) :
    Post (fun out => ∃ g, ResidentAllocator.recycleFunction g ∈ out.functions ∧ ResidentAllocator.setFrontierFunction g ∈ out.functions) (ResidentAllocator.install m false) := by
  unfold ResidentAllocator.install
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals exact ⟨m.cacheGlobalKinds.size + m.globals.size, Array.mem_append_right _ (by simp [ResidentAllocator.functions]),
    Array.mem_append_right _ (by simp [ResidentAllocator.functions])⟩

open ResidentRelease in
theorem releases_new (m : Fir.Wasm.Module) (named : Named m ResidentAllocator.recycleName) :
    Post (fun out => ∃ df, decrementOnceFunction m.closureDescriptors true = .ok df ∧ releaseHeaderFunction ∈ out.functions ∧ df ∈ out.functions)
      (internalizeReleases m false) := by
  have there : (specializeCheckedDecrements m).functions.any (·.name == ResidentAllocator.recycleName) = true := by
    obtain ⟨f, mem, name, _⟩ := named
    simp only [specializeCheckedDecrements, Array.any_map, Array.any_eq_true']
    exact ⟨f, mem, by simp [specializeCheckedDecrementFunction, name]⟩
  unfold internalizeReleases
  simp only [Bool.false_eq_true, ite_false, there]
  post
  all_goals
    refine ⟨_, by assumption, ?_, ?_⟩
    all_goals exact Array.mem_append_left _ (Array.mem_append_right _ (by simp))
end

section
open ResidentRelease ResidentAllocator
open FirTalos.Linker (bind_ok PlanResult persistentPlan probeModule)
open private applyStep applySteps applyPersistentPlan applyStepsPlanned helperTailCalls isTailCallStep requiresMaterializedBodies
  from Fir.Wasm.Emit.ResidentLinker

open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
theorem recycle_settled (g : Nat) : Settled (recycleFunction g) := by
  have fine : Fine (recycleFunction g) (recycleFunction g).body := by
    simp only [recycleFunction, validateCandidateBody, bucketAddressBody, List.cons_append, List.nil_append]
    fine
  refine ⟨by show recycleName ≠ _; decide +kernel, Calls.imp ?_ _ fine.1, fine.2⟩
  rintro n (rfl | rfl | rfl) <;> decide +kernel

/-- The descriptors in the module. -/
abbrev Table (m : Fir.Wasm.Module) (ds : Array (Array AbiKind)) : Prop := m.closureDescriptors = ds

theorem has_two {a : Array Function} {f g : Function} (h : f ∈ a ∧ g ∈ a) : Has a [f, g] := by
  intro x mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_, h.1, .refl _⟩
  · exact ⟨_, h.2, .refl _⟩

theorem step_table {s : ResidentLinker.Step} {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) : out.closureDescriptors = m.closureDescriptors :=
  congrArg Prod.snd (ClosureTables.step s m _ ok)

theorem alloc_step {m out : Fir.Wasm.Module} (ok : applyStep false .allocator m = .ok out) :
    ∃ g, recycleFunction g ∈ out.functions ∧ setFrontierFunction g ∈ out.functions := by
  unfold applyStep at ok
  exact HelperExports.transform_post (allocator_new m) _ ok

theorem release_step {m out : Fir.Wasm.Module} (named : Named m recycleName) (ok : applyStep false .releases m = .ok out) :
    ∃ df, decrementOnceFunction m.closureDescriptors true = .ok df ∧ releaseHeaderFunction ∈ out.functions ∧ df ∈ out.functions := by
  unfold applyStep at ok
  exact HelperExports.transform_post (releases_new m named) _ ok

theorem silent_nil : Calls (fun _ => False) [] := by rw [Calls]; trivial
theorem silent_cons {i : Instruction} {p : List Instruction} (one : CallsOne (fun _ => False) i) (rest : Calls (fun _ => False) p) :
    Calls (fun _ => False) (i :: p) := by rw [Calls]; exact ⟨one, rest⟩
theorem silent_if {a b : List Instruction} (x : Calls (fun _ => False) a) (y : Calls (fun _ => False) b) :
    CallsOne (fun _ => False) (.ifElse a b) := by rw [CallsOne]; exact ⟨x, y⟩
theorem recycle_silent (g : Nat) : Calls (fun _ => False) (recycleFunction g).body := by
  simp only [recycleFunction, validateCandidateBody, bucketAddressBody, List.cons_append, List.nil_append]
  repeat' first
    | exact silent_nil
    | refine silent_cons ?_ ?_
    | refine silent_if ?_ ?_
    | (simp [CallsOne]; done)

theorem recycle_group (g : Nat) : Group [recycleFunction g, setFrontierFunction g] := by
  intro f mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨recycle_settled g, Calls.imp (fun _ => False.elim) _ (recycle_silent g)⟩
  · have silent : Calls (fun _ => False) (setFrontierFunction g).body := by
      simp only [setFrontierFunction, trapWhenTrue, requireAligned, pagesForEnd, List.cons_append, List.nil_append]
      repeat' first
        | exact silent_nil
        | refine silent_cons ?_ ?_
        | refine silent_if ?_ ?_
        | (simp [CallsOne]; done)
    have fine : Fine (setFrontierFunction g) (setFrontierFunction g).body := by
      simp only [setFrontierFunction, trapWhenTrue, requireAligned, pagesForEnd, List.cons_append, List.nil_append]
      fine
    exact ⟨⟨by show setFrontierName ≠ _; decide +kernel, Calls.imp (fun _ => False.elim) _ silent, fine.2⟩,
      Calls.imp (fun _ => False.elim) _ silent⟩

/-- The helpers that `made` gives. -/
abbrev Release (ds : Array (Array AbiKind)) (a : Array Function) : Prop :=
  ∃ g df, decrementOnceFunction ds true = .ok df ∧ Has a [recycleFunction g, setFrontierFunction g, releaseHeaderFunction, df]

theorem Release.stay {ds : Array (Array AbiKind)} {a b : Array Function} (h : Release ds a) (stay : Stay a b) : Release ds b :=
  let ⟨g, df, made, has⟩ := h
  ⟨g, df, made, has.stay (release_group made).1 stay⟩

theorem recycle_named {m : Fir.Wasm.Module} {g : Nat} (h : Has m.functions [recycleFunction g, setFrontierFunction g]) : Named m recycleName :=
  let ⟨f, mem, same⟩ := h _ (List.mem_cons_self ..)
  ⟨f, mem, same.name, same.settled (recycle_settled g)⟩

/-- Steps with the releases, after the allocator. -/
theorem steps_release : ∀ (xs : List ResidentLinker.Step) (m p : Fir.Wasm.Module), .releases ∈ xs → Named m recycleName →
    applySteps false xs m = .ok p →
    ∃ df, decrementOnceFunction m.closureDescriptors true = .ok df ∧ Has p.functions [releaseHeaderFunction, df]
  | [], _, _, mem, _, _ => nomatch mem
  | s :: xs, m, p, mem, named, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, run⟩ := bind_ok ok
    by_cases here : s = .releases
    · subst here
      obtain ⟨df, made, one, two⟩ := release_step named first
      refine ⟨df, made, ?_⟩
      have settled := (release_group (g := 0) made).1
      intro f mem
      have at_ : f ∈ a.functions := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact one
        · exact two
      exact steps xs a p run f at_ (settled f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))).1
    · have mem : .releases ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm here)
      obtain ⟨df, made, has⟩ := steps_release xs a p mem (named.stay (step s m a first)) run
      exact ⟨df, by rw [← step_table first]; exact made, has⟩

/-- The allocator, and the releases if they come later. -/
theorem steps_allocator : ∀ (pre mid : List ResidentLinker.Step) (m p : Fir.Wasm.Module), applySteps false (pre ++ .allocator :: mid) m = .ok p →
    ∃ g, Has p.functions [recycleFunction g, setFrontierFunction g] ∧ (.releases ∈ mid →
      ∃ df, decrementOnceFunction m.closureDescriptors true = .ok df ∧ Has p.functions [recycleFunction g, setFrontierFunction g, releaseHeaderFunction, df])
  | [], mid, m, p, ok => by
    rw [List.nil_append, applySteps] at ok
    obtain ⟨a, first, ok⟩ := bind_ok ok
    obtain ⟨g, mem⟩ := alloc_step first
    have has := (has_two mem).stay (recycle_group g) (steps mid a p ok)
    refine ⟨g, has, fun later => ?_⟩
    obtain ⟨df, made, more⟩ := steps_release mid a p later (recycle_named (has_two mem)) ok
    refine ⟨df, by rw [← step_table first]; exact made, fun f mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact has _ (List.mem_cons_self ..)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact has _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact more f mem
  | s :: pre, mid, m, p, ok => by
    rw [List.cons_append, applySteps] at ok
    obtain ⟨a, first, ok⟩ := bind_ok ok
    obtain ⟨g, has, more⟩ := steps_allocator pre mid a p ok
    exact ⟨g, has, fun later => by rw [← step_table first]; exact more later⟩

theorem plan_keeps {xs : Array ResidentLinker.Step} {m n : Fir.Wasm.Module} (ok : applyPersistentPlan xs m = .ok n) {fs : List Function}
    (group : Group fs) (has : Has m.functions fs) : Has n.functions fs := by
  rcases persistentPlan xs m n ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact has
  · exact plan_function r has group

theorem plan_table {xs : Array ResidentLinker.Step} {m n : Fir.Wasm.Module} (ok : applyPersistentPlan xs m = .ok n) :
    n.closureDescriptors = m.closureDescriptors := congrArg Prod.snd (ClosureTables.persistent xs m n ok)

theorem recycle_real (g : Nat) : ∀ f ∈ [recycleFunction g, setFrontierFunction g], f.body ≠ [] ∧ isHelper f.name = true := by
  intro f mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨by simp [recycleFunction], by show isHelper recycleName = true; decide +kernel⟩
  · exact ⟨by simp [setFrontierFunction], by show isHelper setFrontierName = true; decide +kernel⟩

/-- A plan with the allocator in it. -/
theorem plan_allocator {xs : Array ResidentLinker.Step} {pre mid : List ResidentLinker.Step} (eq : xs.toList = pre ++ .allocator :: mid)
    {m n : Fir.Wasm.Module} (ok : applyPersistentPlan xs m = .ok n) :
    ∃ g, Has n.functions [recycleFunction g, setFrontierFunction g] ∧ (.releases ∈ mid →
      ∃ df, decrementOnceFunction m.closureDescriptors true = .ok df ∧ Has n.functions [recycleFunction g, setFrontierFunction g, releaseHeaderFunction, df]) := by
  rcases persistentPlan xs m n ok with ⟨none, _⟩ | ⟨p, plan, r⟩
  · have : xs.toList = [] := by simpa using none
    rw [this] at eq; simp at eq
  · obtain ⟨g, has, more⟩ := steps_allocator pre mid (probeModule m) p (eq ▸ r.steps)
    refine ⟨g, plan_new r has (recycle_real g), fun later => ?_⟩
    obtain ⟨df, made, has⟩ := more later
    exact ⟨df, made, plan_new r has (release_group made).2.2⟩

/-- A plan with the releases in it, after a plan with the allocator. -/
theorem plan_release {xs : Array ResidentLinker.Step} (mem : .releases ∈ xs.toList) {m n : Fir.Wasm.Module} {g : Nat}
    (has : Has m.functions [recycleFunction g, setFrontierFunction g]) (ok : applyPersistentPlan xs m = .ok n) : Release m.closureDescriptors n.functions := by
  have kept := plan_keeps ok (recycle_group g) has
  rcases persistentPlan xs m n ok with ⟨none, _⟩ | ⟨p, plan, r⟩
  · have : xs.toList = [] := by simpa using none
    rw [this] at mem; cases mem
  · have named : Named (probeModule m) recycleName := by
      obtain ⟨f, at_, same⟩ := has _ (List.mem_cons_self ..)
      refine ⟨{ f with body := [] }, ?_, same.name, ⟨(same.settled (recycle_settled g)).name, by rw [Calls]; trivial, ?_⟩⟩
      · exact Array.mem_push_of_mem _ (Array.mem_map.mpr ⟨f, at_, rfl⟩)
      · exact Fine.nil.2
    obtain ⟨df, made, has⟩ := steps_release xs.toList (probeModule m) p mem named r.steps
    refine ⟨g, df, made, fun f mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact kept _ (List.mem_cons_self ..)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact kept _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact plan_new r has (fun f mem => (release_group (g := g) made).2.2 f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))) f mem

theorem tails_stay (n : Nat) (m : Fir.Wasm.Module) : Stay m.functions (helperTailCalls n m).functions := by
  intro f mem ok
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  by_cases small : i < n
  · exact ⟨m.functions[i], Array.mem_iff_getElem.mpr ⟨i, by simpa [helperTailCalls] using lt, by simp [helperTailCalls, small]⟩, .refl _⟩
  · exact ⟨_, Array.mem_iff_getElem.mpr ⟨i, by simpa [helperTailCalls] using lt, by simp only [helperTailCalls, Array.getElem_mapIdx, small, ite_false]⟩, tail_same _ ok⟩

/-- What a run of the steps does from one batch to the next. -/
theorem planned_keeps (n : Nat) {fs : List Function} (group : Group fs) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m out : Fir.Wasm.Module), applyStepsPlanned n steps_ pending m = .ok out →
      Has m.functions fs → Has out.functions fs := by
  induction steps_ with
  | nil => intro pending m out ok has; rw [applyStepsPlanned] at ok; exact plan_keeps ok group has
  | cons s xs ih =>
    intro pending m out ok has
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, run⟩ := bind_ok ok
      exact ih _ _ _ run ((plan_keeps first group has).stay group (tails_stay n a))
    split at ok
    · obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      exact ih _ _ _ run ((plan_keeps first group has).stay group (step s a b second))
    · exact ih _ _ _ ok has

theorem Release.planned {ds : Array (Array AbiKind)} {n : Nat} {xs : List ResidentLinker.Step} {pending : Array ResidentLinker.Step}
    {m out : Fir.Wasm.Module} (h : Release ds m.functions) (ok : applyStepsPlanned n xs pending m = .ok out) : Release ds out.functions :=
  let ⟨g, df, made, has⟩ := h
  ⟨g, df, made, planned_keeps n (release_group made).1 xs _ _ _ ok has⟩

theorem planned_release (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m out : Fir.Wasm.Module) (g : Nat), applyStepsPlanned n steps_ pending m = .ok out →
      Has m.functions [recycleFunction g, setFrontierFunction g] → .releases ∈ pending.toList ++ steps_ → Release m.closureDescriptors out.functions := by
  induction steps_ with
  | nil =>
    intro pending m out g ok has mem
    rw [applyStepsPlanned] at ok
    exact plan_release (by simpa using mem) has ok
  | cons s xs ih =>
    intro pending m out g ok has mem
    rw [applyStepsPlanned] at ok
    split at ok
    · next tail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      by_cases now : .releases ∈ pending.toList
      · exact Release.planned ((plan_release now has first).stay (tails_stay n a)) run
      · have later : .releases ∈ xs := by
          rcases List.mem_append.mp mem with h | h
          · exact absurd h now
          · rcases List.mem_cons.mp h with rfl | h
            · cases tail
            · exact h
        have := ih #[] _ _ g run ((plan_keeps first (recycle_group g) has).stay (recycle_group g) (tails_stay n a)) (by simpa using later)
        rwa [show (helperTailCalls n a).closureDescriptors = m.closureDescriptors from (show _ = a.closureDescriptors from rfl).trans (plan_table first)] at this
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      by_cases now : .releases ∈ pending.toList
      · exact Release.planned ((plan_release now has first).stay (step s a b second)) run
      · have later : .releases ∈ xs := by
          rcases List.mem_append.mp mem with h | h
          · exact absurd h now
          · rcases List.mem_cons.mp h with rfl | h
            · cases materialized
            · exact h
        have := ih #[] _ _ g run ((plan_keeps first (recycle_group g) has).stay (recycle_group g) (step s a b second)) (by simpa using later)
        rwa [(step_table second).trans (plan_table first)] at this
    · exact ih _ _ _ g ok has (by simpa using mem)

/-- The linker installs the release helpers, and they come out as they were generated from the closure table. -/
theorem planned_all (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step) (m out : Fir.Wasm.Module) (pre mid : List ResidentLinker.Step),
      applyStepsPlanned n steps_ pending m = .ok out → pending.toList ++ steps_ = pre ++ .allocator :: mid → .releases ∈ mid →
      Release m.closureDescriptors out.functions := by
  induction steps_ with
  | nil =>
    intro pending m out pre mid ok eq mem
    rw [applyStepsPlanned] at ok
    obtain ⟨g, _, more⟩ := plan_allocator (by simpa using eq) ok
    obtain ⟨df, made, has⟩ := more mem
    exact ⟨g, df, made, has⟩
  | cons s xs ih =>
    intro pending m out pre mid ok eq mem
    have parts : s ≠ .allocator → (∃ c, pending.toList = pre ++ .allocator :: c ∧ mid = c ++ s :: xs) ∨ ∃ a, xs = a ++ .allocator :: mid := by
      intro other
      rcases List.append_eq_append_iff.mp eq with ⟨a, _, h⟩ | ⟨c, h, h'⟩
      · cases a with
        | nil => injection h with h _; exact absurd h other
        | cons x a => injection h with _ h; exact .inr ⟨a, h⟩
      · cases c with
        | nil => injection h' with h' _; exact absurd h'.symm other
        | cons x c => injection h' with h' h''; subst h'; exact .inl ⟨c, h, h''⟩
    have after : s ≠ .releases → ∀ c, mid = c ++ s :: xs → .releases ∈ c ∨ .releases ∈ xs := by
      intro other c eq
      rw [eq] at mem
      rcases List.mem_append.mp mem with h | h
      · exact .inl h
      · exact .inr ((List.mem_cons.mp h).resolve_left (Ne.symm other))
    rw [applyStepsPlanned] at ok
    split at ok
    · next tail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      have table : (helperTailCalls n a).closureDescriptors = m.closureDescriptors :=
        (show _ = a.closureDescriptors from rfl).trans (plan_table first)
      rcases parts (by rintro rfl; cases tail) with ⟨c, eq, eq'⟩ | ⟨a', eq⟩
      · obtain ⟨g, has, more⟩ := plan_allocator eq first
        rcases after (by rintro rfl; cases tail) c eq' with now | later
        · obtain ⟨df, made, has⟩ := more now
          exact Release.planned (Release.stay ⟨g, df, made, has⟩ (tails_stay n a)) run
        · have := planned_release n xs #[] _ _ g run (has.stay (recycle_group g) (tails_stay n a)) (by simpa using later)
          rwa [table] at this
      · have := ih #[] _ _ a' mid run (by simpa using eq) mem
        rwa [table] at this
    split at ok
    · next materialized =>
      obtain ⟨a, first, more_⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more_
      have table := (step_table second).trans (plan_table first)
      rcases parts (by rintro rfl; cases materialized) with ⟨c, eq, eq'⟩ | ⟨a', eq⟩
      · obtain ⟨g, has, more⟩ := plan_allocator eq first
        rcases after (by rintro rfl; cases materialized) c eq' with now | later
        · obtain ⟨df, made, has⟩ := more now
          exact Release.planned (Release.stay ⟨g, df, made, has⟩ (step s a b second)) run
        · have := planned_release n xs #[] _ _ g run (has.stay (recycle_group g) (step s a b second)) (by simpa using later)
          rwa [table] at this
      · have := ih #[] _ _ a' mid run (by simpa using eq) mem
        rwa [table] at this
    · exact ih _ _ _ pre mid ok (by simpa using eq) mem
end

/-! ## The binary -/

section
open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
open ResidentRelease ResidentAllocator
open FirTalos.Linker (bind_ok regl reglOne place prune_shape Free installBounds_keeps reserveRange_keeps installBounds_names reserveRange_names)
open private applyStepsPlanned sourceTailCalls helperTailCalls availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker

/-- The code does not use a global. -/
def Still (p : List Instruction) : Prop := ∀ ρ, regl ρ p = p

theorem Still.nil : Still [] := fun ρ => by rw [regl]
theorem Still.cons {i : Instruction} {p : List Instruction} (one : ∀ ρ, reglOne ρ i = i) (rest : Still p) : Still (i :: p) :=
  fun ρ => by rw [regl, one, rest]
theorem Still.ifElse {a b : List Instruction} (x : Still a) (y : Still b) : ∀ ρ, reglOne ρ (.ifElse a b) = .ifElse a b :=
  fun ρ => by rw [reglOne, x, y]
theorem Still.loop {l : Lean.FVarId} {b : List Instruction} (x : Still b) : ∀ ρ, reglOne ρ (.loop l b) = .loop l b :=
  fun ρ => by rw [reglOne, x]

macro "still" : tactic => `(tactic| repeat' first
  | assumption
  | exact Still.nil
  | refine Still.cons ?_ ?_
  | refine Still.ifElse ?_ ?_
  | refine Still.loop ?_
  | (intro ρ; rw [reglOne] <;> simp; done))

theorem finish_still : Still (finishReleaseBody true) := by
  simp only [finishReleaseBody, ite_true, List.cons_append, List.nil_append]
  still
theorem owned_still (d : Array AbiKind) : Still (descriptorOwnedFields d ++ finishReleaseBody true) := by
  unfold descriptorOwnedFields
  generalize d.toList.zipIdx = xs
  induction xs with
  | nil => exact finish_still
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc]
    dsimp only
    split
    · simp only [releaseCaptureChild, List.cons_append, List.nil_append]
      still
    · exact ih
theorem slots_still (l : Lean.FVarId) : Still (slotReleaseBody l true) := by
  have last := finish_still
  unfold slotReleaseBody
  simp only [List.cons_append, List.nil_append]
  still
theorem descriptors_still : ∀ (ds : List (Array AbiKind)) (i : Nat) (p : List Instruction), descriptorReleaseBody true ds i = .ok p → Still p
  | [], _, _, ok => by rw [descriptorReleaseBody] at ok; cases ok; still
  | d :: ds, i, p, ok => by
    rw [descriptorReleaseBody] at ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨rest, more, ok⟩ := bind_ok ok
    cases ok
    have rest := descriptors_still ds _ _ more
    have own := owned_still d
    simp only [equalsConst, List.cons_append, List.nil_append]
    still
theorem body_still {ds : Array (Array AbiKind)} {p : List Instruction} (ok : decrementOnceBody ds true = .ok p) : Still p := by
  unfold decrementOnceBody alignedReleaseBody liveReleaseBody ordinaryReleaseBody lastReferenceReleaseBody ownedReleaseBody at ok
  simp only [bind_assoc, pure_bind] at ok
  obtain ⟨closure, more, ok⟩ := bind_ok ok
  cases ok
  have closure := descriptors_still _ _ _ more
  have last := finish_still
  have fields : Still (constructorReleaseBody true) := slots_still _
  have array : Still (arrayReleaseBody true) := slots_still _
  simp only [equalsConst, opaqueReleaseBody, checkedNoop, probeCompleteHeader, persistentReleaseBody, decrementAboveOneBody,
    List.cons_append, List.nil_append]
  still

/-- The helpers are in the module, except for those that are not used. -/
def Kept (a : Array Function) (fs : List Function) : Prop := ∀ f ∈ fs, (∃ g ∈ a, g.name = f.name) → ∃ g ∈ a, Same f g

theorem setter_place (ρ : Nat → Nat) (g : Nat) : regl ρ (setFrontierFunction g).body = (setFrontierFunction (ρ g)).body := by
  simp only [setFrontierFunction, trapWhenTrue, requireAligned, pagesForEnd, List.cons_append, List.nil_append]
  simp [regl, reglOne]

theorem recycle_place (ρ : Nat → Nat) (g : Nat) : regl ρ (recycleFunction g).body = (recycleFunction (ρ g)).body := by
  have rest : ∀ g, ∃ p, (recycleFunction g).body = .globalGet g .uint32 :: p ∧ Still p ∧ ∀ g', (recycleFunction g').body = .globalGet g' .uint32 :: p := by
    intro g
    refine ⟨_, rfl, ?_, fun _ => rfl⟩
    simp only [validateCandidateBody, bucketAddressBody, List.cons_append, List.nil_append]
    still
  obtain ⟨p, eq, still_, all⟩ := rest g
  rw [eq, all, regl, still_, reglOne]

theorem kept_prune {ds : Array (Array AbiKind)} {m out : Fir.Wasm.Module} {exports : Array Name} (h : Release ds m.functions)
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    ∃ g df, decrementOnceFunction ds true = .ok df ∧ Kept out.functions [recycleFunction g, setFrontierFunction g, releaseHeaderFunction, df] := by
  obtain ⟨g, df, made, has⟩ := h
  obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape ok
  generalize place names at_ old new = ρ at pruned
  refine ⟨ρ g, df, made, ?_⟩
  have key : ∀ f ∈ [recycleFunction g, setFrontierFunction g, releaseHeaderFunction, df], ∀ f', f'.name = f.name → f'.params = f.params → f'.results = f.results →
      f'.locals = f.locals → f'.body = regl ρ f.body → (∃ h ∈ out.functions, h.name = f'.name) → ∃ h ∈ out.functions, Same f' h := by
    intro f mem f' name params results locals body ⟨h, there, same⟩
    obtain ⟨k, in_, kept⟩ := has f mem
    have there : h ∈ out.functions.toList := by simpa using there
    rw [pruned.functions] at there
    obtain ⟨h', mem', rfl⟩ := List.mem_map.mp there
    have alive := (List.mem_filter.mp mem').2
    refine ⟨{ k with body := regl ρ k.body }, ?_, kept.name.trans name.symm, kept.params.trans params.symm, kept.results.trans results.symm,
      kept.locals.trans (by rw [locals]), by rw [body]; exact congrArg _ kept.body⟩
    have : { k with body := regl ρ k.body } ∈ out.functions.toList := by
      rw [pruned.functions]
      refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using in_, ?_⟩, rfl⟩
      rw [kept.name, ← name, ← same]; exact alive
    simpa using this
  intro f mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact key (recycleFunction g) (by simp) _ rfl rfl rfl rfl (recycle_place ρ g).symm
  · exact key (setFrontierFunction g) (by simp) _ rfl rfl rfl rfl (setter_place ρ g).symm
  · refine key releaseHeaderFunction (by simp) _ rfl rfl rfl rfl ?_
    have : Still releaseHeaderFunction.body := by
      simp only [releaseHeaderFunction, releaseHeaderBody, List.cons_append, List.nil_append]
      still
    exact (this ρ).symm
  · refine key f (by simp) _ rfl rfl rfl rfl ?_
    have : Still f.body := by
      have made := made
      unfold decrementOnceFunction at made
      split at made
      · cases made
      obtain ⟨body, ok, made⟩ := bind_ok made
      cases made
      exact body_still ok
    exact (this ρ).symm

theorem Kept.of_has {a : Array Function} {fs : List Function} (h : Has a fs) : Kept a fs := fun f mem _ => h f mem

/-- The release helpers are in the output as they were generated, except for those that are not used. -/
abbrev Shipped (ds : Array (Array AbiKind)) (a : Array Function) : Prop :=
  ∃ g df, decrementOnceFunction ds true = .ok df ∧ Kept a [recycleFunction g, setFrontierFunction g, releaseHeaderFunction, df]

/-- The steps have the releases after the allocator. -/
abbrev Ordered (xs : Array ResidentLinker.Step) : Prop :=
  ∃ pre mid, xs.toList = pre ++ .allocator :: mid ∧ .releases ∈ mid

theorem linkModule_ships {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module} (once : policy.validateEachStep = false)
    (order : Ordered policy.steps) (ok : ResidentLinker.linkModule policy m = .ok out) : Shipped m.closureDescriptors out.functions := by
  obtain ⟨pre, mid, order, later⟩ := order
  unfold ResidentLinker.linkModule at ok
  rw [once] at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  have core : ∀ routed s x : Fir.Wasm.Module, ClosureTables.tables routed = ClosureTables.tables m →
      sourceTailCalls policy.steps (if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }
        else { routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps routed)) }) = .ok s →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x → Release m.closureDescriptors x.functions := by
    intro routed s x first tails steps
    have same : ClosureTables.tables s = ClosureTables.tables m := by
      refine (ClosureTables.sourceTails tails).trans (Eq.trans ?_ first)
      split <;> rfl
    have table : s.closureDescriptors = m.closureDescriptors := congrArg Prod.snd same
    rw [← table]
    exact planned_all _ _ #[] s x pre mid steps (by simpa using order) later
  split at ok
  case h_2 => cases ok
  cases pub : policy.publicExports with
  | none =>
    simp only [pub] at ok
    obtain ⟨_, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, tails, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, steps, ok⟩ := bind_ok ok
    obtain ⟨_, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨g, df, made, has⟩ := core m s _ rfl tails steps
    exact ⟨g, df, made, .of_has has⟩
  | some exports =>
    simp only [pub] at ok
    obtain ⟨routed, first, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, tails, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, steps, ok⟩ := bind_ok ok
    obtain ⟨y, pruned, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact kept_prune (core routed s x (ClosureTables.route (CompiledAbi.mapError_ok first)) tails steps) (CompiledAbi.transform_ok pruned)

theorem link_ships {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (once : policy.validateEachStep = false) (order : Ordered policy.steps)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) : Shipped m.closureDescriptors out.functions := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have linked : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert linked
    cases ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨g, df, made, kept⟩ := linkModule_ships (by exact once) (by exact order) linked
  have table : p.closureDescriptors = m.closureDescriptors := congrArg Prod.snd (ClosureTables.installFunctions first)
  refine ⟨g, df, table ▸ made, fun f mem ⟨h, at_, same⟩ => ?_⟩
  have free : Free f.name := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · show Free recycleName
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · show Free setFrontierName
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · show Free releaseHeaderName
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    · rw [(release_group (g := 0) made).2.1]
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have there : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, memK, eq⟩ := reserveRange_names last at_
    rcases installBounds_names memK with bad | ⟨k', memK', eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) free.2.1
    · exact ⟨k', memK', eq'.trans (eq.trans same)⟩
  obtain ⟨k, at_, same⟩ := kept f mem there
  have named : Free k.name := same.name ▸ free
  exact ⟨k, reserveRange_keeps last (installBounds_keeps _ _ at_ named) named.1, same⟩

theorem available_order (m : Fir.Wasm.Module) :
    Ordered (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps) := by
  have eq : ResidentLinker.commonSteps.toList = [.getTag, .isShared, .getObjTagNatAvailable, .readProjections] ++ .allocator ::
      [.closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications, .setters, .increments,
        .releases, .tagSetters, .cacheSets, .scalarBoxesAvailable] := rfl
  have core : ∀ p : ResidentLinker.Step → Bool, p .allocator = true → p .releases = true →
      Ordered (ResidentLinker.commonSteps.filter p ++ ResidentLinker.closedApplicationFamilySteps) := by
    intro p one two
    refine ⟨_, _, by rw [Array.toList_append, Array.toList_filter, eq, List.filter_append, List.filter_cons_of_pos one,
      List.append_assoc, List.cons_append], ?_⟩
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨by simp, two⟩)
  exact core _ rfl rfl

/-- **The release helpers of the binary are the generated ones.** The helper that decrements, the one that marks a
dead header and the one that recycles come out of the whole linker as they were generated, with the closure table of
the lowered program, for every program. A helper can only be missing when nothing uses it. -/
theorem compiled_ships {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : Fir.Compiler.Contract.BinaryArtifact}
    (success : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    Shipped art.source.closureDescriptors art.linked.functions := by
  unfold Fir.Compiler.Contract.compileBinaryArtifact at success
  obtain ⟨source, _, success⟩ := bind_ok success
  dsimp only at success
  obtain ⟨⟨linked, d⟩, made, success⟩ := bind_ok success
  have made := CompiledAbi.mapError_ok made
  have order := available_order (BinaryNames.prepare source)
  have same := link_ships (policy := ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare source) _) rfl
    (by unfold ResidentLinker.closedApplicationAvailablePolicy; exact order) made
  rw [(ClosureTables.prepared source).2] at same
  have shape : art.linked = linked ∧ art.source = source := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at success
    repeat' first
      | split at success
      | cases success
    all_goals exact ⟨rfl, rfl⟩
  rw [shape.1, shape.2]
  exact same
end

end FirTalos.Binary.HelperStays

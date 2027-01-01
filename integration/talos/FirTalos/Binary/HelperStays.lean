module

public import FirTalos.Binary.DecideNames
public import FirTalos.Binary.LinkerFinal
public import FirTalos.Binary.HelperExports
public import FirTalos.Binary.LinkerClosureTables
import all FirTalos.Binary.LinkerKeep
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentConstructor
import all Fir.Wasm.Emit.ResidentLiteral
import all Fir.Wasm.Emit.ResidentMutation
import all Fir.Wasm.Emit.ResidentReferenceCount
import all Fir.Wasm.Emit.ResidentNumeric
import all Fir.Wasm.Emit.ResidentFallback
import all Fir.Wasm.Emit.ResidentByteArray
import all Fir.Wasm.Emit.ResidentHash
import all Fir.Wasm.Emit.ResidentNatArithmetic
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentString
import all Fir.Wasm.Emit.ResidentUSize
import all Fir.Wasm.Emit.ResidentFixedWidth
import all Fir.Wasm.Emit.ResidentNatMod
import all Fir.Wasm.Emit.ResidentPlatform
import all Fir.Wasm.Emit.ResidentName
import all Fir.Wasm.Emit.ResidentRuntime
import all Fir.Wasm.Emit.ResidentFloat
import all Fir.Wasm.Emit.ResidentScalarBox
import all Fir.Wasm.Emit.ResidentNatShift
import all Fir.Wasm.Emit.ResidentClosureAllocation
import all Fir.Wasm.Emit.ResidentCallSite
import all Fir.Wasm.Emit.ResidentBigNumeric
import all Fir.Wasm.Emit.ResidentLinker
import all Fir.Wasm.Emit.ResidentAllocator
import all Fir.Wasm.Emit.ResidentCache
import all Fir.Wasm.Emit.TailCall

/-!
# Helpers stay as they are installed

The code of a helper calls other helpers only. Every later step of the linker
replaces calls of runtime operations and of external Lean declarations, so it
leaves the code of the helper alone.
-/

@[expose] public section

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
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

/-- The name of a linker helper: one component that starts with `fir_`. The step for big numbers replaces
the calls of the operations on small numbers, so those do not count. -/
def isHelper : Name → Bool
  | .str .anonymous s => "fir_".toList.isPrefixOf s.toList &&
      !(ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).contains (.str .anonymous s)
  | _ => false

/-- `isHelper` with a body that `decide` can evaluate. -/
def isHelperC : Name → Bool
  | .str .anonymous s => "fir_".toList.isPrefixOf s.toList &&
      !(ResidentNumeric.externalDeclarations.toList.map ResidentNumeric.externalName).any
        (DecideNames.nameEq (.str .anonymous s))
  | _ => false

theorem isHelper_eq (n : Name) : isHelper n = isHelperC n := by
  unfold isHelper isHelperC
  split
  · simp only [← Array.contains_toList, Array.toList_map, List.contains_eq_any_beq, DecideNames.name_beq_eq]
  · rfl

/-- Decides a closed statement about equality of names, membership in a list of names and `isHelper`. -/
macro "decide_names" : tactic => `(tactic| (
  try simp only [isHelper_eq, ← Array.all_toList, Array.mem_def, ← List.contains_iff_mem,
    ← Array.contains_toList, List.contains_eq_any_beq, DecideNames.name_beq_eq, ne_eq, ← DecideNames.nameEq_iff]
  decide +kernel))

mutual
/-- Every call in the code is a call of a declaration in `P` or of a runtime operation in `W`.
Without `W` no runtime operation is called. -/
def Calls (P : Name → Prop) (p : List Instruction) (W : RuntimeOp → Prop := fun _ => False) : Prop :=
  match p with
  | [] => True
  | i :: is => CallsOne P i W ∧ Calls P is W
termination_by sizeOf p
def CallsOne (P : Name → Prop) (i : Instruction) (W : RuntimeOp → Prop := fun _ => False) : Prop :=
  match i with
  | .call (.declaration n) => P n
  | .call (.runtime op) => W op
  | .block _ b => Calls P b W
  | .loop _ b => Calls P b W
  | .ifElse a b => Calls P a W ∧ Calls P b W
  | _ => True
termination_by sizeOf i
end

mutual
theorem Calls.imp {P Q : Name → Prop} {W : RuntimeOp → Prop} (h : ∀ n, P n → Q n) : ∀ p, Calls P p W → Calls Q p W
  | [], _ => by rw [Calls]; trivial
  | i :: is, ok => by rw [Calls] at ok ⊢; exact ⟨CallsOne.imp h i ok.1, Calls.imp h is ok.2⟩
termination_by p => sizeOf p
theorem CallsOne.imp {P Q : Name → Prop} {W : RuntimeOp → Prop} (h : ∀ n, P n → Q n) : ∀ i, CallsOne P i W → CallsOne Q i W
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

variable {P : Name → Prop} {W : RuntimeOp → Prop} {φ : Instruction → Instruction}

mutual
theorem Rewriter.fixed (w : Rewriter φ) (calls : ∀ n, P n → φ (.call (.declaration n)) = .call (.declaration n))
    (runs : ∀ op, W op → φ (.call (.runtime op)) = .call (.runtime op)) :
    ∀ p : List Instruction, Calls P p W → p.map φ = p
  | [], _ => rfl
  | i :: is, ok => by
    rw [Calls] at ok
    rw [List.map_cons, w.fixedOne calls runs i ok.1, w.fixed calls runs is ok.2]
termination_by p => sizeOf p
theorem Rewriter.fixedOne (w : Rewriter φ) (calls : ∀ n, P n → φ (.call (.declaration n)) = .call (.declaration n))
    (runs : ∀ op, W op → φ (.call (.runtime op)) = .call (.runtime op)) :
    ∀ i : Instruction, CallsOne P i W → φ i = i
  | .call (.declaration n), ok => by rw [CallsOne] at ok; exact calls n ok
  | .call (.runtime op), ok => by rw [CallsOne] at ok; exact runs op ok
  | .block l b, ok => by rw [CallsOne] at ok; rw [w.block, w.fixed calls runs b ok]
  | .loop l b, ok => by rw [CallsOne] at ok; rw [w.loop, w.fixed calls runs b ok]
  | .ifElse a b, ok => by rw [CallsOne] at ok; rw [w.ifElse, w.fixed calls runs a ok.1, w.fixed calls runs b ok.2]
  | i, ok => by
    cases i
    case call t => cases t <;> rw [CallsOne] at ok <;> first | exact calls _ ok | exact runs _ ok
    case block l b => rw [CallsOne] at ok; rw [w.block, w.fixed calls runs b ok]
    case loop l b => rw [CallsOne] at ok; rw [w.loop, w.fixed calls runs b ok]
    case ifElse a b => rw [CallsOne] at ok; rw [w.ifElse, w.fixed calls runs a ok.1, w.fixed calls runs b ok.2]
    all_goals exact w.other _ (by simp) (by simp) (by simp) (by simp)
termination_by i => sizeOf i
end

/-- All pointwise resident substitutions have this control flow. -/
theorem Rewriter.mapCalls (rename : Name → Name) (resolve : RuntimeOp → Option Name) :
    Rewriter (Instruction.mapCalls rename resolve) where
  block _ _ := by rw [Instruction.mapCalls]
  loop _ _ := by rw [Instruction.mapCalls]
  ifElse _ _ := by rw [Instruction.mapCalls]
  other i a b c d := by
    cases i
    case call => exact absurd rfl (a _)
    case block => exact absurd rfl (b _ _)
    case loop => exact absurd rfl (c _ _)
    case ifElse => exact absurd rfl (d _ _)
    all_goals simp [Instruction.mapCalls]

/-- The code of a helper: it calls helpers only. -/
structure Settled (f : Function) : Prop where
  name : f.name ≠ ResidentAllocator.rewindName
  calls : Calls (fun n => isHelper n = true) f.body
  /-- The function does not call itself at its end. -/
  tail : containsDirectSelfTailCall f f.body = false

/-- A helper that may call itself at its end: `Settled` without `tail`. The linker's last pass can rewrite such a function. -/
structure Firm (f : Function) : Prop where
  name : f.name ≠ ResidentAllocator.rewindName
  calls : Calls (fun n => isHelper n = true) f.body

theorem Settled.firm {f : Function} (ok : Settled f) : Firm f := ⟨ok.name, ok.calls⟩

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

theorem Same.firm {f g : Function} (same : Same f g) (ok : Firm f) : Firm g where
  name := by rw [same.name]; exact ok.name
  calls := by rw [same.body]; exact ok.calls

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

/-! ### Blocks at their places

The linker reads the code for an operation from a probe: a function that has one block
for each operation and for each external declaration. A step that does not know an
operation leaves its block alone, but it can change the blocks beside it. -/

/-- The body has blocks only. -/
structure Cells (f : Function) : Prop where
  name : f.name ≠ ResidentAllocator.rewindName
  blocks : ∀ i ∈ f.body, ∃ l b, i = .block l b

/-- The blocks of `f` that call helpers and operations in `W` only are in `g`, at the same places. -/
structure Beside (W : RuntimeOp → Prop) (f g : Function) : Prop where
  name : g.name = f.name
  cells : Cells g
  stays : ∀ (j : Nat) l b, f.body[j]? = some (.block l b) → Calls (fun n => isHelper n = true) b W → g.body[j]? = some (.block l b)

/-- What a step does to one function: a helper stays, and so do blocks with operations in `W`. -/
structure Link (W : RuntimeOp → Prop) (f g : Function) : Prop where
  name : g.name = f.name
  same : Settled f → Same f g
  cells : Cells f → Beside W f g
  /-- No step but the last pass looks at the call at the end of a helper. -/
  firm : Firm f → Same f g

theorem Link.refl (f : Function) : Link W f f := ⟨rfl, fun _ => .refl f, fun ok => ⟨rfl, ok, fun _ _ _ h _ => h⟩, fun _ => .refl f⟩
theorem Link.trans {f g h : Function} (a : Link W f g) (b : Link W g h) : Link W f h where
  name := b.name.trans a.name
  same ok := (a.same ok).trans (b.same ((a.same ok).settled ok))
  firm ok := (a.firm ok).trans (b.firm ((a.firm ok).firm ok))
  cells ok := by
    have x := a.cells ok
    have y := b.cells x.cells
    exact ⟨y.name.trans x.name, y.cells, fun j l p at_ c => y.stays j l p (x.stays j l p at_ c) c⟩

theorem Cells.map {f g : Function} {φ : Instruction → Instruction} (block : ∀ l b, ∃ b', φ (.block l b) = .block l b')
    (fixed : ∀ l b, Calls (fun n => isHelper n = true) b W → φ (.block l b) = .block l b)
    (body : g.body = f.body.map φ) (name : g.name = f.name) (ok : Cells f) : Beside W f g where
  name := name
  cells := ⟨by rw [name]; exact ok.name, by
    rw [body]
    intro i mem
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨l, b, rfl⟩ := ok.blocks j inside
    obtain ⟨b', eq⟩ := block l b
    exact ⟨l, b', eq⟩⟩
  stays j l b at_ c := by rw [body, List.getElem?_map, at_]; exact congrArg some (fixed l b c)

theorem Rewriter.link (w : Rewriter φ) (calls : ∀ n, isHelper n = true → φ (.call (.declaration n)) = .call (.declaration n))
    (runs : ∀ op, W op → φ (.call (.runtime op)) = .call (.runtime op)) (f : Function) : Link W f { f with body := f.body.map φ } where
  name := rfl
  same ok := ⟨rfl, rfl, rfl, rfl, w.fixed calls (W := fun _ => False) (fun _ h => h.elim) _ ok.calls⟩
  firm ok := ⟨rfl, rfl, rfl, rfl, w.fixed calls (W := fun _ => False) (fun _ h => h.elim) _ ok.calls⟩
  cells := Cells.map (fun l b => ⟨_, w.block l b⟩) (fun l b c => by rw [w.block, w.fixed calls runs b c]) rfl rfl

/-- Each function of `a` is in `b`, at the same place. -/
def Track (W : RuntimeOp → Prop) (a b : Array Function) : Prop := ∀ (i : Nat) f, a[i]? = some f → ∃ g, b[i]? = some g ∧ Link W f g

theorem Track.stay {a b : Array Function} (t : Track W a b) : Stay a b := fun f mem ok => by
  obtain ⟨i, at_⟩ := Array.getElem?_of_mem mem
  obtain ⟨g, at_, link⟩ := t i f at_
  exact ⟨g, Array.mem_of_getElem? at_, link.same ok⟩
/-- A helper that may call itself at its end is in `b` too, at the same place. -/
theorem Track.firm {a b : Array Function} (t : Track W a b) {i : Nat} {f : Function} (at_ : a[i]? = some f) (ok : Firm f) :
    ∃ g, b[i]? = some g ∧ Same f g :=
  let ⟨g, there, link⟩ := t i f at_
  ⟨g, there, link.firm ok⟩
theorem Track.refl (a : Array Function) : Track W a a := fun _ f at_ => ⟨f, at_, .refl f⟩
theorem Track.trans {a b c : Array Function} (x : Track W a b) (y : Track W b c) : Track W a c := fun i f at_ => by
  obtain ⟨g, at_, fg⟩ := x i f at_
  obtain ⟨h, at_, gh⟩ := y i g at_
  exact ⟨h, at_, fg.trans gh⟩
theorem Track.append {a b : Array Function} (c : Array Function) (x : Track W a b) : Track W a (b ++ c) := fun i f at_ => by
  obtain ⟨g, at_, link⟩ := x i f at_
  exact ⟨g, by rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp at_).1]; exact at_, link⟩
theorem Track.push {a b : Array Function} (c : Function) (x : Track W a b) : Track W a (b.push c) := by
  rw [Array.push_eq_append]; exact x.append _
theorem Track.map {a : Array Function} {φ : Function → Function} (link : ∀ f, Link W f (φ f)) : Track W a (a.map φ) :=
  fun i f at_ => ⟨φ f, by rw [Array.getElem?_map, at_]; rfl, link f⟩
theorem Track.mapM {ε : Type} {a b : Array Function} {φ : Function → Except ε Function}
    (link : ∀ f g, φ f = .ok g → Link W f g) (ok : a.mapM φ = .ok b) : Track W a b := fun i f at_ => by
  have list : ∀ (xs : List Function) (ys : List Function), xs.mapM φ = .ok ys → ∀ (i : Nat) f, xs[i]? = some f → ∃ g, ys[i]? = some g ∧ φ f = .ok g := by
    intro xs
    induction xs with
    | nil => intro _ _ i f at_; simp at at_
    | cons x xs ih =>
      intro ys ok i f at_
      rw [List.mapM_cons] at ok
      obtain ⟨y, hy, ok⟩ := FirTalos.Linker.bind_ok ok
      obtain ⟨zs, hz, ok⟩ := FirTalos.Linker.bind_ok ok
      cases ok
      cases i with
      | zero => cases at_; exact ⟨y, rfl, hy⟩
      | succ i => exact ih zs hz i f at_
  obtain ⟨g, at_, eq⟩ := list _ _ (FirTalos.Binary.CompiledAbi.mapM_at ok) i f (by simpa using at_)
  exact ⟨g, by simpa using at_, link f g eq⟩
theorem Track.foldlM {ε α : Type} {φ : Array Function → α → Except ε (Array Function)}
    (each : ∀ a x b, φ a x = .ok b → Track W a b) {xs : Array α} {a b : Array Function} (ok : xs.foldlM φ a = .ok b) : Track W a b := by
  rw [← Array.foldlM_toList] at ok
  revert a
  induction xs.toList with
  | nil => intro a ok; cases ok; exact .refl _
  | cons x xs ih =>
    intro a ok
    rw [List.foldlM_cons] at ok
    obtain ⟨c, first, ok⟩ := FirTalos.Linker.bind_ok ok
    exact (each _ _ _ first).trans (ih ok)

/-- None of the operations in `W` is one of `p`. -/
def Spares (W : RuntimeOp → Prop) (p : RuntimeOp → Bool) : Prop := ∀ op, W op → p op = false

theorem Spares.not {p : RuntimeOp → Bool} {op : RuntimeOp} (free : Spares W p) (yes : p op = true) : ¬W op := fun w => by
  rw [free op w] at yes; cases yes

/-- Everything that a loop builds comes from an entry. -/
theorem mapM_all {ε α β : Type} {φ : α → Except ε β} {Q : β → Prop} {a : List α} {b : List β} (ok : a.mapM φ = .ok b)
    (each : ∀ x ∈ a, Post Q (φ x)) : ∀ y ∈ b, Q y := by
  induction a generalizing b with
  | nil => cases ok; intro y mem; cases mem
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, hy, ok⟩ := FirTalos.Linker.bind_ok ok
    obtain ⟨zs, hz, ok⟩ := FirTalos.Linker.bind_ok ok
    cases ok
    intro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact each x (by simp) _ hy
    · exact ih hz (fun x mem => each x (by simp [mem])) z mem
theorem mapM_every {ε α β : Type} {φ : α → Except ε β} {Q : β → Prop} {a : Array α} {b : Array β} (ok : a.mapM φ = .ok b)
    (each : ∀ x ∈ a, Post Q (φ x)) : ∀ y ∈ b, Q y := by
  rw [Array.mapM_eq_mapM_toList] at ok
  cases e : a.toList.mapM φ with
  | error _ => rw [e] at ok; cases ok
  | ok ys =>
    rw [e] at ok; cases ok
    exact fun y mem => mapM_all e (fun x mem => each x (by simpa using mem)) y (by simpa using mem)
theorem numbered {ops : Array RuntimeOp} {p : RuntimeOp → Bool} {x : RuntimeOp × Nat} (mem : x ∈ (ops.filter p).toList.zipIdx) : p x.1 = true := by
  have := List.mem_zipIdx_iff_getElem?.mp mem
  exact (Array.mem_filter.mp (Array.mem_toList_iff.mp (List.mem_of_getElem? this))).2

/-- A table with entries for operations of `p` only has none for `W`. -/
theorem no_entry {β δ : Type} {op : β → RuntimeOp} {name : β → δ} {p : RuntimeOp → Bool} {n : Nat} (free : Spares W p) {bs : Array β}
    (all : ∀ b ∈ bs, p (op b) = true) :
    ∀ o, W o → (bs.foldl (fun t b => t.insert (op b) (name b)) (Std.HashMap.emptyWithCapacity n)).get? o = none := by
  intro o w
  rw [← Array.foldl_toList]
  have key : ∀ (xs : List β) (t : Std.HashMap RuntimeOp δ), (∀ b ∈ xs, p (op b) = true) → t.get? o = none →
      (xs.foldl (fun t b => t.insert (op b) (name b)) t).get? o = none := by
    intro xs
    induction xs with
    | nil => intro t _ h; exact h
    | cons x xs ih =>
      intro t all h
      refine ih _ (fun b mem => all b (by simp [mem])) ?_
      have ne : (op x == o) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl
        have := all x (by simp); rw [free _ w] at this; cases this
      simp only [Std.HashMap.get?_eq_getElem?] at h ⊢
      rw [Std.HashMap.getElem?_insert, ne]; exact h
  exact key _ _ (fun b mem => all b (by simpa using mem)) (by simp)
theorem no_pair {ops : Array RuntimeOp} {p : RuntimeOp → Bool} {name : Nat → Name} (free : Spares W p) :
    ∀ o, W o → ((ops.filter p).toList.zipIdx.map fun (x : RuntimeOp × Nat) => (x.1, name x.2)).find? (·.1 == o) = none := by
  intro o w
  rw [List.find?_eq_none]
  intro x mem eq
  obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
  have := numbered inside
  rw [beq_iff_eq.mp eq, free o w] at this; cases this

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

/-- The family-specific obligations concern only the targets of calls. -/
theorem link_mapCalls (rename : Name → Name) (resolve : RuntimeOp → Option Name)
    (calls : ∀ n, isHelper n = true → rename n = n)
    (runs : ∀ op, W op → resolve op = none) (f : Function) :
    Link W f { f with body := f.body.map (Instruction.mapCalls rename resolve) } :=
  Rewriter.link (Rewriter.mapCalls rename resolve)
    (fun n h => by rw [Instruction.mapCalls, calls n h])
    (fun op h => by rw [Instruction.mapCalls, runs op h]) f

private theorem link_externals (externalName : Name → Name) {ds : Array Name}
    (clean : ds.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (Instruction.mapCalls
      (fun n => if ds.contains n then externalName n else n) (fun _ => none)) } :=
  link_mapCalls _ _ (fun n h => by rw [absent clean h]; rfl) (fun _ _ => rfl) f

private theorem link_external (decl helper : Name) (clean : isHelper decl = false) (f : Function) :
    Link W f { f with body := f.body.map (Instruction.mapCalls
      (fun n => if n == decl then helper else n) (fun _ => none)) } :=
  link_mapCalls _ _ (fun n h => by
    apply ite_eq_right
    intro same
    rw [beq_iff_eq.mp same, clean] at h
    contradiction) (fun _ _ => rfl) f

private theorem link_runtime {op : RuntimeOp} (free : ¬W op) (name : Name) (f : Function) :
    Link W f { f with body := f.body.map (Instruction.mapCalls id
      (fun o => if o == op then some name else none)) } :=
  link_mapCalls id _ (fun _ _ => rfl)
    (fun o h => by apply ite_eq_right; intro e; exact free (beq_iff_eq.mp e ▸ h)) f

section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentRelease
private theorem ResidentRelease_rewrites {r : List (RuntimeOp × Name)} (free : ∀ op, W op → r.find? (·.1 == op) = none) (f : Function) : Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_mapCalls id _ (fun _ _ => rfl) (fun op h => by simp [free op h]) f
end
section
open Fir.Wasm.Emit.ResidentCache (rewriteInstruction)
theorem ResidentCache_rewrites {r : List (RuntimeOp × Name)} (free : ∀ op, W op → r.find? (·.1 == op) = none) (f : Function) : Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_mapCalls id _ (fun _ _ => rfl) (fun op h => by simp [free op h]) f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentConstructor
private theorem ResidentConstructor_rewrites {r : Std.HashMap RuntimeOp Name} (free : ∀ op, W op → r.get? op = none) (f : Function) : Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_mapCalls id r.get? (fun _ _ => rfl) free f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentLiteral
private theorem ResidentLiteral_rewrites {r : Std.HashMap RuntimeOp Name} (free : ∀ op, W op → r.get? op = none) (f : Function) : Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_mapCalls id r.get? (fun _ _ => rfl) free f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentMutation
private theorem ResidentMutation_rewrites {r : Std.HashMap RuntimeOp Name} (free : ∀ op, W op → r.get? op = none) (f : Function) : Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_mapCalls id r.get? (fun _ _ => rfl) free f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentReferenceCount
private theorem ResidentReferenceCount_rewrites {r : Std.HashMap RuntimeOp Name} (free : ∀ op, W op → r.get? op = none) (f : Function) : Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_mapCalls id r.get? (fun _ _ => rfl) free f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNumeric
private theorem ResidentNumeric_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_externals ResidentNumeric.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentFallback
private theorem ResidentFallback_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_externals ResidentFallback.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentByteArray
private theorem ResidentByteArray_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_externals ResidentByteArray.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentHash
private theorem ResidentHash_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_externals ResidentHash.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic
private theorem ResidentNatArithmetic_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_externals ResidentNatArithmetic.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentArray
private theorem ResidentArray_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_externals ResidentArray.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentString
private theorem ResidentString_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_externals ResidentString.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentUSize
private theorem ResidentUSize_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_externals ResidentUSize.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentFixedWidth
private theorem ResidentFixedWidth_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_externals ResidentFixedWidth.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatMod
private theorem ResidentNatMod_rewrites (f : Function) :
    Link W f { f with body := f.body.map rewriteInstruction } :=
  link_external ResidentNatMod.declaration ResidentNatMod.helperName (by decide) f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentPlatform
private theorem ResidentPlatform_rewrites (f : Function) :
    Link W f { f with body := f.body.map rewriteInstruction } :=
  link_external ResidentPlatform.declaration ResidentPlatform.helperName (by decide) f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentName
private theorem ResidentName_rewrites (f : Function) :
    Link W f { f with body := f.body.map rewriteInstruction } :=
  link_external ResidentName.declaration ResidentName.helperName (by decide) f
end
section
open private rewriteRuntimeInstructionBatch from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (rewriteRuntimeInstruction)
theorem runtime_rewrites {op : RuntimeOp} (free : ¬W op) (name : Name) (f : Function) :
    Link W f { f with body := f.body.map (rewriteRuntimeInstruction op name) } :=
  link_runtime free name f
private theorem runtimeBatch_link {r : Std.HashMap RuntimeOp Name} (free : ∀ op, W op → r.get? op = none) (f : Function) :
    Link W f { f with body := f.body.map (rewriteRuntimeInstructionBatch r) } :=
  link_mapCalls id r.get? (fun _ _ => rfl) free f
private theorem runtimeBatch_rewrites (r : Std.HashMap RuntimeOp Name) (f : Function) (ok : Settled f) :
    Same f { f with body := f.body.map (rewriteRuntimeInstructionBatch r) } :=
  (runtimeBatch_link (W := fun _ => False) (fun _ h => h.elim) f).same ok
end
section
open private rewriteExternalInstruction from Fir.Wasm.Emit.ResidentFloat
open Fir.Wasm.Emit.ResidentFloat (rewriteRuntimeInstruction)
theorem float_rewrites {op : RuntimeOp} (free : ¬W op) (name : Name) (f : Function) :
    Link W f { f with body := f.body.map (rewriteRuntimeInstruction op name) } :=
  link_runtime free name f
private theorem floatExternal_rewrites {r : Array Name} (none : r.all (fun n => !isHelper n) = true) (f : Function) :
    Link W f { f with body := f.body.map (rewriteExternalInstruction r) } :=
  link_externals ResidentFloat.externalName none f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox
open Fir.Wasm.Emit.ResidentScalarBox (Binding Binding.operation)
private theorem box_rewrites {r : Array Binding} (free : ∀ op, W op → r.find? (fun b => Binding.operation b == op) = none) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction r) } :=
  link_mapCalls _ _
    (fun n h => by rw [absent (by simp [ResidentScalarBox.externalDeclarations, isHelper]) h]; rfl)
    (fun op h => by simp [free op h]) f
end
section
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatShift
private theorem shift_rewrites (a b : Bool) (f : Function) :
    Link W f { f with body := f.body.map (rewriteInstruction a b) } :=
  link_mapCalls _ _ (fun n h => by
    rw [ite_eq_right, ite_eq_right] <;> intro e <;>
      rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp e).2] at h <;> revert h <;> decide)
    (fun _ _ => rfl) f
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
theorem RewriterMany.fixed {ψ φ} (w : RewriterMany ψ φ) (calls : ∀ n, P n → φ (.call (.declaration n)) = [.call (.declaration n)])
    (runs : ∀ op, W op → φ (.call (.runtime op)) = [.call (.runtime op)]) :
    ∀ p : List Instruction, Calls P p W → ψ p = p
  | [], _ => by rw [w.list]; rfl
  | i :: is, ok => by
    rw [Calls] at ok
    have rest := w.fixed calls runs is ok.2
    rw [w.list] at rest ⊢
    rw [List.flatMap_cons, w.fixedOne calls runs i ok.1, rest]; rfl
termination_by p => sizeOf p
theorem RewriterMany.fixedOne {ψ φ} (w : RewriterMany ψ φ) (calls : ∀ n, P n → φ (.call (.declaration n)) = [.call (.declaration n)])
    (runs : ∀ op, W op → φ (.call (.runtime op)) = [.call (.runtime op)]) :
    ∀ i : Instruction, CallsOne P i W → φ i = [i]
  | i, ok => by
    cases i
    case call t => cases t <;> rw [CallsOne] at ok <;> first | exact calls _ ok | exact runs _ ok
    case block l b => rw [CallsOne] at ok; rw [w.block, w.fixed calls runs b ok]
    case loop l b => rw [CallsOne] at ok; rw [w.loop, w.fixed calls runs b ok]
    case ifElse a b => rw [CallsOne] at ok; rw [w.ifElse, w.fixed calls runs a ok.1, w.fixed calls runs b ok.2]
    all_goals exact w.other _ (by simp) (by simp) (by simp) (by simp)
termination_by i => sizeOf i
end

theorem RewriterMany.link {ψ φ} (w : RewriterMany ψ φ) (calls : ∀ n, isHelper n = true → φ (.call (.declaration n)) = [.call (.declaration n)])
    (runs : ∀ op, W op → φ (.call (.runtime op)) = [.call (.runtime op)]) (f : Function) : Link W f { f with body := ψ f.body } where
  name := rfl
  same ok := ⟨rfl, rfl, rfl, rfl, w.fixed calls (fun _ h => h.elim) _ ok.calls⟩
  firm ok := ⟨rfl, rfl, rfl, rfl, w.fixed calls (fun _ h => h.elim) _ ok.calls⟩
  cells ok := by
    have shape : ψ f.body = f.body.map fun i => (φ i).headD i := by
      rw [w.list]
      have key : ∀ p : List Instruction, (∀ i ∈ p, ∃ l b, i = .block l b) → p.flatMap φ = p.map fun i => (φ i).headD i := by
        intro p
        induction p with
        | nil => intro _; rfl
        | cons i p ih =>
          intro all
          obtain ⟨l, b, rfl⟩ := all i (by simp)
          rw [List.flatMap_cons, List.map_cons, ih fun j mem => all j (by simp [mem]), w.block]; rfl
      exact key _ ok.blocks
    refine Cells.map (φ := fun i => (φ i).headD i) (fun l b => ⟨ψ b, by simp only [w.block]; rfl⟩) (fun l b c => ?_) shape rfl ok
    simp only [w.block, w.fixed calls runs b c]; rfl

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
open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentClosureAllocation
open Fir.Wasm.Emit.ResidentClosureAllocation (RewriteBinding)
private theorem closure_rewrites {r : Std.HashMap RuntimeOp RewriteBinding} (free : ∀ op, W op → r.get? op = none) (f : Function) :
    Link W f { f with body := rewriteInstructions r f.body } :=
  RewriterMany.link (φ := rewriteInstruction r) (by rewriterMany rewriteInstructions rewriteInstruction)
    (fun n _ => by rw [rewriteInstruction] <;> simp) (fun op h => by rw [rewriteInstruction, free op h]) f
end

section
open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentCallSite
open Fir.Wasm.Emit.ResidentCallSite (rewriteFunction instructionCalls)

/-- No rewrite is for calls of a helper. -/
def Outside (r : Array ResidentCallSite.Rewrite) : Prop := ∀ x ∈ r, ∀ n, isHelper n = true → x.target ≠ .declaration n
/-- No rewrite is for operations in `W`. -/
def Away (W : RuntimeOp → Prop) (r : Array ResidentCallSite.Rewrite) : Prop := ∀ x ∈ r, ∀ op, W op → x.target ≠ .runtime op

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

theorem reserve_firm {r : Array ResidentCallSite.Rewrite} (out : Outside r) {f g : Function} (ok : Firm f)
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

theorem reserve_same {r : Array ResidentCallSite.Rewrite} (out : Outside r) {f g : Function} (ok : Settled f)
    (h : ResidentCallSite.reserveLocals r f = .ok g) : g = f := reserve_firm out ok.firm h

theorem refine_same (r : Array ResidentCallSite.Rewrite) (f : Function) : Same f (ResidentCallSite.refineFunctionLocals r f) := by
  unfold ResidentCallSite.refineFunctionLocals
  extract_lets start
  obtain ⟨a, b, c, d, e⟩ := refineLoop r (f.locals.size * (r.size + 1)) start
  exact ⟨a, b, c, e, d⟩

theorem reserve_link {r : Array ResidentCallSite.Rewrite} (out : Outside r) {f g : Function}
    (h : ResidentCallSite.reserveLocals r f = .ok g) : Link W f g where
  name := (FirTalos.Linker.reserveLocals_keeps h).name
  same ok := by cases reserve_same out ok h; exact .refl f
  firm ok := by cases reserve_firm out ok h; exact .refl f
  cells ok := by
    have k := FirTalos.Linker.reserveLocals_keeps h
    have body : g.body = f.body := by rw [k.body, FirTalos.Linker.subst_keep]
    exact ⟨k.name, ⟨by rw [k.name]; exact ok.name, by rw [body]; exact ok.blocks⟩, fun j l b at_ _ => by rw [body]; exact at_⟩
theorem refine_link (r : Array ResidentCallSite.Rewrite) (f : Function) : Link W f (ResidentCallSite.refineFunctionLocals r f) where
  name := (refine_same r f).name
  same _ := refine_same r f
  firm _ := refine_same r f
  cells ok := by
    have k := refine_same r f
    exact ⟨k.name, ⟨by rw [k.name]; exact ok.name, by rw [k.body]; exact ok.blocks⟩, fun j l b at_ _ => by rw [k.body]; exact at_⟩

theorem callSite_rewrites {r : Array ResidentCallSite.Rewrite} (out : Outside r) (away : Away W r) (f g : Function)
    (h : rewriteFunction r f = .ok g) : Link W f g := by
  unfold rewriteFunction at h
  obtain ⟨x, first, h⟩ := FirTalos.Linker.bind_ok h
  cases h
  refine (refine_link r f).trans ((reserve_link out first).trans
    (RewriterMany.link (φ := rewriteInstruction r) (by rewriterMany rewriteInstructions rewriteInstruction) (fun n h => ?_) (fun op h => ?_) x))
  · rw [rewriteInstruction]
    have none : r.find? (·.target == .declaration n) = none := by
      rw [Array.find?_eq_none]
      exact fun x mem e => out x mem n h (beq_iff_eq.mp e)
    rw [none]
  · rw [rewriteInstruction]
    have none : r.find? (·.target == .runtime op) = none := by
      rw [Array.find?_eq_none]
      exact fun x mem e => away x mem op h (beq_iff_eq.mp e)
    rw [none]

theorem callSites {r : Array ResidentCallSite.Rewrite} (out : Outside r) (away : Away W r) {m : Fir.Wasm.Module} {b : Array Function}
    (ok : ResidentCallSite.rewriteModuleFunctions r m = .ok b) : Track W m.functions b := by
  unfold ResidentCallSite.rewriteModuleFunctions at ok
  obtain ⟨_, _, ok⟩ := FirTalos.Linker.bind_ok ok
  exact Track.mapM (callSite_rewrites out away) ok
end

section
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementInstructions)
theorem specialize_fixed (none : Spares W ResidentRelease.isRelease) (ls : LocalKinds) : ∀ p, Calls (fun n => isHelper n = true) p W → specializeCheckedDecrementInstructions ls p = p
  | [], _ => by rw [specializeCheckedDecrementInstructions]
  | i :: is, ok => by
    rw [Calls] at ok
    have rest := specialize_fixed none ls is ok.2
    have away : ∀ a o q, is ≠ .call (.runtime (.dec a true o)) :: q := by
      intro a o q e
      have := ok.2
      rw [e, Calls, CallsOne] at this
      exact absurd (none _ this.1) (by simp [ResidentRelease.isRelease])
    cases i
    case block l b =>
      have one := ok.1
      rw [CallsOne] at one
      rw [specializeCheckedDecrementInstructions, rest, specialize_fixed none ls b one]
    case loop l b =>
      have one := ok.1
      rw [CallsOne] at one
      rw [specializeCheckedDecrementInstructions, rest, specialize_fixed none ls b one]
    case ifElse a b =>
      have one := ok.1
      rw [CallsOne] at one
      rw [specializeCheckedDecrementInstructions, rest, specialize_fixed none ls a one.1, specialize_fixed none ls b one.2]
    all_goals
      rw [specializeCheckedDecrementInstructions, rest] <;>
        first | (intros; contradiction) | (intros; exact away _ _ _ (by assumption))
termination_by p => sizeOf p
theorem specialize_blocks (ls : LocalKinds) : ∀ p : List Instruction, (∀ i ∈ p, ∃ l b, i = .block l b) →
    specializeCheckedDecrementInstructions ls p = p.map fun
      | .block l b => .block l (specializeCheckedDecrementInstructions ls b)
      | i => i
  | [], _ => by rw [specializeCheckedDecrementInstructions]; rfl
  | i :: is, ok => by
    obtain ⟨l, b, rfl⟩ := ok i (by simp)
    rw [specializeCheckedDecrementInstructions, specialize_blocks ls is fun j mem => ok j (by simp [mem])]
    · rfl
    all_goals simp
theorem specialize_same (none : Spares W ResidentRelease.isRelease) (f : Function) :
    Link W f (ResidentRelease.specializeCheckedDecrementFunction f) where
  name := rfl
  same ok := ⟨rfl, rfl, rfl, rfl, specialize_fixed (W := fun _ => False) (fun _ h => h.elim) _ _ ok.calls⟩
  firm ok := ⟨rfl, rfl, rfl, rfl, specialize_fixed (W := fun _ => False) (fun _ h => h.elim) _ _ ok.calls⟩
  cells ok := Cells.map (fun l b => ⟨_, rfl⟩) (fun l b c => by dsimp only; rw [specialize_fixed none _ b c]) (specialize_blocks _ _ ok.blocks) rfl ok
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
open private rewriteInstruction from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (rewriteFunction replacementNames)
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
theorem big_rewrites (f : Function) : Link W f (rewriteFunction f) :=
  link_mapCalls (fun n => (replacementNames.get? n).getD n) (fun _ => none)
    (fun n h => by rw [replaced n h]; rfl) (fun _ _ => rfl) f
end

/-! ## The steps -/



/-- The step keeps every helper, and it does not touch the operations in `W`. -/
abbrev Keeps (W : RuntimeOp → Prop) {ε : Type} (link : Fir.Wasm.Module → Except ε Fir.Wasm.Module) : Prop :=
  ∀ m, Post (fun out => Track W m.functions out.functions) (link m)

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


/-- The entries of a table are for the operations that the step looks for. -/
macro "entries" free:term : tactic => `(tactic| (
  refine no_entry $free ?_
  refine mapM_every (by assumption) fun x mem => ?_
  have good := by first
    | exact numbered (List.mem_toArray.mp mem)
    | exact (Array.mem_filter.mp mem).2
  post
  all_goals exact good))

/-- A loop whose state has the functions in it. -/
theorem Track.forInOf {ε α σ : Type} (π : σ → Array Function) {φ : α → σ → Except ε (ForInStep σ)}
    (each : ∀ x a r, φ x a = .ok r → Track W (π a) (π r.value)) {xs : Array α} {a b : σ} (ok : forIn xs a φ = .ok b) : Track W (π a) (π b) := by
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
theorem Track.forIn {ε α : Type} {φ : α → Array Function → Except ε (ForInStep (Array Function))}
    (each : ∀ x a r, φ x a = .ok r → Track W a r.value) {xs : Array α} {a b : Array Function} (ok : forIn xs a φ = .ok b) : Track W a b :=
  Track.forInOf id each ok

/-- Go through the functions that a step adds. -/
macro "added" : tactic => `(tactic| repeat' first
  | with_reducible exact Track.refl _
  | refine Track.append _ ?_
  | refine Track.push _ ?_
  | split)

theorem allocator : Keeps W (ResidentAllocator.install · false) := by
  intro m
  unfold ResidentAllocator.install
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals added
section
open Fir.Wasm.Emit.ResidentConstructor (installBinding)
theorem ResidentConstructor_installs {a b : Array Function} {x : _} (ok : installBinding a x = .ok b) : Track W a b := by
  have : Post (fun b => Track W a b) (installBinding a x) := by
    unfold installBinding
    post
    all_goals added
  exact this _ ok
theorem constructors (free : Spares W ResidentConstructor.isConstructor) : Keeps W (ResidentConstructor.internalizeConstructors · false) := by
  intro m
  unfold ResidentConstructor.internalizeConstructors
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine .trans (Track.map (ResidentConstructor_rewrites ?_)) (Track.foldlM (fun _ _ _ => ResidentConstructor_installs) (by assumption))
    entries free
end
section
open Fir.Wasm.Emit.ResidentLiteral (installBinding)
theorem ResidentLiteral_installs {a b : Array Function} {x : _} (ok : installBinding a x = .ok b) : Track W a b := by
  have : Post (fun b => Track W a b) (installBinding a x) := by
    unfold installBinding
    post
    all_goals added
  exact this _ ok
open Fir.Wasm.Emit.ResidentLiteral (internalizeMatching)
theorem literals {p : RuntimeOp → Bool} (free : Spares W p) (m : Fir.Wasm.Module) :
    Post (fun out => Track W m.functions out.functions) (internalizeMatching p m false) := by
  unfold internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine .trans (Track.map (ResidentLiteral_rewrites ?_)) (Track.foldlM (fun _ _ _ => ResidentLiteral_installs) (by assumption))
    entries free
theorem immediateNaturals (free : Spares W ResidentLiteral.isNaturalLiteral) : Keeps W (ResidentLiteral.internalizeImmediateNaturals · false) := fun _ => literals free _
theorem strings (free : Spares W ResidentLiteral.isStringLiteral) : Keeps W (ResidentLiteral.internalizeStrings · false) := fun _ => literals free _
end
section
open Fir.Wasm.Emit.ResidentScalarBox (installBinding Binding Binding.operation runtimeName?)
theorem ResidentScalarBox_installs {a b : Array Function} {x : _} (ok : installBinding a x = .ok b) : Track W a b := by
  have : Post (fun b => Track W a b) (installBinding a x) := by
    unfold installBinding
    post
    all_goals added
  exact this _ ok
theorem one_op {op : RuntimeOp} (h : ¬W op) : ∀ o ∈ #[op], ¬W o := by intro o mem; rw [List.mem_toArray.mp mem |> List.mem_singleton.mp]; exact h
theorem box_none {ops : Array RuntimeOp} {bs : Array Binding} {φ : RuntimeOp → Except ResidentScalarBox.LinkError Binding} (free : ∀ op ∈ ops, ¬W op)
    (made : ops.mapM φ = .ok bs) (same : ∀ op, Post (fun b => Binding.operation b = op) (φ op) := by intro op; post; all_goals rfl) :
    ∀ op, W op → bs.find? (fun b => Binding.operation b == op) = none := by
  intro o w
  rw [Array.find?_eq_none]
  intro b mem eq
  have := mapM_every (Q := fun b => ¬W (Binding.operation b)) made (fun x mem b e => by show ¬W (Binding.operation b); rw [same x b e]; exact free x mem) b mem
  rw [beq_iff_eq.mp eq] at this
  exact this w
theorem boxes (m : Fir.Wasm.Module) {ops : Array RuntimeOp} (free : ∀ op ∈ ops, ¬W op) :
    Post (fun out => Track W m.functions out.functions) (ResidentScalarBox.internalizeOperations m ops false) := by
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals refine .trans (Track.map (box_rewrites (box_none free (by assumption)))) (Track.foldlM (fun _ _ _ => ResidentScalarBox_installs) (by assumption))
theorem box_one {op : RuntimeOp} (h : ¬W op) (m : Fir.Wasm.Module) :
    Post (fun out => Track W m.functions out.functions) (ResidentScalarBox.internalizeOperations m #[op] false) := boxes m (one_op h)
theorem scalarBoxes (free : Spares W (runtimeName? · |>.isSome)) : Keeps W (ResidentScalarBox.internalizeAvailable · false) := fun _ =>
  boxes _ fun op mem => free.not (Array.mem_filter.mp mem).2
end
theorem increments (free : Spares W ResidentReferenceCount.isIncrement) : Keeps W (ResidentReferenceCount.internalizeIncrements · false) := by
  intro m
  unfold ResidentReferenceCount.internalizeIncrements
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine ((Track.refl _).push _).trans ((Track.map (ResidentReferenceCount_rewrites ?_)).trans (Track.forIn (fun x a r ok => ?_) (by assumption)))
    · entries free
    revert r
    change Post (fun r : ForInStep (Array Function) => Track W a r.value) _
    post
    all_goals added
/-- The registries of external declarations have no helpers. -/
theorem Numeric_none : (ResidentNumeric.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem Hash_none : (ResidentHash.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem String_none : (ResidentString.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem NatArithmetic_none : (ResidentNatArithmetic.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem USize_none : (ResidentUSize.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem FixedWidth_none : (ResidentFixedWidth.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem Float_none : (ResidentFloat.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem Array_available_none : (ResidentArray.availableExternalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem String_available_none : (ResidentString.availableExternalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem Array_none : (ResidentArray.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem ByteArray_none : (ResidentByteArray.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem Fallback_none : (ResidentFallback.externalDeclarations.all fun n => !isHelper n) = true := by decide_names
theorem numeric : Keeps W (ResidentNumeric.internalize · false) := by
  intro m
  unfold ResidentNumeric.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Track.map (ResidentNumeric_rewrites (absent_filter Numeric_none _))
theorem numeric_available : Keeps W (ResidentNumeric.internalizeAvailable · false) := by
  intro m
  unfold ResidentNumeric.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Track.map (ResidentNumeric_rewrites (absent_filter Numeric_none _))
theorem natMod : Keeps W (ResidentNatMod.internalize · false) := by
  intro m
  unfold ResidentNatMod.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Track.map ResidentNatMod_rewrites
theorem natMod_available : Keeps W (ResidentNatMod.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatMod.internalizeAvailable ResidentNatMod.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Track.map ResidentNatMod_rewrites
theorem platform : Keeps W (ResidentPlatform.internalizeAvailable · false) := by
  intro m
  unfold ResidentPlatform.internalizeAvailable ResidentPlatform.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Track.map ResidentPlatform_rewrites
theorem ensure (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun out => Track W m.functions out.functions) (ResidentString.ensureHelpers m ds) := by
  unfold ResidentString.ensureHelpers
  post
  all_goals added
theorem name_available : Keeps W (ResidentName.internalizeAvailable · false) := by
  intro m
  unfold ResidentName.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (ensure _ _) _ (by assumption)).trans (Track.map ResidentName_rewrites)
theorem hash_available : Keeps W (ResidentHash.internalizeAvailable · false) := by
  intro m
  unfold ResidentHash.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals first
      | exact Track.map (ResidentHash_rewrites (absent_filter Hash_none _))
      | exact (Post.mapError (ensure _ _) _ (by assumption)).trans (Track.map (ResidentHash_rewrites (absent_filter Hash_none _)))
theorem release_table {ops : Array RuntimeOp} {name : Nat → Name} (free : Spares W ResidentRelease.isRelease) :
    ∀ o, W o → ((((ops.filter ResidentRelease.isRelease).foldl (init := ops.filter fun o =>
      ResidentRelease.isRelease o && (ops.filter ResidentRelease.isRelease).contains o) Fir.Wasm.addUnique).toList.zipIdx.map
        fun (x : RuntimeOp × Nat) => (x.1, name x.2))).find? (·.1 == o) = none := by
  intro o w
  have only : ∀ (xs : List RuntimeOp) (a : Array RuntimeOp), (∀ x ∈ xs, ResidentRelease.isRelease x = true) → (∀ x ∈ a, ResidentRelease.isRelease x = true) →
      ∀ x ∈ xs.foldl Fir.Wasm.addUnique a, ResidentRelease.isRelease x = true := by
    intro xs
    induction xs with
    | nil => intro a _ h; exact h
    | cons y xs ih =>
      intro a all h
      refine ih _ (fun x mem => all x (by simp [mem])) fun x mem => ?_
      unfold Fir.Wasm.addUnique at mem
      split at mem
      · exact h x mem
      · rcases Array.mem_push.mp mem with mem | rfl
        · exact h x mem
        · exact all _ (by simp)
  rw [List.find?_eq_none]
  intro x mem eq
  obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
  have at_ := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp inside)
  rw [← Array.foldl_toList] at at_
  have := only _ _ (fun x mem => (Array.mem_filter.mp (Array.mem_toList_iff.mp mem)).2)
    (fun x mem => (Bool.and_eq_true_iff.mp (Array.mem_filter.mp mem).2).1) _ (Array.mem_toList_iff.mp at_)
  rw [beq_iff_eq.mp eq, free o w] at this; cases this
theorem releases (free : Spares W ResidentRelease.isRelease) : Keeps W (ResidentRelease.internalizeReleases · false) := by
  intro m
  unfold ResidentRelease.internalizeReleases
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Track.map (specialize_same free)).trans (Track.map (ResidentRelease_rewrites (release_table free)))
section
open Fir.Wasm.Emit.ResidentClosureAllocation (RewriteBinding)
theorem closure_table {ε : Type} {ops : Array RuntimeOp} {p : RuntimeOp → Bool} {n : Nat}
    {φ : Std.HashMap RuntimeOp RewriteBinding → RuntimeOp → Except ε (Std.HashMap RuntimeOp RewriteBinding)} {r : Std.HashMap RuntimeOp RewriteBinding}
    (free : Spares W p) (ok : (ops.filter p).foldlM φ (Std.HashMap.emptyWithCapacity n) = .ok r)
    (each : ∀ t o, Post (fun u => ∃ b, u = t.insert o b) (φ t o) := by intro t o; post; all_goals exact ⟨_, rfl⟩) :
    ∀ o, W o → r.get? o = none := by
  intro o w
  have key : ∀ (xs : List RuntimeOp) (t : Std.HashMap RuntimeOp RewriteBinding), (∀ x ∈ xs, p x = true) → t.get? o = none →
      xs.foldlM φ t = .ok r → r.get? o = none := by
    intro xs
    induction xs with
    | nil => intro t _ h ok; cases ok; exact h
    | cons x xs ih =>
      intro t all h ok
      rw [List.foldlM_cons] at ok
      obtain ⟨u, first, ok⟩ := FirTalos.Linker.bind_ok ok
      obtain ⟨b, rfl⟩ := each _ _ _ first
      refine ih _ (fun x mem => all x (by simp [mem])) ?_ ok
      have ne : (x == o) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl
        have := all x (by simp); rw [free _ w] at this; cases this
      simp only [Std.HashMap.get?_eq_getElem?] at h ⊢
      rw [Std.HashMap.getElem?_insert, ne]; exact h
  rw [← Array.foldlM_toList] at ok
  exact key _ _ (fun x mem => (Array.mem_filter.mp (Array.mem_toList_iff.mp mem)).2) (by simp) ok
end
theorem partialApplications (free : Spares W ResidentClosureAllocation.isPartialApplication) : Keeps W (ResidentClosureAllocation.internalizePartialApplications · false) := by
  intro m
  unfold ResidentClosureAllocation.internalizePartialApplications
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Track.map (closure_rewrites (closure_table free (by assumption)))
/-- The same as a computation. -/
theorem outside_of {r : Array ResidentCallSite.Rewrite}
    (h : (r.all fun x => match x.target with | .declaration n => !isHelper n | _ => true) = true) : Outside r := by
  intro x mem n helper e
  have := Array.all_eq_true_iff_forall_mem.mp h x mem
  rw [e] at this
  simp [helper] at this
open Fir.Wasm.Emit.ResidentBigNumeric (internalCallSiteRewrites) in
theorem big_outside : Outside internalCallSiteRewrites := by
  intro x mem n h e
  have out : ∃ d ∈ ResidentNumeric.externalDeclarations, x.target = .declaration (ResidentNumeric.externalName d) := by
    simp only [internalCallSiteRewrites, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨`Nat.add, by decide_names, rfl⟩
    · exact ⟨`Nat.sub, by decide_names, rfl⟩
    · exact ⟨`Nat.decEq, by decide_names, rfl⟩
    · exact ⟨`Nat.decLt, by decide_names, rfl⟩
    · exact ⟨`Nat.decLe, by decide_names, rfl⟩
  obtain ⟨d, mem, eq⟩ := out
  cases eq.symm.trans e
  exact not_small d mem h
theorem runtime_outside : Outside ResidentRuntime.callSiteRewrites := outside_of (by decide_names)
theorem arithmetic_outside : Outside ResidentNatArithmetic.callSiteRewrites := outside_of (by decide_names)
theorem shift_outside : Outside ResidentNatShift.callSiteRewrites := outside_of (by decide_names)
theorem usize_outside : Outside ResidentUSize.callSiteRewrites := outside_of (by decide_names)
theorem array_outside : Outside ResidentArray.trustedCallSiteRewrites := outside_of (by decide_names)
/-- A registry for declarations only. -/
theorem away_of {r : Array ResidentCallSite.Rewrite} (h : (r.all fun x => match x.target with | .declaration _ => true | _ => false) = true) : Away W r := by
  intro x mem op _ e
  have := Array.all_eq_true_iff_forall_mem.mp h x mem
  rw [e] at this
  cases this
open Fir.Wasm.Emit.ResidentBigNumeric (internalCallSiteRewrites) in
theorem big_away : Away W internalCallSiteRewrites := away_of (by decide_names)
theorem runtime_away (free : Spares W (· == .getTag)) : Away W ResidentRuntime.callSiteRewrites := by
  intro x mem op w e
  have only : (ResidentRuntime.callSiteRewrites.all fun x => match x.target with | .runtime op => op == .getTag | _ => true) = true := by decide_names
  have := Array.all_eq_true_iff_forall_mem.mp only x mem
  rw [e] at this
  exact free.not this w
theorem arithmetic_away : Away W ResidentNatArithmetic.callSiteRewrites := away_of (by decide_names)
theorem shift_away : Away W ResidentNatShift.callSiteRewrites := away_of (by decide_names)
theorem usize_away : Away W ResidentUSize.callSiteRewrites := away_of (by decide_names)
theorem array_away : Away W ResidentArray.trustedCallSiteRewrites := away_of (by decide_names)
theorem away_nil : Away W #[] := fun x mem => by simp at mem
theorem Away.filter {r : Array ResidentCallSite.Rewrite} (away : Away W r) (p : ResidentCallSite.Rewrite → Bool) : Away W (r.filter p) :=
  fun x mem => away x (Array.mem_filter.mp mem).1
theorem Away.ite {r : Array ResidentCallSite.Rewrite} (away : Away W r) (c : Bool) : Away W (if c then r else #[]) := by
  cases c
  · exact away_nil
  · exact away
theorem Outside.filter {r : Array ResidentCallSite.Rewrite} (out : Outside r) (p : ResidentCallSite.Rewrite → Bool) : Outside (r.filter p) :=
  fun x mem => out x (Array.mem_filter.mp mem).1
theorem outside_nil : Outside #[] := fun x mem => by simp at mem
theorem Outside.ite {r : Array ResidentCallSite.Rewrite} (out : Outside r) (c : Bool) : Outside (if c then r else #[]) := by
  cases c
  · exact outside_nil
  · exact out
theorem bigNumeric : Keeps W (ResidentBigNumeric.internalize · false) := by
  intro m
  unfold ResidentBigNumeric.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (P := fun b => Track W m.functions b) (fun _ => callSites big_outside big_away) _ (by assumption)).trans (Track.map big_rewrites)
theorem natArithmetic : Keeps W (ResidentNatArithmetic.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatArithmetic.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (P := fun b => Track W m.functions b) (fun _ => callSites (arithmetic_outside.filter _) (arithmetic_away.filter _)) _ (by assumption)).trans (Track.map (ResidentNatArithmetic_rewrites (absent_filter NatArithmetic_none _)))
theorem natShift : Keeps W (ResidentNatShift.internalizeAvailable · false) := by
  intro m
  unfold ResidentNatShift.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (P := fun b => Track W m.functions b) (fun _ => callSites (shift_outside.ite _) (shift_away.ite _)) _ (by assumption)).trans (Track.map (shift_rewrites _ _))
theorem usize : Keeps W (ResidentUSize.internalizeAvailable · false) := by
  intro m
  unfold ResidentUSize.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (Post.mapError (P := fun b => Track W m.functions b) (fun _ => callSites (usize_outside.filter _) (usize_away.filter _)) _ (by assumption)).trans (Track.map (ResidentUSize_rewrites (absent_filter USize_none _)))
section
open Fir.Wasm.Emit.ResidentFallback (internalizeSelected)
theorem Fallback_selected (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Track W m.functions out.functions) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Track.map (ResidentFallback_rewrites none)
theorem fallbacks : Keeps W (ResidentFallback.internalize · false) := by
  intro m
  unfold ResidentFallback.internalize
  post
  all_goals first | exact Fallback_selected _ _ Fallback_none | added
theorem fallbacks_available : Keeps W (ResidentFallback.internalizeAvailable · false) := by
  intro m
  unfold ResidentFallback.internalizeAvailable
  post
  all_goals first | exact Fallback_selected _ _ (absent_filter Fallback_none _) | added
end
section
open Fir.Wasm.Emit.ResidentFixedWidth (internalizeSelected)
theorem FixedWidth_selected (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Track W m.functions out.functions) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Track.map (ResidentFixedWidth_rewrites none)
theorem fixedWidth : Keeps W (ResidentFixedWidth.internalizeAvailable · false) := by
  intro m
  unfold ResidentFixedWidth.internalizeAvailable
  post
  all_goals first | exact FixedWidth_selected _ _ (absent_filter FixedWidth_none _) | added
end
section
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected)
theorem ByteArray_selected (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) (c : _) :
    Post (fun out => Track W m.functions out.functions) (internalizeSelected m ds c false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact Track.map (ResidentByteArray_rewrites none)
theorem byteArrays (free : Spares W (· == .unbox .uint8)) : Keeps W (ResidentByteArray.internalizeAvailable · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailable
  post
  all_goals first
    | with_reducible exact Track.refl _
    | exact ByteArray_selected _ _ (absent_filter ByteArray_none _) _
    | exact Post.imp (ByteArray_selected _ _ (absent_filter ByteArray_none _) _) fun h => (Post.mapError (box_one (op := .unbox .uint8) (free.not (by simp)) _) _ (by assumption)).trans h
theorem byteArrays_trusted (free : Spares W (· == .unbox .uint8)) : Keeps W (ResidentByteArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentByteArray.internalizeAvailableTrusted
  post
  all_goals first
    | with_reducible exact Track.refl _
    | exact ByteArray_selected _ _ (absent_filter ByteArray_none _) _
    | exact Post.imp (ByteArray_selected _ _ (absent_filter ByteArray_none _) _) fun h => (Post.mapError (box_one (op := .unbox .uint8) (free.not (by simp)) _) _ (by assumption)).trans h
end
section
open Fir.Wasm.Emit.ResidentArray (internalizeSelected)
theorem Array_selected (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) (c : _) :
    Post (fun out => Track W m.functions out.functions) (internalizeSelected m ds c false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals
      refine (Post.mapError (P := fun b => Track W m.functions b) (fun _ => callSites ?_ ?_) _ (by assumption)).trans (Track.map (ResidentArray_rewrites none))
      all_goals first
        | exact outside_nil | exact away_nil | exact array_outside.filter _ | exact array_away.filter _
        | (split <;> first | exact array_outside.filter _ | exact array_away.filter _ | exact outside_nil | exact away_nil)
theorem arrays : Keeps W (ResidentArray.internalize · false) := by
  intro m
  unfold ResidentArray.internalize
  post
  all_goals exact Array_selected _ _ Array_none _
theorem arrays_trusted : Keeps W (ResidentArray.internalizeTrusted · false) := by
  intro m
  unfold ResidentArray.internalizeTrusted
  post
  all_goals exact Array_selected _ _ Array_none _
theorem arrays_available : Keeps W (ResidentArray.internalizeAvailable · false) := by
  intro m
  unfold ResidentArray.internalizeAvailable
  post
  all_goals first | with_reducible exact Track.refl _ | exact Array_selected _ _ (absent_filter Array_available_none _) _
theorem arrays_availableTrusted : Keeps W (ResidentArray.internalizeAvailableTrusted · false) := by
  intro m
  unfold ResidentArray.internalizeAvailableTrusted
  post
  all_goals first | with_reducible exact Track.refl _ | exact Array_selected _ _ (absent_filter Array_available_none _) _
end
section
open Fir.Wasm.Emit.ResidentMutation (internalizeBindings Binding Binding.operation)
theorem bindings {p : RuntimeOp → Bool} (free : Spares W p) {bs : Array Binding} (all : ∀ b ∈ bs, p (Binding.operation b) = true) (m : Fir.Wasm.Module) :
    Post (fun out => Track W m.functions out.functions) (internalizeBindings bs m) := by
  unfold internalizeBindings
  post
  all_goals
    refine (Track.map (ResidentMutation_rewrites (no_entry free all))).trans (Track.forIn (fun x a r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep (Array Function) => Track W a r.value) _
    post
    all_goals added
theorem setters (free : Spares W ResidentMutation.isSetter) : Keeps W (ResidentMutation.internalizeSetters · false) := by
  intro m
  unfold ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine bindings free (mapM_every (by assumption) fun x mem => ?_) _ _ ‹_›
    have good := numbered (List.mem_toArray.mp mem)
    post
    all_goals exact good
theorem tagSetters (free : Spares W ResidentMutation.isTagSetter) : Keeps W (ResidentMutation.internalizeTagSetters · false) := by
  intro m
  unfold ResidentMutation.internalizeTagSetters
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine bindings free (mapM_every (by assumption) fun x mem => ?_) _ _ ‹_›
    have good := numbered (List.mem_toArray.mp mem)
    post
    all_goals exact good
end

section
open private internalizeOperation internalizeOperationWithCallSiteRewrites
  installClosureApplicationGlobals
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (internalizeOperationUnchecked internalizeOperationsUnchecked
  validateOutput RuntimeBinding RuntimeBinding.operation)
theorem output {a : Array Function} (m : Fir.Wasm.Module) (h : Track W a m.functions) :
    Post (fun out => Track W a out.functions) (validateOutput false m) := by
  unfold validateOutput
  simp only [Bool.false_eq_true, ite_false]
  exact .pure h
theorem getObjTagNat : Keeps W (ResidentRuntime.internalizeGetObjTagNat · false) := by
  intro m
  unfold ResidentRuntime.internalizeGetObjTagNat
  post
  all_goals first | exact output _ ((Track.refl _).push _) | added
theorem operation {op : RuntimeOp} (free : ¬W op) (n : Name) (f : Function) (m : Fir.Wasm.Module) :
    Post (fun out => Track W m.functions out.functions) (internalizeOperationUnchecked op n f m) := by
  unfold internalizeOperationUnchecked
  post
  all_goals
    added
    all_goals exact Track.map (runtime_rewrites free _)
theorem getTag (free : Spares W (· == .getTag)) : Keeps W (ResidentRuntime.internalizeGetTag · false) := by
  intro m
  unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
  post
  rename_i first _ e
  have kept := operation (op := .getTag) (free.not (by simp)) _ _ _ _ e
  exact output _ ((Post.mapError (P := fun b => Track W m.functions b) (fun _ => callSites runtime_outside (runtime_away free)) _ (by assumption)).trans kept)
theorem isShared (free : Spares W (· == .isShared)) : Keeps W (ResidentRuntime.internalizeIsShared · false) := by
  intro m
  unfold ResidentRuntime.internalizeIsShared internalizeOperation
  post
  exact output _ (operation (op := .isShared) (free.not (by simp)) _ _ _ _ ‹_›)
theorem batch {p : RuntimeOp → Bool} (free : Spares W p) {bs : Array RuntimeBinding} (all : ∀ b ∈ bs, p (RuntimeBinding.operation b) = true) (m : Fir.Wasm.Module) :
    Post (fun out => Track W m.functions out.functions) (internalizeOperationsUnchecked bs m) := by
  unfold internalizeOperationsUnchecked
  refine Post.ite (fun _ => .pure (.refl _)) (fun _ => ?_)
  post
  all_goals
    refine (Track.map (runtimeBatch_link (no_entry free all))).trans (Track.forInOf Prod.fst (fun x a r ok => ?_) (by assumption))
    revert r
    change Post (fun r : ForInStep _ => Track W _ _) _
    post
    all_goals first | exact Track.refl _ | exact (Track.refl _).push _
theorem readProjections (free : Spares W ResidentRuntime.supportsReadProjection) : Keeps W (ResidentRuntime.internalizeReadProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeReadProjections
  post
  exact output _ (batch free (mapM_every (by assumption) fun x mem => by
      have good := (Array.mem_filter.mp mem).2
      post
      all_goals exact good) _ _ ‹_›)
theorem closureProjections (free : Spares W ResidentRuntime.supportsClosureProjection) : Keeps W (ResidentRuntime.internalizeClosureProjections · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureProjections
  have same : ∀ (c : Bool) g, (if c then installClosureApplicationGlobals m else (m, g)).1.functions = m.functions := by
    intro c g; cases c <;> rfl
  post
  all_goals
    have kept := batch free (mapM_every (by assumption) fun x mem => by
      have good := (Array.mem_filter.mp mem).2
      post
      all_goals exact good) _ _ ‹_›
    rw [same] at kept
    exact output _ kept
theorem closureMatches (free : Spares W ResidentRuntime.isClosureMatch) : Keeps W (ResidentRuntime.internalizeClosureMatches · false) := by
  intro m
  unfold ResidentRuntime.internalizeClosureMatches
  post
  all_goals first
    | with_reducible exact Track.refl _
    | rename_i e
      have kept := batch free (mapM_every (by assumption) fun x mem => by
      have good := (Array.mem_filter.mp mem).2
      post
      all_goals exact good) _ _ e
      first | exact output _ kept | exact output _ (((Track.refl _).push _).trans kept)
end

section
open Fir.Wasm.Emit.ResidentString (internalizeSelected)
theorem String_selected (free : Spares W (fun o => ResidentReferenceCount.isIncrement o || o == .unbox .uint32)) (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Track W m.functions out.functions) (internalizeSelected m ds false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals first
      | exact Track.map (ResidentString_rewrites none)
      | exact ((Post.mapError (increments (fun o w => (Bool.or_eq_false_iff.mp (free o w)).1) _) _ (by assumption)).trans (Post.mapError (box_one (op := .unbox .uint32) (free.not (by simp)) _) _ (by assumption))).trans (Track.map (ResidentString_rewrites none))
      | exact (Post.mapError (increments (fun o w => (Bool.or_eq_false_iff.mp (free o w)).1) _) _ (by assumption)).trans (Track.map (ResidentString_rewrites none))
      | exact (Post.mapError (box_one (op := .unbox .uint32) (free.not (by simp)) _) _ (by assumption)).trans (Track.map (ResidentString_rewrites none))
theorem string_strict (free : Spares W (fun o => ResidentReferenceCount.isIncrement o || o == .unbox .uint32)) : Keeps W (ResidentString.internalize · false) := fun _ => String_selected free _ _ String_none
theorem string_available (free : Spares W (fun o => ResidentReferenceCount.isIncrement o || o == .unbox .uint32)) : Keeps W (ResidentString.internalizeAvailable · false) := by
  intro m
  unfold ResidentString.internalizeAvailable
  post
  all_goals first | exact String_selected free _ _ (absent_filter String_available_none _) | added
end

section
open Fir.Wasm.Emit.ResidentFloat (internalizeRuntimeOne internalizeRuntime runtimeName?)
theorem float_one (m : Fir.Wasm.Module) {op : RuntimeOp} (free : ¬W op) :
    Post (fun out => Track W m.functions out.functions) (internalizeRuntimeOne m op) := by
  unfold internalizeRuntimeOne
  post
  all_goals
    added
    all_goals exact Track.map (float_rewrites free _)
theorem float_runtime (free : Spares W (runtimeName? · |>.isSome)) (m : Fir.Wasm.Module) : Post (fun out => Track W m.functions out.functions) (internalizeRuntime m) := by
  unfold internalizeRuntime
  intro out ok
  dsimp only at ok
  rw [← Array.foldlM_toList] at ok
  have each : ∀ op ∈ (m.runtimeOperations.filter (runtimeName? · |>.isSome)).toList, ¬W op := fun op mem => free.not (Array.mem_filter.mp (Array.mem_toList_iff.mp mem)).2
  revert ok each
  generalize (Array.toList _) = xs
  intro ok each
  induction xs generalizing m with
  | nil => cases ok; exact .refl _
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨c, first, ok⟩ := FirTalos.Linker.bind_ok ok
    exact (float_one _ (each x (by simp)) _ first).trans (ih _ ok fun op mem => each op (by simp [mem]))
theorem float_strict (free : Spares W (runtimeName? · |>.isSome)) : Keeps W (ResidentFloat.internalize · false) := by
  intro m
  unfold ResidentFloat.internalize
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (float_runtime free _ _ (by assumption)).trans (Track.map (floatExternal_rewrites Float_none))
theorem float_available (free : Spares W (runtimeName? · |>.isSome)) : Keeps W (ResidentFloat.internalizeAvailable · false) := by
  intro m
  unfold ResidentFloat.internalizeAvailable
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    added
    all_goals exact (float_runtime free _ _ (by assumption)).trans (Track.map (floatExternal_rewrites (absent_filter Float_none _)))
end

section
open Fir.Wasm.Emit.ResidentCache (rewriteFunction installCacheAwareRewind)
theorem rewind {a : Array Function} {m out : Fir.Wasm.Module} {n : Nat} (ok : installCacheAwareRewind m n = .ok out)
    (h : Track W a m.functions) : Track W a out.functions := by
  refine h.trans ?_
  revert out
  change Post (fun out : Fir.Wasm.Module => Track W m.functions out.functions) _
  unfold installCacheAwareRewind
  post
  all_goals
    refine Track.map fun f => ⟨by split <;> first | rfl | (rename_i h; exact (beq_iff_eq.mp h).symm) | (rename_i h; exact h.symm), fun ok => ?_, fun ok => ?_, fun ok => ?_⟩
    · rw [ite_eq_right (by simpa using ok.name)]
      exact .refl f
    · rw [ite_eq_right (by simpa using ok.name)]
      exact (Link.refl f).cells ok
    · rw [ite_eq_right (by simpa using ok.name)]
      exact .refl f
theorem cacheSets (free : Spares W ResidentCache.isCacheSet) : Keeps W (ResidentCache.internalizeCacheSets · false) := by
  intro m
  unfold ResidentCache.internalizeCacheSets
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals first
    | with_reducible exact Track.refl _
    | (refine rewind (by assumption) ?_
       added
       all_goals exact Track.map (ResidentCache_rewrites (no_pair free)))
    | (added
       all_goals exact Track.map (ResidentCache_rewrites (no_pair free)))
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
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps isTailCallStep)
open Fir.Wasm.Emit.ResidentScalarBox (runtimeName?)
/-- The scalar boxes that the linker makes. -/
def isBox (op : RuntimeOp) : Bool := (runtimeName? op).isSome
end
section
open Fir.Wasm.Emit.ResidentFloat (runtimeName?)
/-- The operations with a float that the linker makes. -/
def isFloat (op : RuntimeOp) : Bool := (runtimeName? op).isSome
end

/-- The operations that a step of the linker replaces. -/
def touches : ResidentLinker.Step → RuntimeOp → Bool
  | .getTag => (· == .getTag)
  | .isShared => (· == .isShared)
  | .readProjections => ResidentRuntime.supportsReadProjection
  | .closureProjections => ResidentRuntime.supportsClosureProjection
  | .closureMatches => ResidentRuntime.isClosureMatch
  | .constructors => ResidentConstructor.isConstructor
  | .immediateNaturals => ResidentLiteral.isNaturalLiteral
  | .stringLiterals => ResidentLiteral.isStringLiteral
  | .partialApplications => ResidentClosureAllocation.isPartialApplication
  | .setters => ResidentMutation.isSetter
  | .tagSetters => ResidentMutation.isTagSetter
  | .increments => ResidentReferenceCount.isIncrement
  | .releases => ResidentRelease.isRelease
  | .cacheSets => ResidentCache.isCacheSet
  | .scalarBoxesAvailable => isBox
  | .floatStrict | .floatAvailable => isFloat
  | .stringOperations | .stringOperationsAvailable => fun o => ResidentReferenceCount.isIncrement o || o == .unbox .uint32
  | .byteArraysAvailable | .byteArraysTrustedAvailable => (· == .unbox .uint8)
  | _ => fun _ => false

section
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps isTailCallStep)
/-- A step keeps every helper, and the blocks of the operations that it does not replace. -/
theorem step_track {step : ResidentLinker.Step} (other : isTailCallStep step = false) (free : Spares W (touches step)) (m : Fir.Wasm.Module) :
    Post (fun out => Track W m.functions out.functions) (applyStep false step m) := by
  cases step <;> first | (simp only [isTailCallStep, Bool.true_eq_false] at other; done) | skip
  all_goals
    unfold applyStep
    dsimp only
    refine HelperExports.transform_post ?_
    with_reducible first
    | exact allocator _
    | exact bigNumeric _
    | exact natArithmetic _
    | exact natMod _
    | exact natMod_available _
    | exact natShift _
    | exact numeric _
    | exact numeric_available _
    | exact usize _
    | exact arrays _
    | exact arrays_trusted _
    | exact arrays_available _
    | exact arrays_availableTrusted _
    | exact fallbacks _
    | exact fallbacks_available _
    | exact fixedWidth _
    | exact getObjTagNat _
    | exact platform _
    | exact name_available _
    | exact hash_available _
    | exact constructors (by with_unfolding_all exact free) _
    | exact getTag (by with_unfolding_all exact free) _
    | exact isShared (by with_unfolding_all exact free) _
    | exact readProjections (by with_unfolding_all exact free) _
    | exact closureProjections (by with_unfolding_all exact free) _
    | exact closureMatches (by with_unfolding_all exact free) _
    | exact setters (by with_unfolding_all exact free) _
    | exact tagSetters (by with_unfolding_all exact free) _
    | exact immediateNaturals (by with_unfolding_all exact free) _
    | exact strings (by with_unfolding_all exact free) _
    | exact releases (by with_unfolding_all exact free) _
    | exact partialApplications (by with_unfolding_all exact free) _
    | exact increments (by with_unfolding_all exact free) _
    | exact scalarBoxes (by with_unfolding_all exact free) _
    | exact float_strict (by with_unfolding_all exact free) _
    | exact float_available (by with_unfolding_all exact free) _
    | exact string_strict (by with_unfolding_all exact free) _
    | exact string_available (by with_unfolding_all exact free) _
    | exact byteArrays (by with_unfolding_all exact free) _
    | exact byteArrays_trusted (by with_unfolding_all exact free) _
    | exact cacheSets (by with_unfolding_all exact free) _
/-- Every step of the linker keeps every helper. -/
theorem step (step : ResidentLinker.Step) (m : Fir.Wasm.Module) :
    Post (fun out => Stay m.functions out.functions) (applyStep false step m) := by
  cases e : isTailCallStep step with
  | false => exact Post.imp (step_track (W := fun _ => False) e (fun _ h => h.elim) m) Track.stay
  | true =>
    cases step <;> first | (simp only [isTailCallStep, Bool.false_eq_true] at e; done) | skip
    all_goals
      unfold applyStep
      post
      all_goals exact tailCalls (FirTalos.Binary.CompiledAbi.mapError_ok ‹_›)
theorem steps : ∀ (xs : List ResidentLinker.Step) (m : Fir.Wasm.Module),
    Post (fun out => Stay m.functions out.functions) (applySteps false xs m)
  | [], m => by rw [applySteps]; exact .pure (.refl _)
  | s :: xs, m => by
    rw [applySteps]
    exact .bind _ (step s m) fun a g => fun out e => g.trans (steps xs a out e)
theorem steps_track : ∀ (xs : List ResidentLinker.Step) (_ : ∀ s ∈ xs, isTailCallStep s = false ∧ Spares W (touches s)) (m : Fir.Wasm.Module),
    Post (fun out => Track W m.functions out.functions) (applySteps false xs m)
  | [], _, m => by rw [applySteps]; exact .pure (.refl _)
  | s :: xs, all, m => by
    rw [applySteps]
    have one := all s (by simp)
    exact .bind _ (step_track one.1 one.2 m) fun a g => fun out e => g.trans (steps_track xs (fun s mem => all s (by simp [mem])) a out e)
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
open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (rewriteFunctionBatch applyPersistentPlan RewritePlan
  RewritePlan.callSiteRewrites availableCallSiteRewrites callSiteRewritesForStep)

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
        | (rw [substOne] <;> simp)) (fun n h => by rw [substOne]; exact calls n h) (W := fun _ => False) (fun _ h => h.elim) p ok

theorem sites_outside (steps : Array ResidentLinker.Step) (m : Fir.Wasm.Module) : Outside (availableCallSiteRewrites steps m) := by
  intro x mem
  have mem := (Array.mem_filter.mp mem).1
  obtain ⟨s, _, mem⟩ := Array.mem_flatMap.mp mem
  suffices key : Outside (callSiteRewritesForStep s) from key x mem
  have big : Outside ResidentBigNumeric.callSiteRewrites := outside_of (by decide_names)
  cases s <;> first
    | exact outside_nil | exact runtime_outside | exact big | exact arithmetic_outside
    | exact array_outside | exact shift_outside | exact usize_outside

theorem plan_one {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult steps m n p plan)
    {g : Function} (at_ : g ∈ m.functions) (settled : Settled g) (calls : Calls (fun n => ∃ g ∈ m.functions, g.name = n) g.body) :
    ∃ h ∈ n.functions, Same g h := by
  obtain ⟨out, mapped, eq⟩ := r.functions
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
  exact ⟨h, by rw [eq]; exact Array.mem_append_left _ at_, one h ok⟩

theorem plan_function {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module} {plan : RewritePlan} (r : PlanResult steps m n p plan)
    {fs : List Function} (has : Has m.functions fs) (group : Group fs) : Has n.functions fs := by
  intro f mem
  obtain ⟨g, at_, same⟩ := has f mem
  obtain ⟨h, at_, more⟩ := plan_one r at_ (same.settled (group f mem).1) (by
    rw [same.body]
    refine Calls.imp (fun n ⟨h, at_, name⟩ => ?_) _ (group f mem).2
    obtain ⟨k, at_, same⟩ := has h at_
    exact ⟨k, at_, same.name.trans name⟩)
  exact ⟨h, at_, same.trans more⟩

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
      exact absurd name (by decide_names)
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

open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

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
  have other : (ResidentAllocator.recycleName == f.name) = false := by rw [name]; decide_names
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
    rintro n (rfl | rfl | rfl) <;> decide_names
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
    · exact ⟨⟨by show ResidentAllocator.recycleName ≠ _; decide_names, Calls.imp named _ recycles.1, recycles.2⟩, Calls.imp known _ recycles.1⟩
    · exact ⟨⟨by show setFrontierName ≠ _; decide_names, Calls.imp named _ setter.1, setter.2⟩, Calls.imp known _ setter.1⟩
    · exact ⟨⟨by decide_names, Calls.imp named _ headers.1, headers.2⟩, Calls.imp known _ headers.1⟩
    · exact ⟨⟨by rw [name]; decide_names, Calls.imp named _ good.1, good.2⟩, Calls.imp known _ good.1⟩
  · intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨by simp [recycleFunction], by show isHelper recycleName = true; decide_names⟩
    · exact ⟨by simp [setFrontierFunction], by show isHelper setFrontierName = true; decide_names⟩
    · exact ⟨by simp [releaseHeaderFunction, releaseHeaderBody], by decide_names⟩
    · refine ⟨fun e => ?_, by rw [name]; decide_names⟩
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
  all_goals exact ⟨m.cacheGlobalCount + m.globals.size, Array.mem_append_right _ (by simp [ResidentAllocator.functions]),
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
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyPersistentPlan applyStepsPlanned
  helperTailCalls isTailCallStep requiresMaterializedBodies)

open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
theorem recycle_settled (g : Nat) : Settled (recycleFunction g) := by
  have fine : Fine (recycleFunction g) (recycleFunction g).body := by
    simp only [recycleFunction, validateCandidateBody, bucketAddressBody, List.cons_append, List.nil_append]
    fine
  refine ⟨by show recycleName ≠ _; decide_names, Calls.imp ?_ _ fine.1, fine.2⟩
  rintro n (rfl | rfl | rfl) <;> decide_names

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
    exact ⟨⟨by show setFrontierName ≠ _; decide_names, Calls.imp (fun _ => False.elim) _ silent, fine.2⟩,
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
  · exact ⟨by simp [recycleFunction], by show isHelper recycleName = true; decide_names⟩
  · exact ⟨by simp [setFrontierFunction], by show isHelper setFrontierName = true; decide_names⟩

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
open Fir.Wasm.Emit.ResidentLinker (applyStepsPlanned helperTailCalls availableCallSiteRewrites)
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)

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
  generalize place names at_ old new _ = ρ at pruned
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
      exact ⟨by decide_names, by decide_names, by decide_names⟩
    · show Free setFrontierName
      exact ⟨by decide_names, by decide_names, by decide_names⟩
    · show Free releaseHeaderName
      exact ⟨by decide_names, by decide_names, by decide_names⟩
    · rw [(release_group (g := 0) made).2.1]
      exact ⟨by decide_names, by decide_names, by decide_names⟩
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

module

public import Fir.LeanIR.Spec.HeapWF

/-!
# Live arguments of a host call

`Request.argsLive` is the check of the machine before it asks a host. These
lemmas say what it gives (`argsLive_reachable`) and when it holds.
-/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean

variable {a : WordSize}

theorem deepLive_field {h : Heap a} {l k : Location} {c : HeapCell a} {v : Value a} {depth : Nat}
    (top : deepLive depth h (.object (.heap l)) = true) (cell : h[l]? = some c)
    (mem : v ∈ c.object.fields) (pt : pointsTo v k) :
    c.live = true ∧ ∃ n, n < depth ∧ deepLive n h (.object (.heap k)) = true := by
  cases depth with
  | zero => cases top
  | succ n =>
    simp only [deepLive,cell,Bool.and_eq_true,List.all_eq_true] at top
    refine ⟨top.1,n,Nat.lt_succ_self n,?_⟩
    have at_ := top.2 v (by simpa using mem)
    cases v with
    | object r => cases r with
      | heap i => cases pt; exact at_
      | tagged => cases pt
    | erased | scalar => cases pt

/-- What the machine checks before it asks a host: all that the arguments reach is live. -/
theorem Request.argsLive_reachable {q : Request a} {h : Heap a} (ok : q.argsLive h = true) {l : Location}
    (path : Reachable h q.args l) : LiveAt h l := by
  have deep : ∃ n, deepLive n h (.object (.heap l)) = true := by
    induction path with
    | @root v l mem pt =>
      unfold Request.argsLive at ok
      rw [Bool.and_eq_true,List.all_eq_true] at ok
      have ok := ok.1
      have at_ := ok v (by simpa using mem)
      cases v with
      | object r => cases r with
        | heap i => cases pt; exact ⟨_,at_⟩
        | tagged => cases pt
      | erased | scalar => cases pt
    | field _ cell _ mem pt ih =>
      obtain ⟨_,top⟩ := ih
      obtain ⟨_,n,_,below⟩ := deepLive_field top cell mem pt
      exact ⟨n,below⟩
  obtain ⟨n,top⟩ := deep
  cases n with
  | zero => cases top
  | succ n =>
    unfold deepLive at top
    split at top
    · next c cell =>
      simp only [Bool.and_eq_true] at top
      exact ⟨c,cell,top.1⟩
    · cases top

private theorem payArgs_lent {xs : List (Param × Value a)} (h : Heap a)
    (lent : ∀ p v, (p,v) ∈ xs → v.loc? = none ∨ p.borrow = true) : payArgs xs h = .ok h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,v⟩ := x
    have rest := ih fun p v mem => lent p v (List.mem_cons_of_mem _ mem)
    unfold payArgs
    rcases lent p v List.mem_cons_self with none | lends
    · rw [none]; exact rest
    · cases v.loc? <;> simp [lends,rest]

/-- A call that takes over no object needs no references. -/
theorem Request.argsLive_lent {q : Request a} {h : Heap a} (live : ∀ v ∈ q.args, deepLive h.size h v = true)
    (lent : ∀ p v, (p,v) ∈ q.params.toList.zip q.args.toList → v.loc? = none ∨ p.borrow = true) :
    q.argsLive h = true := by
  unfold Request.argsLive Request.argsPaid
  rw [Bool.and_eq_true,List.all_eq_true,payArgs_lent h lent]
  refine ⟨fun v mem => live v (by simpa using mem),?_⟩
  simp only [List.all_eq_true]
  intro ⟨p,v⟩ mem
  simp [live v (by simpa using (List.of_mem_zip mem).2)]

theorem Request.argsLive_borrowed {q : Request a} {h : Heap a} (live : ∀ v ∈ q.args, deepLive h.size h v = true)
    (all : q.params.toList.all (·.borrow) = true) : q.argsLive h = true :=
  q.argsLive_lent live fun p _ mem => .inr (List.all_eq_true.mp all p (List.of_mem_zip mem).1)

/-- Live roots are enough for arguments without references inside. -/
theorem Request.deepLive_leaves {q : Request a} {h : Heap a}
    (live : ∀ l, Reachable h q.args l → LiveAt h l)
    (leaf : ∀ v ∈ q.args, ∀ l c, pointsTo v l → h[l]? = some c → c.object.fields = #[]) :
    ∀ v ∈ q.args, deepLive h.size h v = true := by
  intro v mem
  cases v with
  | erased | scalar => simp [deepLive]
  | object r => cases r with
    | tagged => simp [deepLive]
    | heap l =>
      obtain ⟨c,cell,lc⟩ := live l (.root mem rfl)
      have none := leaf _ mem l c rfl cell
      obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp cell
      obtain ⟨n,eq⟩ : ∃ n, h.size = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [eq]
      simp [deepLive,cell,lc,none]

theorem Request.argsLive_scalars {q : Request a} (scalars : ∀ v ∈ q.args, ∃ x, v = .scalar x) (h : Heap a) :
    q.argsLive h = true := by
  refine q.argsLive_lent (fun v mem => ?_) fun p v mem => .inl ?_
  · obtain ⟨x,rfl⟩ := scalars v mem; simp [deepLive]
  · obtain ⟨x,rfl⟩ := scalars v (by simpa using (List.of_mem_zip mem).2); rfl

end Fir.LeanIR.Spec

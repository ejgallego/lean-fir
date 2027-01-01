module

public import FirTalos.Binary.DecrementSlots

/-!
# Facts about locals along a run

`Good` is a static condition on code: each write to a local with a known shape is
justified. It is the result of a host call with a contract (`Group`), or the local
is `declared` and the premise about the run says what is written. Code that cannot
be reached need not be good.
`held` proves that then the locals have their shapes all along the run.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Wasm FirTalos.Correctness FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.SilentRuns
open FirTalos.Binary.Endless Fir.Compiler

/-- What is known about the word in a local. -/
inductive Shape
  /-- A small number as an object, or zero. -/
  | small
  /-- An unsigned number that fits in a small number. -/
  | range
  deriving DecidableEq

def Shape.Fits : Shape → Value → Prop
  | .small, v => ∃ w : UInt32, v = .i32 w ∧ (w = 0 ∨ w.toNat % 2 = 1)
  | .range, v => ∃ w : UInt32, v = .i32 w ∧ w.toNat ≤ 2147483647

/-- A positive small number as an object. -/
def Positive (v : Value) : Prop := ∃ w : UInt32, v = .i32 w ∧ w.toNat % 2 = 1 ∧ 1 < w.toNat

theorem Shape.fits_zero (s : Shape) : s.Fits (.i32 0) := by
  cases s
  · exact ⟨0, rfl, .inl rfl⟩
  · exact ⟨0, rfl, by decide⟩

/-- The locals have their shapes. -/
def Slots (φ : Nat → Option Shape) (ls : Locals) : Prop :=
  ∀ i s, φ i = some s → ∃ v, ls.get i = some v ∧ s.Fits v

/-- These locals hold positive small numbers. -/
def Known (K : List Nat) (ls : Locals) : Prop := ∀ a ∈ K, ∃ v, ls.get a = some v ∧ Positive v

/-- The jumps that may happen in code inside a block. -/
def under (c : Prop) (B : Nat → Prop) : Nat → Prop
  | 0 => c
  | l + 1 => B l

section Code

variable {σ : Type} (m : Module) (env : HostEnv σ) (I : Store σ → Prop)

/-- This instruction pushes a positive small number. `I` holds for the stores of the run. -/
def Literal (i : Instruction) : Prop :=
  (∃ c : UInt32, i = .const c ∧ c.toNat % 2 = 1 ∧ 1 < c.toNat) ∨
    ∃ k imp h, i = .call k ∧ m.imports[k]? = some imp ∧ env.funcs[k]? = some h ∧ imp.params.length = 0 ∧
      imp.results.length = 1 ∧ ∀ st vs st', I st → h.invoke st [] = .Return vs st' → ∃ v rest, vs = v :: rest ∧ Positive v

/-- The call `k` of these locals gives a value of the shape of local `i`. -/
def Group (φ : Nat → Option Shape) (K as : List Nat) (k i : Nat) : Prop :=
  ∃ imp h, m.imports[k]? = some imp ∧ env.funcs[k]? = some h ∧ imp.params.length = as.length ∧
    imp.results.length = 1 ∧ ∀ ls st args vs st', I st → Slots φ ls → Known K ls →
      as.map ls.get = args.map some → h.invoke st args = .Return vs st' →
      ∃ v rest, vs = v :: rest ∧ ∀ s, φ i = some s → s.Fits v

/-- `d` lists the declared locals, `A` the locals that this code must not write,
and `K` the locals that hold a positive literal here. `B` lists the labels to which
this code may jump, and `n` says that its end may be reached. -/
inductive Good (φ : Nat → Option Shape) (d : Nat → Prop) : (Nat → Prop) → Prop → List Nat → List Nat → Program → Prop
  | nil {B : Nat → Prop} {n : Prop} {A K : List Nat} : n → Good φ d B n A K []
  | flat {B : Nat → Prop} {n : Prop} {A K : List Nat} {i : Instruction} {p : Program} : Flat i → (∀ j, i ≠ .localSet j) →
      Good φ d B n A K p → Good φ d B n A K (i :: p)
  | stop {B : Nat → Prop} {n : Prop} {A K : List Nat} {p : Program} : Good φ d B n A K (.unreachable :: p)
  | call {B : Nat → Prop} {n : Prop} {A K : List Nat} {k : Nat} {p : Program} : Good φ d B n A K p →
      Good φ d B n A K (.call k :: p)
  | br {B : Nat → Prop} {n : Prop} {A K : List Nat} {l : Nat} {p : Program} : B l → Good φ d B n A K (.br l :: p)
  | ret {B : Nat → Prop} {n : Prop} {A K : List Nat} {p : Program} : Good φ d B n A K (.ret :: p)
  | set {B : Nat → Prop} {n : Prop} {A K K' : List Nat} {i : Nat} {p : Program} : (φ i = none ∨ d i) → i ∉ A → i ∉ K' →
      K' ⊆ K → Good φ d B n A K' p → Good φ d B n A K (.localSet i :: p)
  | literal {B : Nat → Prop} {n : Prop} {A K K' : List Nat} {x : Instruction} {i : Nat} {p : Program} : Literal m env I x →
      (φ i = none ∨ d i) → i ∉ A → i ∉ K' → K' ⊆ K → Good φ d B n A (i :: K') p →
      Good φ d B n A K (x :: .localSet i :: p)
  | group {B : Nat → Prop} {n : Prop} {A K K' as : List Nat} {k i : Nat} {p : Program} : Group m env I φ K as k i →
      i ∉ A → i ∉ K' → K' ⊆ K → Good φ d B n A K' p →
      Good φ d B n A K (as.map Instruction.localGet ++ .call k :: .localSet i :: p)
  | block {B : Nat → Prop} {n c : Prop} {A K K' : List Nat} {a r : Nat} {b p : Program} : K' ⊆ K →
      Good φ d (under c B) c (K' ++ A) [] b → (c → Good φ d B n A K' p) → Good φ d B n A K (.block a r b :: p)
  | loop {B : Nat → Prop} {n c : Prop} {A K K' : List Nat} {a r : Nat} {b p : Program} : K' ⊆ K →
      Good φ d (under True B) c (K' ++ A) [] b → (c → Good φ d B n A K' p) → Good φ d B n A K (.loop a r b :: p)
  | iff {B : Nat → Prop} {n c : Prop} {A K K' : List Nat} {a r : Nat} {b b' p : Program} : K' ⊆ K →
      Good φ d (under c B) c (K' ++ A) [] b → Good φ d (under c B) c (K' ++ A) [] b' → (c → Good φ d B n A K' p) →
      Good φ d B n A K (.iff a r b b' :: p)

/-- Code at some point of a run. -/
inductive Ready (φ : Nat → Option Shape) (d : Nat → Prop) (B : Nat → Prop) (n : Prop) (A K : List Nat) (ls : Locals) : Program → Prop
  | good {p : Program} : Good m env I φ d B n A K p → Ready φ d B n A K ls p
  /-- Some arguments of the call are on the stack. -/
  | args {K' done todo : List Nat} {vs below : List Value} {k i : Nat} {p : Program} :
      Group m env I φ K (done ++ todo) k i → i ∉ A → i ∉ K' → K' ⊆ K → Good m env I φ d B n A K' p →
      done.map ls.get = vs.map some → ls.values = vs.reverse ++ below →
      Ready φ d B n A K ls (todo.map Instruction.localGet ++ .call k :: .localSet i :: p)
  /-- The value for this local is on the stack. -/
  | result {K' : List Nat} {v : Value} {below : List Value} {i : Nat} {p : Program} :
      ls.values = v :: below → (∀ s, φ i = some s → s.Fits v) → i ∉ A → i ∉ K' → K' ⊆ K →
      Good m env I φ d B n A K' p → Ready φ d B n A K ls (.localSet i :: p)
  | value {K' : List Nat} {v : Value} {below : List Value} {i : Nat} {p : Program} :
      ls.values = v :: below → Positive v → (φ i = none ∨ d i) → i ∉ A → i ∉ K' → K' ⊆ K →
      Good m env I φ d B n A (i :: K') p → Ready φ d B n A K ls (.localSet i :: p)

variable {F : Type}

/-- The frames below a point of a run. -/
inductive Below (φ : F → Nat → Option Shape) (d : F → Nat → Prop) :
    List F → Locals → (Nat → Prop) → Prop → List Nat → List StructuredWasmFrame → Prop
  | nil {f : F} {ls : Locals} {B : Nat → Prop} {n : Prop} : Below φ d [f] ls B n [] []
  | label {f : F} {fs : List F} {ls : Locals} {B : Nat → Prop} {n c : Prop} {A K : List Nat} {r : Nat} {below : List Value}
      {p : Program} {fr : List StructuredWasmFrame} : (c → Good m env I (φ f) (d f) B n A K p) → Known K ls →
      Below φ d (f :: fs) ls B n A fr → Below φ d (f :: fs) ls (under c B) c (K ++ A) (.label r below p :: fr)
  | loop {f : F} {fs : List F} {ls : Locals} {B : Nat → Prop} {n c : Prop} {A K : List Nat} {a r : Nat} {below : List Value}
      {b p : Program} {fr : List StructuredWasmFrame} : Good m env I (φ f) (d f) (under True B) c (K ++ A) [] b →
      (c → Good m env I (φ f) (d f) B n A K p) → Known K ls → Below φ d (f :: fs) ls B n A fr →
      Below φ d (f :: fs) ls (under True B) c (K ++ A) (.loop a r below b p :: fr)
  | call {g f : F} {fs : List F} {ls ls' : Locals} {B B' : Nat → Prop} {n n' : Prop} {A K : List Nat} {r : Nat}
      {below : List Value} {p : Program} {fr : List StructuredWasmFrame} : Good m env I (φ f) (d f) B n A K p → Known K ls' →
      Slots (φ f) ls' → Below φ d (f :: fs) ls' B n A fr → Below φ d (g :: f :: fs) ls B' n' [] (.call r below ls' p :: fr)

inductive Held (φ : F → Nat → Option Shape) (d : F → Nat → Prop) : List F → StructuredWasmState σ → Prop
  | running {f : F} {fs : List F} {B : Nat → Prop} {n : Prop} {A K : List Nat} {st : Store σ} {ls : Locals} {p : Program}
      {fr : List StructuredWasmFrame} : Slots (φ f) ls → Below m env I φ d (f :: fs) ls B n A fr → Known K ls →
      Ready m env I (φ f) (d f) B n A K ls p → Held φ d (f :: fs) ⟨st, .running ls p, fr⟩
  | breaking {f : F} {fs : List F} {B : Nat → Prop} {n : Prop} {A : List Nat} {st : Store σ} {ls : Locals} {l : Nat}
      {fr : List StructuredWasmFrame} : Slots (φ f) ls → Below m env I φ d (f :: fs) ls B n A fr → B l →
      Held φ d (f :: fs) ⟨st, .breaking l ls, fr⟩
  | returning {f : F} {fs : List F} {B : Nat → Prop} {n : Prop} {A : List Nat} {st : Store σ} {ls : Locals} {vs : List Value}
      {fr : List StructuredWasmFrame} : Below m env I φ d (f :: fs) ls B n A fr →
      Held φ d (f :: fs) ⟨st, .returning vs, fr⟩
  | halted {fs : List F} {st : Store σ} {vs : List Value} {fr : List StructuredWasmFrame} :
      Held φ d fs ⟨st, .halted vs, fr⟩

end Code

section Keep

variable {σ F : Type} {m : Module} {env : HostEnv σ} {I : Store σ → Prop} {φ : F → Nat → Option Shape} {d : F → Nat → Prop}

theorem Known.sub {K K' : List Nat} {ls : Locals} (h : Known K ls) (sub : K' ⊆ K) : Known K' ls :=
  fun a mem => h a (sub mem)

theorem Known.same {K : List Nat} {ls ls' : Locals} (h : Known K ls) (same : ∀ a ∈ K, ls'.get a = ls.get a) :
    Known K ls' := by
  intro a mem
  rw [same a mem]
  exact h a mem

theorem Below.same {fs : List F} {ls ls' : Locals} {B : Nat → Prop} {n : Prop} {A : List Nat} {fr : List StructuredWasmFrame}
    (h : Below m env I φ d fs ls B n A fr) (same : ∀ a ∈ A, ls'.get a = ls.get a) : Below m env I φ d fs ls' B n A fr := by
  induction h with
  | nil => exact .nil
  | label good known _ ih =>
    exact .label good (known.same fun a h => same a (List.mem_append_left _ h))
      (ih fun a h => same a (List.mem_append_right _ h))
  | loop body good known _ ih =>
    exact .loop body good (known.same fun a h => same a (List.mem_append_left _ h))
      (ih fun a h => same a (List.mem_append_right _ h))
  | call good known slots rest _ => exact .call good known slots rest

/-- The locals after a write. -/
theorem set_get {ls ls' : Locals} {i : Nat} {v : Value} (h : ls.set? i v = some ls') :
    ls'.get i = some v ∧ ∀ j, j ≠ i → ls'.get j = ls.get j := by
  obtain ⟨ps, lcs, vs⟩ := ls
  simp only [Locals.set?] at h
  split at h
  · next low =>
    cases h
    refine ⟨by simp [low], fun j ne => ?_⟩
    simp [Ne.symm ne]
  · next low =>
    split at h
    · next high =>
      cases h
      have : i - ps.length < lcs.length := by omega
      refine ⟨by simp [low, high, this], fun j ne => ?_⟩
      simp only [Locals.get, List.length_set]
      split
      · rfl
      · split
        · rw [List.getElem?_set, ite_eq_right (by omega)]
        · rfl
    · cases h

theorem written {ψ : Nat → Option Shape} {A K K' : List Nat} {ls ls' : Locals} {i : Nat} {v : Value}
    {vs : List Value} (set : { ls with values := vs }.set? i v = some ls') (slots : Slots ψ ls)
    (known : Known K ls) (fits : ∀ s, ψ i = some s → s.Fits v) (out : i ∉ A) (out' : i ∉ K') (sub : K' ⊆ K) :
    Slots ψ ls' ∧ (∀ a ∈ A, ls'.get a = ls.get a) ∧ Known K' ls' ∧ ls'.get i = some v := by
  obtain ⟨at_, other⟩ := set_get set
  refine ⟨fun j s h => ?_, fun a mem => other a fun eq => out (eq ▸ mem), ?_, at_⟩
  · by_cases e : j = i
    · subst e; exact ⟨v, at_, fits s h⟩
    · rw [other j e]; exact slots j s h
  · exact (known.sub sub).same fun a mem => other a fun eq => out' (eq ▸ mem)

end Keep

end FirTalos.DecrementPass

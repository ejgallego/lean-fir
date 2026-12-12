import FirBlueprint.Targets.NatFragmentSource

/-! Nothing rewrites a cell, including dead cells. Each new location
contains a live, ordinary natural with reference count one. -/

open private findCell_mem from FirBlueprint.Targets.NatAddCapture

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Source

variable {base next : RuntimeState} {n : Nat} {v : Value}

theorem below (fresh : SourceHeapFresh rt) : Below rt :=
  fun l cell found => fresh.belowCursor l cell (findCell_mem found)

theorem freshLiteral (fresh : SourceHeapFresh rt) (n : Nat) :
    SourceHeapFresh (literal rt (.nat n)).1 := by
  rw [literal]
  split
  · exact fresh
  · constructor
    · simp only [alloc, List.map_cons, List.nodup_cons]
      refine ⟨?_, fresh.keysNodup⟩
      intro existsKey
      obtain ⟨⟨l, c⟩, mem, eq⟩ := List.mem_map.mp existsKey
      exact Nat.ne_of_lt (fresh.belowCursor l c mem) eq
    · intro l c mem
      simp only [alloc, List.mem_cons] at mem
      rcases mem with eq | old
      · cases eq
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (fresh.belowCursor _ _ old)

structure Growth (base rt : RuntimeState) : Prop where
  bounded : Below rt
  fresh : SourceHeapFresh base → SourceHeapFresh rt
  cursor : base.nextLocation ≤ rt.nextLocation
  old : ∀ l < base.nextLocation, findCell? rt.heap l = findCell? base.heap l
  new : ∀ l, base.nextLocation ≤ l → l < rt.nextLocation →
    ∃ n, maxTaggedPayload < n ∧ findCell? rt.heap l = some { object := .natural n }
  globals : rt.globals = base.globals
  world : rt.world = base.world
  trace : ∃ events, rt.trace = base.trace ++ events

theorem Growth.refl (bound : Below rt) : Growth rt rt :=
  ⟨bound, id, Nat.le_refl _, fun _ _ => rfl, fun _ h k => (Nat.not_lt_of_ge h k).elim,
    rfl, rfl, ⟨#[], by simp⟩⟩

theorem Growth.append (g : Growth base rt) (h : Growth rt next) : Growth base next := by
  refine ⟨h.bounded, fun f => h.fresh (g.fresh f), g.cursor.trans h.cursor, ?_, ?_, h.globals.trans g.globals, h.world.trans g.world, ?_⟩
  · exact fun l lt => (h.old l (lt.trans_le g.cursor)).trans (g.old l lt)
  · intro l lo hi
    by_cases earlier : l < rt.nextLocation
    · rw [h.old _ earlier]
      exact g.new l lo earlier
    · exact h.new l (Nat.le_of_not_lt earlier) hi
  · obtain ⟨a, first⟩ := g.trace
    obtain ⟨b, second⟩ := h.trace
    exact ⟨a ++ b, by rw [second, first, Array.append_assoc]⟩

theorem literalGrowth (bound : Below rt) (n : Nat) :
    Growth rt (literal rt (.nat n)).1 := by
  have invariant := bound.after n
  have keep := fun fresh : SourceHeapFresh rt => freshLiteral fresh n
  by_cases small : n ≤ maxTaggedPayload
  · simpa [literal, small] using Growth.refl bound
  simp only [literal, small, ↓reduceIte] at invariant keep ⊢
  refine ⟨invariant, keep, Nat.le_succ _, ?_, ?_, rfl, rfl, ⟨#[], by simp [alloc]⟩⟩
  · intro l lt
    simp [alloc, findCell?, Nat.ne_of_gt lt]
  · intro l lo hi
    have eq := Nat.le_antisymm (Nat.le_of_lt_succ hi) lo
    subst l
    exact ⟨n, Nat.lt_of_not_ge small, by simp [alloc, findCell?]⟩

theorem addGrowth (bound : Below rt) (u v : Value) (n : Nat) :
    Growth rt (additionRuntime rt u v n) := by
  have g := literalGrowth bound n
  refine ⟨g.bounded, fun f => ⟨(g.fresh f).keysNodup, (g.fresh f).belowCursor⟩, g.cursor, g.old, g.new, rfl, ?_, ?_⟩
  · rfl
  · refine ⟨#[⟨``Nat.add, #[u,v], (literal rt (.nat n)).2⟩], ?_⟩
    change rt.trace.push _ = _
    simp
    rfl

theorem Growth.retain (g : Growth rt next) (bound : Below rt)
    (arg : NatArgument rt v n) : NatArgument next v n := by
  cases arg with
  | tagged => exact .tagged _
  | heap l cell k live natural =>
    apply NatArgument.heap l cell _ _ natural
    unfold getLiveCell at live ⊢
    cases found : findCell? rt.heap l with
    | none => rw [found] at live; contradiction
    | some c =>
      rw [g.old l (bound _ _ found)]
      exact live

/-- A produced heap value is outside the entire entry heap. Tagged
results are unrestricted by this pointer condition. -/
def Local (base : RuntimeState) (v : Value) : Prop :=
  ∀ l, v = .object (.heap l) → base.nextLocation ≤ l

theorem Growth.localLiteral (g : Growth base rt) (n : Nat) :
    Local base (literal rt (.nat n)).2 := by
  intro l eq
  rw [literal] at eq
  split at eq
  · cases eq
  · cases eq
    exact g.cursor

theorem Growth.owned (g : Growth base rt) {l : Location}
    (localRef : Local base (.object (.heap l)))
    (arg : NatArgument rt (.object (.heap l)) n) :
    base.nextLocation ≤ l ∧ maxTaggedPayload < n ∧
      findCell? rt.heap l = some { object := .natural n } := by
  cases arg with
  | heap _ cell _ live natural =>
    unfold getLiveCell at live
    cases found : findCell? rt.heap l with
    | none => rw [found] at live; contradiction
    | some c =>
      have lo := localRef l rfl
      obtain ⟨k, wide, read⟩ := g.new l lo (g.bounded _ _ found)
      rw [read] at live
      cases Except.ok.inj live
      cases natural
      exact ⟨lo, wide, found.symm.trans read⟩

end Source

end FirBlueprint.Targets.NatFragment

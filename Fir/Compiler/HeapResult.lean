module

public import Fir.Compiler.Simulation.Paths

/-!
# Returning an exact heap to the caller

A successful closed return carries a graph ranking and liveness for the
result and the caller's shares. Follow these edges to establish the full
content comparison, including hidden closure captures. The next invocation
uses an empty trace on the same heap.
-/

@[expose] public section

namespace Fir.Compiler.Contract

open Lean Fir.LeanIR Fir.Wasm.Concrete Fir.Compiler.Simulation

variable {m : Spec.Module} {rt : Spec.Runtime .bits32} {roots : Spec.Roots}
  {v : Spec.Value .bits32} {mode : Spec.ResultMode} {base : List Spec.Location}
  {src : Spec.ExternalOracle .bits32}

/-- Content equality is reflexive at live roots of a closed ownership graph.
There is no such property at an arbitrary address, which can be dead. -/
theorem Same.of_live (owned : Spec.Ownership m rt roots Spec.noSlots)
    {l : Spec.Location} (live : Spec.LiveAt rt.heap l) :
    Same rt.heap rt.heap (.object (.heap l)) (.object (.heap l)) := by
  obtain ⟨rank, graph⟩ := owned.graph
  suffices aux : ∀ n i, rank i < n → Spec.LiveAt rt.heap i →
      Same rt.heap rt.heap (.object (.heap i)) (.object (.heap i)) from
    aux _ l (Nat.lt_succ_self _) live
  intro n
  induction n with
  | zero => intro i lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rintro i bound ⟨c, found, alive⟩
    refine .heap found found alive alive rfl ?_
    intro j w u get get'
    rw [get] at get'
    cases get'
    cases w with
    | erased => exact .erased
    | scalar s => exact .scalar s
    | object o =>
      cases o with
      | tagged a p => exact .tagged a p p
      | heap child =>
        obtain ⟨d, atChild, childLive, less, _⟩ :=
          graph i c j _ child found alive get rfl rfl
        exact ih child (by omega) ⟨d, atChild, childLive⟩

private theorem Same.of_root (owned : Spec.Ownership m rt roots Spec.noSlots)
    (root : ∀ l, Spec.pointsTo v l → l ∈ roots.owned ++ roots.borrowed) :
    Same rt.heap rt.heap v v := by
  cases v with
  | erased => exact .erased
  | scalar s => exact .scalar s
  | object o =>
    cases o with
    | tagged a p => exact .tagged a p p
    | heap l => exact .of_live owned (owned.rootsLive l (root l rfl))

private theorem result_contents
    (owned : Spec.Owned m ⟨.ret v mode, [], rt⟩ [] Spec.noSlots base) :
    Same rt.heap rt.heap v v ∧
      ListRel (fun l k => Same rt.heap rt.heap (.object (.heap l)) (.object (.heap k)))
        base base := by
  have ok : Spec.Ownership m rt
      (Spec.Roots.add {owned := base} v (mode == .borrowed)) Spec.noSlots := owned.heap
  refine ⟨.of_root ok ?_, rfl, ?_⟩
  · exact fun _ point => Spec.Roots.add_live point
  · intro i hi _
    apply Same.of_live ok
    apply ok.rootsLive
    have mem := List.getElem_mem (l := base) hi
    unfold Spec.Roots.add
    split
    · exact List.mem_append_left _ mem
    · split <;> simp [mem]

variable {H : HeapRelation} {startMap finalMap : AddrMap}
  {input : SourceInput} {init : TargetInit} {c : ConcreteValue} {out : InstanceState}

/-- An exact return with closed slots discharges the full result relation.
Cache contents and their provenance are separate from the heap invariant.
Only the initial caller addresses have to survive to the return boundary. -/
theorem ResultRel.of_owned_return
    (held : ListRel (fun l a => startMap l = some a ∧ a.classify = .heap)
      input.base init.hostAddrs)
    (kept : ∀ l ∈ input.base, ∀ addr, startMap l = some addr → finalMap l = some addr)
    (heap : H rt.heap out.mem finalMap)
    (caches : CachesRel finalMap rt.globals out.caches)
    (genuine : GenuineCaches m src rt)
    (owned : Spec.Owned m ⟨.ret v mode, [], rt⟩ [] Spec.noSlots input.base)
    (val : SpecValueRel finalMap c v) :
    ResultRel m src H ⟨⟨out, c⟩, init.hostAddrs⟩ ⟨rt, v, mode, input.base⟩ := by
  obtain ⟨same, sameBase⟩ := result_contents owned
  have next : Spec.Owned m ⟨.ret v mode, [], {rt with trace := #[]}⟩ [] Spec.noSlots input.base :=
    ⟨rfl, { owned.heap with }⟩
  refine ⟨{rt with trace := #[]}, v, input.base, finalMap, ⟨heap, caches, held.1, ?_⟩, val,
    rfl, rfl, next, genuine, same, sameBase⟩
  intro i hi hj
  obtain ⟨atStart, kind⟩ := held.2 i hi hj
  exact ⟨kept _ (List.getElem_mem hi) _ atStart, kind⟩

variable {entry : Name} {n : Nat}

/-- No lexical variables remain at a final return. The explicit slot
condition excludes intermediate states of an in-place update. -/
theorem owned_final
    (evidence : Tier1Evidence m entry src (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr ⟨.ret v mode, [], rt⟩)
    (closed : (evidence.cuts n).slots = Spec.noSlots) :
    Spec.Owned m ⟨.ret v mode, [], rt⟩ [] Spec.noSlots input.base := by
  have ok := evidence.preserved.owned n _ reached
  have aligned := ok.aligned
  have empty : (evidence.cuts n).vars = [] := by
    simpa [Spec.Aligned, Spec.bindings] using aligned
  rw [closed, empty] at ok
  exact ok

/-- With no owned roots a final cut is closed, even for a borrowed return.
This includes every scalar return to a caller holding no shares. -/
theorem closed_final_of_no_owned
    (evidence : Tier1Evidence m entry src (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr ⟨.ret v mode, [], rt⟩)
    (empty : input.base = [])
    (noOwner : v.loc? = none ∨ mode = .borrowed) :
    (evidence.cuts n).slots = Spec.noSlots := by
  have ok := evidence.preserved.owned n _ reached
  have none : (evidence.cuts n).vars = [] := by
    simpa [Spec.Aligned, Spec.bindings] using ok.aligned
  rw [none] at ok
  funext l i
  change (evidence.cuts n).slots l i = false
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_, _, _, _, _, mem, _⟩ := ok.heap.opened _ _ yes
  change l ∈ (Spec.Roots.add {owned := input.base} v (mode == .borrowed)).owned at mem
  rw [empty] at mem
  rcases noOwner with no | rfl
  · simp [Spec.Roots.add, no] at mem
  · have yes : (Spec.ResultMode.borrowed == Spec.ResultMode.borrowed) = true := rfl
    cases eq : v.loc? <;> simp [Spec.Roots.add, eq, yes] at mem

/-- Recover actual termination with the final runtime from a reached
closed return state. -/
theorem source_of_owned_return
    (fresh : input.rt.trace = #[])
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr ⟨.ret v mode, [], rt⟩)
    (owned : Spec.Owned m ⟨.ret v mode, [], rt⟩ [] Spec.noSlots input.base) :
    SourceBehaves m (Spec.stickyRcPolicy .bits32) src entry input
      (.terminates (publicObservedTrace m rt.trace) rt.world ⟨rt, v, mode, input.base⟩) := by
  have safe (l) (ptr : Spec.pointsTo v l) : Spec.LiveAt rt.heap l :=
    owned.heap.rootsLive l (Spec.Roots.add_live ptr)
  obtain ⟨value, read⟩ := owned.heap.maintained.observe_progress safe
  have done : Spec.step m (Spec.stickyRcPolicy .bits32) src ⟨.ret v mode, [], rt⟩ =
      .inl (.terminates rt.trace rt.world value) := by
    simp only [Spec.step, Spec.advance, Spec.ensure, owned.heap.maintained.deepLive safe, read]
    rfl
  exact ⟨fresh, .terminates rt.trace rt.world value,
    .finite (n := n + 1) (by rw [Spec.atTime, reached]; exact done),
    n, v, mode, rt, reached, done, rfl⟩

/-- The terminating branch of the artifact contract for an exact returned
heap. Both sides of the result comparison use the same full graph. Caller
addresses come from the initial state, including when the target map grew. -/
theorem owned_return_refines
    (evidence : Tier1Evidence m entry src (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (fresh : input.rt.trace = #[])
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr ⟨.ret v mode, [], rt⟩)
    (closed : (evidence.cuts n).slots = Spec.noSlots)
    (start : StateRel H startMap input.rt init.state input.base init.hostAddrs)
    (ext : startMap.Extends finalMap)
    (heap : H rt.heap out.mem finalMap)
    (caches : CachesRel finalMap rt.globals out.caches)
    (genuine : GenuineCaches m src rt)
    (val : SpecValueRel finalMap c v)
    {tr : Array Observed} {w : Nat} (trace : TraceRel Eq tr (publicObservedTrace m rt.trace))
    (world : w = rt.world)
    (cut : Array Observed → Nat → ExhaustionWitness → Prop) :
    ∃ b, SourceBehaves m (Spec.stickyRcPolicy .bits32) src entry input b ∧
      Behavior.Refines Eq (ResultRel m src H) cut
        (keepHost init (.terminates tr w ⟨out, c⟩)) b := by
  have owned := owned_final evidence reached closed
  refine ⟨_, source_of_owned_return fresh reached owned, trace, world, ?_⟩
  exact ResultRel.of_owned_return start.host (fun l _ addr => ext l addr)
    heap caches genuine owned val

end Fir.Compiler.Contract

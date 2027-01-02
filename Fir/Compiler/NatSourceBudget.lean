module

public import Fir.Compiler.HeapHeadroom
public import Fir.Compiler.NatPowerAllocation
public import Fir.Compiler.PrimitiveTable

/-!
# The charge paid by a successful source arithmetic call

The table determines the answer and `build` constructs its source object.
Read the cost from that construction and from the state actually reached in
a small run, including the trace budget. This works at any permissible base.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Compiler.NatAllocation

open Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.Primitives Fir.Wasm.Concrete
open Fir.Wasm.Concrete.SpecHeap

theorem build_charge (h : Spec.Heap .bits32) (n : Nat) :
    heapBytes (build h (Leaf.give n)).1 = heapBytes h + charge n := by
  by_cases small : n ≤ WordSize.bits32.maxTaggedPayload
  · have tag : Leaf.give n = .tagged n small := dite_eq_left small
    rw [tag, charge, ite_eq_left (show n ≤ Impure.maxTaggedPayload from small)]
    rfl
  · have big : Leaf.give n = .leaf (.natural n) := dite_eq_right small
    rw [big, charge, ite_eq_right (show ¬n ≤ Impure.maxTaggedPayload from small)]
    exact heapBytes_alloc _

/-- This conclusion follows from the actual scalar table reply. For example
the arguments can be heap naturals and the result a tag. -/
theorem source_charge {req : Spec.Request .bits32} {op : Nat → Nat → Nat}
    {x y : Nat} {h h' : Spec.Heap .bits32} {w w' v report}
    (entry : leafTable req.name = some (fn2 op))
    (args : contents h req.args = some [Leaf.give x, Leaf.give y])
    (reply : scalarPrimitives.meaning req h w = .ok v h' w' report) :
    heapBytes h' = heapBytes h + charge (op x y) ∧ v = (build h (Leaf.give (op x y))).2 := by
  change leafMeaning (fun cs => do (← leafTable req.name) cs) req h w = _ at reply
  have run : (do (← leafTable req.name) [Leaf.give x, Leaf.give y]) =
      some (Leaf.give (op x y)) := by
    rw [entry]
    exact fn2_give op x y
  simp only [leafMeaning, args, Option.bind_some, run] at reply
  split at reply
  · split at reply
    · cases reply
      exact ⟨build_charge h _, rfl⟩
    · contradiction
  · contradiction

/-- A trace can also reserve bytes. Even without counting the event's
reservation the pre-call charge plus the result must fit the floor. -/
theorem paid_by_small_run {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {entry input time}
    {next : Spec.State .bits32} {tr : Array (Spec.Event .bits32)} {event}
    {req : Spec.Request .bits32} {op : Nat → Nat → Nat} {x y : Nat}
    {h : Spec.Heap .bits32} {w w' v report}
    (small : SmallRun m src entry input)
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) time = .inr next)
    (trace : next.rt.trace = tr.push event)
    (table : leafTable req.name = some (fn2 op))
    (args : contents h req.args = some [Leaf.give x, Leaf.give y])
    (reply : scalarPrimitives.meaning req h w = .ok v next.rt.heap w' report) :
    heapBytes h + traceBytes tr + charge (op x y) ≤ floorBytes := by
  have within := (small.2 time next reached).1
  rw [(source_charge table args reply).1, trace, traceBytes_push] at within
  omega

private theorem in_heap {h : Spec.Heap .bits32} {v : Spec.Value .bits32} {n : Nat}
    (read : content h v = some (.leaf (.natural n))) :
    .natural n ∈ h.toList.map (·.object) := by
  match v with
  | .erased | .scalar _ | .object (.tagged ..) => cases read
  | .object (.heap i) =>
    rw [content] at read
    cases cell : h[i]? with
    | none => simp [cell] at read
    | some c =>
      simp only [cell, Option.bind_eq_bind, Option.bind_some] at read
      split at read
      · exact List.mem_map.mpr ⟨c, Array.mem_toList_iff.mpr (Array.mem_of_getElem? cell),
          by simpa using read⟩
      · contradiction

/-- An argument too large for a tag must be backed by a source cell. -/
theorem operand {h : Spec.Heap .bits32} {n : Nat}
    (big : 2^64 ≤ n) {vs : List (Spec.Value .bits32)} {cs : List Content}
    (read : vs.mapM (content h) = some cs) (mem : Leaf.give n ∈ cs) :
    .natural n ∈ h.toList.map (·.object) := by
  have large : ¬ n ≤ WordSize.bits32.maxTaggedPayload :=
    Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : WordSize.bits32.maxTaggedPayload < 2 ^ 64) big)
  rw [show Leaf.give n = .leaf (.natural n) from dite_eq_right large] at mem
  induction vs generalizing cs with
  | nil => simp at read; subst cs; contradiction
  | cons v vs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨a, read, as, rest, eq⟩ := read
    cases eq
    rcases List.mem_cons.mp mem with rfl | later
    · exact in_heap read
    · exact ih rest later

/-- The wide branch implies that both numbers came from distinct cells. -/
theorem wide_buffers {x y : Nat} {h : Spec.Heap .bits32} {vs : Array (Spec.Value .bits32)}
    (args : contents h vs = some [Leaf.give x, Leaf.give y])
    (large : 2^64 ≤ y) (wide : 32 ≤ x.log2 - y.log2) (small : heapBytes h ≤ floorBytes) :
    payloadBytes (.natural y) ≤ 524240 ∧ cellBytes (.natural y) ≤ 524272 := by
  have lg : 64 ≤ y.log2 := (Nat.le_log2 (by omega)).2 large
  have nz : x ≠ 0 := by intro eq; rw [eq] at wide; simp at wide
  have left : 2^64 ≤ x := (Nat.le_log2 nz).1 (by omega)
  exact wide_division (operand left args (by simp)) (operand large args (by simp)) wide small

open Fir.Compiler.NatPowerCost

end Fir.Compiler.NatAllocation

import FirBlueprint.Targets.UnifiedShowcase

/-! Exact source heap left by factorial and by its mixed caller. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ScalarFragment.Examples (roundTripRuntime)
open LCNF.ImpureType (tobject)
open private natImport from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private factorialProduct comparisonRuntime from FirBlueprint.Targets.UnifiedFragmentPreservation
open private natRequest from FirBlueprint.Targets.UnifiedFragmentExecution

namespace FirBlueprint.Targets.UnifiedFragment.Examples

theorem factorialTagged_iff (n : Nat) : n.factorial ≤ maxTaggedPayload ↔ n ≤ 20 :=
  factorialFits_iff (by decide +kernel) (by decide +kernel) n

theorem factorialImmediate_iff (n : Nat) : n.factorial ≤ maxImmediatePayload ↔ n ≤ 12 :=
  factorialFits_iff (by decide +kernel) (by decide +kernel) n

theorem factorialFree_iff_immediate (n : Nat) :
    factorialAllocationBytes n = 0 ↔ n.factorial ≤ maxImmediatePayload :=
  (factorialFree_iff n).trans (factorialImmediate_iff n).symm

def productCell (offset : Nat) : HeapCell := { object := .natural (21 + offset).factorial }

/-- Latest first, starting with 21! at the incoming cursor. -/
def products (base : Location) : Nat → Heap
  | 0 => []
  | count + 1 => (base + count, productCell count) :: products base count

def factorialValue (base : Location) (n : Nat) : Value :=
  if n ≤ 20 then .object (.tagged (UInt64.ofNat n.factorial))
  else .object (.heap (base + (n - 21)))

/-- When all predecessors are tagged, the only source allocations
are the successive products above the source tag limit. -/
theorem factorialHeap (n : Nat) (s : RuntimeState) (input : Value)
    (bound : n ≤ maxTaggedPayload + 1) :
    let result := factorialResult n s input
    result.1.heap = products s.nextLocation (n - 20) ++ s.heap ∧
    result.1.nextLocation = s.nextLocation + (n - 20) ∧
    result.2 = factorialValue s.nextLocation n := by
  induction n generalizing s input with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    let compared := comparisonRuntime s input (n + 1)
    let pred := semanticNaturalExternalResponse compared n
    let beforeCall := semanticExternalRuntimeAfter
      (natRequest (natImport ``Nat.sub tobject) input (.object (.tagged 1))) compared pred
    have le : n ≤ maxTaggedPayload := by omega
    have old : beforeCall.heap = s.heap ∧ beforeCall.nextLocation = s.nextLocation := by
      simp [beforeCall, pred, semanticNaturalExternalResponse, semanticExternalRuntimeAfter,
        literal, le]
      exact ⟨rfl, rfl⟩
    obtain ⟨heap, cursor, _⟩ := ih beforeCall pred.value (by omega)
    rw [old.1, old.2] at heap
    rw [old.2] at cursor
    change let result := factorialProduct n input (factorialResult n beforeCall pred.value)
           result.1.heap = _ ∧ result.1.nextLocation = _ ∧ result.2 = _
    by_cases small : n + 1 ≤ 20
    · have tag := (factorialTagged_iff _).mpr small
      simp [factorialProduct, semanticNaturalExternalResponse, semanticExternalRuntimeAfter, literal,
        tag, heap, cursor, Nat.sub_eq_zero_of_le small, Nat.sub_eq_zero_of_le (by omega : n ≤ 20),
        factorialValue, small]
    · have large := mt (factorialTagged_iff _).mp small
      have growth : n + 1 - 20 = (n - 20) + 1 := by omega
      have offset : n + 1 - 21 = n - 20 := by omega
      have fact : 21 + (n - 20) = n + 1 := by omega
      simp [factorialProduct, semanticNaturalExternalResponse, semanticExternalRuntimeAfter, literal,
        large, alloc, heap, cursor, growth, offset, products, productCell, fact, factorialValue, small,
        Nat.add_assoc]


theorem products_length (base count : Nat) : (products base count).length = count := by
  induction count <;> simp_all [products]

theorem products_live (base count : Nat) :
    (products base count).filter (fun entry => entry.2.live) = products base count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [products, List.filter_cons, ih]
    rfl

theorem products_above (base count : Nat) :
    ∀ entry ∈ products base count, base ≤ entry.1 := by
  induction count with
  | zero => simp [products]
  | succ n ih =>
    intro entry h
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.le_add_right _ _
    · exact ih entry rest

open private releaseSingle releaseLeaf from FirBlueprint.Targets.UnifiedShowcaseRelease

namespace Showcase

/-- After dropping the result, earlier products remain live. -/
def dropped : Nat → Heap
  | 0 => []
  | m + 1 => (2 + m, dead (productCell m)) :: products 2 m

private theorem dropped_above (count : Nat) :
    ∀ entry ∈ dropped count, 2 ≤ entry.1 := by
  cases count with
  | zero => simp [dropped]
  | succ m =>
    intro entry h
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.le_add_right _ _
    · exact products_above _ _ entry rest

private theorem dropProduct (s : RuntimeState) (n : Nat) (tail : Heap)
    (heap : s.heap = products 2 (n - 20) ++ tail) :
    decValue s (factorialValue 2 n) 1 true =
      .ok { s with heap := dropped (n - 20) ++ tail } := by
  by_cases small : n ≤ 20
  · rw [factorialValue, ite_eq_left small, Nat.sub_eq_zero_of_le small]
    rw [Nat.sub_eq_zero_of_le small] at heap
    change s.heap = tail at heap
    subst tail
    rfl
  · let m := n - 21
    have count : n - 20 = m + 1 := by dsimp [m]; omega
    rw [count] at heap ⊢
    rw [factorialValue, ite_eq_right small]
    let t := { s with heap := dropped (m + 1) ++ tail }
    have found : findCell? s.heap (2 + m) = some (productCell m) := by
      simp [heap, products, findCell?]
    have changed : setCell s (2 + m) (dead (productCell m)) = .ok t := by
      simp [setCell, heap, products, replaceCell, t, dropped]
    have dec := releaseLeaf found rfl rfl rfl rfl changed s.heap.length
    change decValue s (.object (.heap (2 + m))) 1 true = .ok t
    simp [decValue, List.foldlM, decValueOnce, decLocation, dec, Bind.bind, Except.bind]
    rfl



private theorem underProducts (pref : Heap) (above : ∀ entry ∈ pref, 2 ≤ entry.1)
    (tail : Heap) (l : Location) (lt : l < 2) (c : HeapCell) :
    findCell? (pref ++ tail) l = findCell? tail l ∧
    replaceCell (pref ++ tail) l c = (pref ++ ·) <$> replaceCell tail l c := by
  induction pref with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨i, cell⟩ := p
    have ne : i ≠ l := Nat.ne_of_gt (Nat.lt_of_lt_of_le lt (above _ (List.mem_cons_self ..)))
    obtain ⟨find, replace⟩ := ih (fun e h => above e (List.mem_cons_of_mem _ h))
    simp [findCell?, replaceCell, ne, find, replace, Function.comp_def]

def spent (x : UInt64) : Heap :=
  [(1, dead optionCell), (0, dead (semanticBoxCell (.uint64 x)))]

private theorem dropPair (s : RuntimeState) (x : UInt64) (count : Nat)
    (heap : s.heap = dropped count ++ (roundTripRuntime x).heap) :
    decValue s (.object (.heap 1)) 1 true =
      .ok { s with heap := dropped count ++ spent x } := by
  let box := semanticBoxCell (.uint64 x)
  let once : Heap := [(1, dead optionCell), (0, box)]
  let mid := { s with heap := dropped count ++ once }
  let t := { s with heap := dropped count ++ spent x }
  obtain ⟨findParent, replaceParent⟩ :=
    underProducts _ (dropped_above count) (roundTripRuntime x).heap 1 (by decide) (dead optionCell)
  obtain ⟨findChild, replaceChild⟩ :=
    underProducts _ (dropped_above count) once 0 (by decide) (dead box)
  have parent : findCell? s.heap 1 = some optionCell := by rw [heap, findParent]; rfl
  have child : findCell? mid.heap 0 = some box := findChild.trans rfl
  have changed : setCell s 1 (dead optionCell) = .ok mid := by
    rw [setCell, heap, replaceParent]
    rfl
  have written : setCell mid 0 (dead box) = .ok t := by
    unfold setCell
    rw [show mid.heap = dropped count ++ once from rfl, replaceChild]
    rfl
  have leaf : decLocationFuel s.heap.length mid 0 = .ok t := by
    rw [heap, List.length_append, show (roundTripRuntime x).heap.length = 2 from rfl]
    exact releaseSingle (v := .scalar (.uint64 x)) child rfl rfl rfl rfl written _
  have parentStep : decLocation s 1 = .ok t :=
    (releaseSingle (v := .object (.heap 0)) parent rfl rfl rfl rfl changed s.heap.length).trans leaf
  simp [decValue, List.foldlM, decValueOnce, parentStep, Bind.bind, Except.bind]
  rfl



variable {x k : UInt64} {t : RuntimeState}

theorem Released.heap_eq (released : Released x k t) (bound : k.toNat ≤ maxTaggedPayload + 1) :
    t.heap = dropped (k.toNat - 20) ++ spent x ∧ t.nextLocation = 2 + (k.toNat - 20) := by
  obtain ⟨mid, drop, dec⟩ := released.drops
  obtain ⟨heap, cursor, val⟩ := factorialHeap k.toNat (roundTripRuntime x) (.object (.tagged k)) bound
  change (answer x k).1.heap = products 2 (k.toNat - 20) ++ (roundTripRuntime x).heap at heap
  change (answer x k).2 = factorialValue 2 k.toNat at val
  rw [val, dropProduct _ _ _ heap] at drop
  cases drop
  rw [dropPair _ x (k.toNat - 20) rfl] at dec
  cases dec
  exact ⟨rfl, cursor⟩

/-- All live cells are precisely the intermediate products 21!, …,
(n−1)!, latest first. The mixed entry drops only the last product. -/
theorem Released.live (released : Released x k t) (bound : k.toNat ≤ maxTaggedPayload + 1) :
    t.heap.filter (fun entry => entry.2.live) = products 2 (k.toNat - 21) := by
  rw [(released.heap_eq bound).1, List.filter_append]
  have noPair : (spent x).filter (fun entry => entry.2.live) = [] := by rfl
  rw [noPair, List.append_nil]
  by_cases small : k.toNat ≤ 20
  · rw [Nat.sub_eq_zero_of_le small, Nat.sub_eq_zero_of_le (by omega : k.toNat ≤ 21)]
    rfl
  · rw [show k.toNat - 20 = (k.toNat - 21) + 1 by omega, dropped, List.filter_cons, products_live]
    rfl

theorem Released.counts (released : Released x k t) (bound : k.toNat ≤ maxTaggedPayload + 1) :
    t.heap.length = 2 + (k.toNat - 20) ∧
    (t.heap.filter (fun entry => entry.2.live)).length = k.toNat - 21 := by
  rw [released.live bound, products_length, (released.heap_eq bound).1,
    List.length_append, show (spent x).length = 2 from rfl, Nat.add_comm 2]
  have size (m : Nat) : (dropped m).length = m := by
    cases m <;> simp [dropped, products_length]
  rw [size]
  exact ⟨rfl, rfl⟩

theorem Released.all_dead_iff (released : Released x k t) (bound : k.toNat ≤ maxTaggedPayload + 1) :
    (∀ entry ∈ t.heap, entry.2.live = false) ↔ k.toNat ≤ 21 := by
  have count := (released.counts bound).2
  rw [← Nat.sub_eq_zero_iff_le, ← count, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp

end Showcase


/-- Multiplication j follows all comparisons and subtractions, then
the first j−1 multiplications. Its result word can be located by index. -/
theorem factorialEvent (n j : Nat) (s : RuntimeState) (input : Value)
    (bound : n ≤ maxTaggedPayload + 1) (pos : 1 ≤ j) (le : j ≤ n) :
    ∃ event, (factorialResult n s input).1.trace[s.trace.size + 2 * n + j]? = some event ∧
      event.name = ``Nat.mul ∧ event.result = factorialValue s.nextLocation j := by
  induction n generalizing s input with
  | zero => omega
  | succ n ih =>
    let compared := comparisonRuntime s input (n + 1)
    let pred := semanticNaturalExternalResponse compared n
    let beforeCall := semanticExternalRuntimeAfter
      (natRequest (natImport ``Nat.sub tobject) input (.object (.tagged 1))) compared pred
    let recResult := factorialResult n beforeCall pred.value
    have size : beforeCall.trace.size = s.trace.size + 2 := by
      simp [beforeCall, compared, semanticExternalRuntimeAfter]
    have original : beforeCall.nextLocation = s.nextLocation := by
      simp [beforeCall, pred, semanticNaturalExternalResponse, semanticExternalRuntimeAfter,
        literal, show n ≤ maxTaggedPayload by omega]
      rfl
    have recSize : recResult.1.trace.size = s.trace.size + 2 + 3 * n + 1 := by
      rw [show recResult = factorialResult n beforeCall pred.value from rfl, Showcase.factorialTrace, size]
    let event := semanticExternalEvent (natRequest (natImport ``Nat.mul tobject) input recResult.2)
      (factorialResult (n + 1) s input).2
    change ∃ ev, (recResult.1.trace.push event)[_]? = some ev ∧ _
    by_cases last : j = n + 1
    · subst j
      refine ⟨event, ?_, rfl, (factorialHeap (n + 1) s input bound).2.2⟩
      rw [show s.trace.size + 2 * (n + 1) + (n + 1) = recResult.1.trace.size by omega]
      simp
    · obtain ⟨ev, found, name, value⟩ := ih beforeCall pred.value (by omega) (by omega)
      refine ⟨ev, ?_, name, value.trans (by rw [original])⟩
      have lt : s.trace.size + 2 * (n + 1) + j < recResult.1.trace.size := by omega
      rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt]
      rw [show s.trace.size + 2 * (n + 1) + j = beforeCall.trace.size + 2 * n + j by omega]
      exact found

end FirBlueprint.Targets.UnifiedFragment.Examples

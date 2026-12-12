import FirBlueprint.Targets.UnifiedFactorialExport

/-! The mixed export releases the factorial result, the Option and
its word box. Recursive factorial can allocate arbitrarily many cells
in front of that original pair. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ScalarFragment.Examples (roundTripRuntime)
open LCNF.ImpureType (tobject)
open private natImport someInfo
  from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private Fresh Retains factorialDerivation literalHeap factorialProduct comparisonRuntime
  from FirBlueprint.Targets.UnifiedFragmentPreservation
open private natRequest from FirBlueprint.Targets.UnifiedFragmentExecution

namespace FirBlueprint.Targets.UnifiedFragment.Examples.Showcase

def dead (cell : HeapCell) : HeapCell := { cell with live := false, rc := 0 }

private theorem releaseLeaf {s t : RuntimeState} {cell : HeapCell} {loc : Location}
    (found : findCell? s.heap loc = some cell) (live : cell.live)
    (ordinary : cell.persistent = false) (unique : cell.rc = 1)
    (leaf : cell.object.ownedValues = #[])
    (changed : setCell s loc (dead cell) = .ok t) (fuel : Nat) :
    decLocationFuel (fuel + 1) s loc = .ok t := by
  have read : getLiveCell s loc = .ok cell := by simp [getLiveCell, found, live]
  simp only [dead, ordinary] at changed
  simp [decLocationFuel, read, ordinary, unique, leaf, changed, Bind.bind, Except.bind]
  rfl

/-- A natural returned as a heap object is released by the caller's
decrement. Target promotions of source tags need no source heap update. -/
def ProductReleased (value : Value) (n : Nat) (s : RuntimeState) : Prop :=
  ∀ loc, value = .object (.heap loc) →
    findCell? s.heap loc = some (dead { object := .natural n })

private theorem discardNatural {before : RuntimeState} (request : ExternalRequest) (n : Nat)
    (fresh : Fresh before) :
    let response := semanticNaturalExternalResponse before n
    let s := semanticExternalRuntimeAfter request before response
    ∃ t, decValue s response.value 1 true = .ok t ∧ Retains before t ∧
      ProductReleased response.value n t := by
  let response := semanticNaturalExternalResponse before n
  let s := semanticExternalRuntimeAfter request before response
  by_cases small : n ≤ maxTaggedPayload
  · have tagged : response.value = .object (.tagged (UInt64.ofNat n)) := by
      simp [response, semanticNaturalExternalResponse, literal, small]
    refine ⟨s, ?_, ?_, ?_⟩
    · change decValue s response.value 1 true = _
      rw [tagged]
      rfl
    · intro l c h
      simpa [s, semanticExternalRuntimeAfter, response, semanticNaturalExternalResponse, literal, small] using h
    · intro l eq
      rw [tagged] at eq
      cases eq
  · let cell : HeapCell := { object := .natural n }
    let loc := before.nextLocation
    have heap : s.heap = (loc, cell) :: before.heap := by
      simp [s, response, semanticExternalRuntimeAfter, semanticNaturalExternalResponse, literal, small,
        alloc, cell, loc]
    have ptr : response.value = .object (.heap loc) := by
      simp [response, semanticNaturalExternalResponse, literal, small, alloc, loc]
    have found : findCell? s.heap loc = some cell := by simp [heap, findCell?]
    obtain ⟨t, changed, post, frame, _⟩ := Fir.LeanIR.Impure.setCell_spec_of_find s loc cell (dead cell) found
    refine ⟨t, ?_, ?_, ?_⟩
    · change decValue s response.value 1 true = _
      rw [ptr]
      have dec := releaseLeaf found rfl rfl rfl rfl changed s.heap.length
      simp [decValue, List.foldlM, decValueOnce, decLocation, dec, Bind.bind, Except.bind]
      rfl
    · intro l c h
      have ne : l ≠ loc := Nat.ne_of_lt (fresh _ _ h)
      simpa only [frame l ne, heap, findCell?, beq_eq_false_iff_ne.mpr ne.symm, Bool.false_eq_true,
        ↓reduceIte] using h
    · intro l eq
      rw [ptr] at eq
      cases eq
      exact post

/-- Releasing the recursive result preserves every cell that was in
the heap before the factorial invocation. -/
theorem discardFactorial (n : Nat) {s : RuntimeState} {input : Value}
    (fresh : ∀ l c, findCell? s.heap l = some c → l < s.nextLocation)
    (argument : NatArgument s input n) :
    let answer := factorialResult n s input
    ∃ t, decValue answer.1 answer.2 1 true = .ok t ∧
      (∀ l c, findCell? s.heap l = some c → findCell? t.heap l = some c) ∧
      ProductReleased answer.2 n.factorial t := by
  cases n with
  | zero =>
    exact ⟨comparisonRuntime s input 0, rfl, fun _ _ h => h, by intro loc eq; cases eq⟩
  | succ n =>
    let compared := comparisonRuntime s input (n + 1)
    let pred := semanticNaturalExternalResponse compared n
    let beforeCall := semanticExternalRuntimeAfter
      (natRequest (natImport ``Nat.sub tobject) input (.object (.tagged 1))) compared pred
    have hf := literalHeap (runtime := compared) fresh n
    have predArg : NatArgument beforeCall pred.value n :=
      FirBlueprint.Targets.NatFragment.NatArgument.transportHeap
        (FirBlueprint.Targets.NatFragment.literalNatArgument compared n) rfl
    obtain ⟨middle, recur, _, _, _, freshMiddle, keep, _, exactRecur⟩ :=
      factorialDerivation n (runtime := beforeCall) hf.1 predArg
    obtain ⟨t, dec, frame, released⟩ := discardNatural
      (natRequest (natImport ``Nat.mul tobject) input recur) (n + 1).factorial freshMiddle
    have calcResult : factorialResult (n + 1) s input = factorialProduct n input (middle, recur) :=
      congrArg (factorialProduct n input) exactRecur
    rw [calcResult]
    exact ⟨t, dec, fun l c h => frame l c (keep l c (hf.2 l c h)), released⟩

def optionCell := semanticConstructorCell someInfo #[.object (.heap 0)]

private theorem releaseSingle {s t : RuntimeState} {cell : HeapCell} {loc : Location}
    {v : Value} (found : findCell? s.heap loc = some cell) (live : cell.live)
    (ordinary : cell.persistent = false) (unique : cell.rc = 1)
    (owned : cell.object.ownedValues = #[v])
    (changed : setCell s loc (dead cell) = .ok t) (fuel : Nat) :
    decLocationFuel (fuel + 1) s loc =
      match v with
      | .object (.heap l) => decLocationFuel fuel t l
      | _ => .ok t := by
  have read : getLiveCell s loc = .ok cell := by simp [getLiveCell, found, live]
  simp only [dead, ordinary] at changed
  rw [decLocationFuel]
  simp only [read, ordinary, unique, owned, changed, Bind.bind, Except.bind,
    Bool.false_eq_true, Nat.one_ne_zero, Nat.lt_irrefl, ↓reduceIte]
  rw [← Array.foldlM_toList]
  cases v with
  | scalar => rfl
  | object o =>
    cases o with
    | heap l =>
      simp only [List.foldlM, Bind.bind, Except.bind]
      cases decLocationFuel fuel t l <;> rfl
    | _ => rfl
  | _ => rfl

private theorem discardOption {s : RuntimeState} {x : UInt64}
    (constructor : findCell? s.heap 1 = some optionCell)
    (child : findCell? s.heap 0 = some (semanticBoxCell (.uint64 x))) :
    ∃ t, decValue s (.object (.heap 1)) 1 true = .ok t ∧
      findCell? t.heap 1 = some (dead optionCell) ∧
      findCell? t.heap 0 = some (dead (semanticBoxCell (.uint64 x))) ∧
      ∀ l, l ≠ 0 → l ≠ 1 → findCell? t.heap l = findCell? s.heap l := by
  have pos : 0 < s.heap.length := by
    cases h : s.heap with
    | nil => rw [h] at child; contradiction
    | cons => simp
  obtain ⟨mid, changed, parent, frame, _⟩ :=
    Fir.LeanIR.Impure.setCell_spec_of_find s 1 optionCell (dead optionCell) constructor
  have box := (frame 0 (by decide)).trans child
  obtain ⟨t, written, field, outer, _⟩ :=
    Fir.LeanIR.Impure.setCell_spec_of_find mid 0 _ (dead (semanticBoxCell (.uint64 x))) box
  refine ⟨t, ?_, (outer 1 (by decide)).trans parent, field,
    fun l a b => (outer l a).trans (frame l b)⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have leaf : decLocationFuel s.heap.length mid 0 = .ok t := by
    rw [hk]
    exact releaseSingle (v := .scalar (.uint64 x)) box rfl rfl rfl rfl written _
  have parentStep : decLocation s 1 = .ok t :=
    (releaseSingle (v := .object (.heap 0)) constructor rfl rfl rfl rfl changed s.heap.length).trans leaf
  simp [decValue, List.foldlM, decValueOnce, parentStep, Bind.bind, Except.bind]
  rfl


def args (x k : UInt64) : Array Value := #[.scalar (.uint64 x), .object (.tagged k)]

def answer (x k : UInt64) : RuntimeState × Value :=
  factorialResult k.toNat (roundTripRuntime x) (.object (.tagged k))

theorem factorialTrace (n : Nat) (s : RuntimeState) (input : Value) :
    (factorialResult n s input).1.trace.size = s.trace.size + 3 * n + 1 := by
  induction n generalizing s input with
  | zero => simp [factorialResult, comparisonRuntime, semanticExternalRuntimeAfter]
  | succ n ih =>
    simp only [factorialResult, factorialProduct, semanticExternalRuntimeAfter,
      Array.size_push, ih, comparisonRuntime]
    omega

structure Released (x k : UInt64) (final : RuntimeState) : Prop where
  drops : ∃ t, decValue (answer x k).1 (answer x k).2 1 true = .ok t ∧
    decValue t (.object (.heap 1)) 1 true = .ok final
  option : findCell? final.heap 1 = some (dead optionCell)
  box : findCell? final.heap 0 = some (dead (semanticBoxCell (.uint64 x)))
  product : ProductReleased (answer x k).2 k.toNat.factorial final
  trace : final.trace = (answer x k).1.trace

theorem Released.events {x k : UInt64} {t : RuntimeState} (released : Released x k t) :
    t.trace.size = 3 * k.toNat + 1 := by
  rw [released.trace, answer, factorialTrace]
  change 0 + 3 * k.toNat + 1 = _
  omega

private theorem fresh (x : UInt64) : Fresh (roundTripRuntime x) := by
  intro loc cell found
  change loc < 2
  cases loc with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k => contradiction

theorem release (x k : UInt64) : ∃ t, Released x k t := by
  obtain ⟨mid, drop, keep, released⟩ := discardFactorial k.toNat (fresh x) (.tagged k)
  have oldBox := keep 0 (semanticBoxCell (.uint64 x)) rfl
  have oldOption := keep 1 optionCell rfl
  obtain ⟨t, dec, opt, box, frame⟩ := discardOption oldOption oldBox
  refine ⟨t, ⟨mid, drop, dec⟩, opt, box, ?_,
    ((decValue_runtimeAux drop).trans (decValue_runtimeAux dec)).trace⟩
  intro l eq
  have old := released l eq
  have ne0 : l ≠ 0 := by
    rintro rfl
    rw [oldBox] at old
    exact Bool.noConfusion (congrArg HeapCell.live (Option.some.inj old))
  have ne1 : l ≠ 1 := by
    rintro rfl
    rw [oldOption] at old
    exact Bool.noConfusion (congrArg HeapCell.live (Option.some.inj old))
  exact (frame l ne0 ne1).trans old

end FirBlueprint.Targets.UnifiedFragment.Examples.Showcase

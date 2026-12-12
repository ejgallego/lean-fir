import FirBlueprint.Targets.CapturedListRunner
import FirBlueprint.Targets.CapturedListDepth

/-! Enter the captured recursive exports from ordinary Lean lists. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

theorem length_eq (xs : List Nat) : sourceRecursiveLength xs = xs.length := by
  induction xs <;> simp [sourceRecursiveLength, *]

theorem listSum_eq (xs : List Nat) : sourceListSum xs = xs.sum := by
  induction xs <;> simp [sourceListSum, *]

theorem words (xs : List UInt32) : Words (xs.map UInt32.toNat) := by
  intro n mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  have := x.toNat_lt
  change x.toNat < 4294967296 at this
  omega

/-- Without enough space to marshal the inputs there is no invocation. -/
theorem noRoom {xs} (small : Words xs) (outside : wordModulus < heapBase + bytes xs)
    (program : ImpureProgram) (entry : Name) (gas : Nat) :
    invoke? program entry gas xs = none := by
  unfold invoke?
  cases h : (checkUnifiedCompilation program).toOption with
  | none => rfl
  | some c =>
    have fail : encode? (initialStore c.symbolic c.target.wasmModule unifiedProvider) xs = none := by
      cases eq : encode? (initialStore c.symbolic c.target.wasmModule unifiedProvider) xs with
      | none => rfl
      | some p =>
        exact False.elim (Nat.not_le.mpr outside
          ((encode_iff _ _ small.tagged).mp (Option.isSome_iff_exists.mpr ⟨_, eq⟩)))
    simp [fail]

theorem length {xs} (small : Words xs) (room : heapBase + bytes xs ≤ wordModulus) :
    Agreement capturedRecursiveLength ``sourceRecursiveLength xs xs.length 0 := by
  obtain ⟨sym, target, hosts, compiled, preserve⟩ := Captures.lengthExport
  obtain ⟨st, word, w, encoded, state, repr⟩ :=
    encode sym target.wasmModule xs small.tagged (reserve := 0) (by simpa using room)
  have fixture := fixtureEncodedNatList xs small
  obtain ⟨index, layout⟩ := lengthLayout compiled
  exact agreement capturedRecursiveLength_unifiedProgram Static.captures.2.1 compiled encoded index
    (depth layout state.related state.clear fixture repr) (preserve state fixture repr)

theorem sum {xs} (small : Words xs) (room : heapBase + (bytes xs + sumBytes xs) ≤ wordModulus) :
    Agreement capturedListSum ``sourceListSum xs xs.sum (sumBytes xs) := by
  obtain ⟨sym, target, hosts, compiled, preserve⟩ := Captures.sumExport
  obtain ⟨st, word, w, encoded, state, repr⟩ :=
    encode sym target.wasmModule xs small.tagged (reserve := sumBytes xs) room
  have fixture := fixtureEncodedNatList xs small
  obtain ⟨index, layout, _⟩ := sumLayout compiled
  exact agreement capturedListSum_unifiedProgram Static.captures.2.2 compiled encoded index
    (depth layout state.related state.clear fixture repr) (preserve state fixture repr)

/-- For length the input must fit, and the threshold depends only on
the spine. The original Lean function fixes the mathematical answer. -/
theorem length_eq_some {xs} (small : Words xs) (gas answer : Nat) :
    evaluate? capturedRecursiveLength ``sourceRecursiveLength gas xs = some answer ↔
      heapBase + bytes xs ≤ wordModulus ∧ 3 * xs.length + 2 ≤ gas ∧
        answer = sourceRecursiveLength xs := by
  by_cases room : heapBase + bytes xs ≤ wordModulus
  · rw [(length small room).result, length_eq, and_iff_right room]
    split <;> simp_all [eq_comm]
  · simp [room, evaluate?, noRoom small (Nat.lt_of_not_ge room)]

theorem length_words (xs : List UInt32) (bound : xs.length ≤ 48806434) (gas : Nat) :
    evaluate? capturedRecursiveLength ``sourceRecursiveLength gas (xs.map UInt32.toNat) =
      if 3 * xs.length + 2 ≤ gas then some xs.length else none := by
  have room := (input_uniform_iff _).mpr bound _ (words xs) (List.length_map ..)
  simpa using (length (words xs) room).result gas

theorem sum_words (xs : List UInt32) (bound : xs.length ≤ 33554424) (gas : Nat) :
    evaluate? capturedListSum ``sourceListSum gas (xs.map UInt32.toNat) =
      if 3 * xs.length + 2 ≤ gas then some (sourceListSum (xs.map UInt32.toNat)) else none := by
  have room := sum_fits (words xs) (by simpa using bound)
  simpa [listSum_eq] using (sum (words xs) room).result gas

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

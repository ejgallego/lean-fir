import FirBlueprint.Targets.CapturedListRunner
import FirBlueprint.Targets.CapturedListEncoding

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
  exact agreement capturedRecursiveLength_unifiedProgram Static.captures.2.1 compiled encoded
    (preserve state (fixtureEncodedNatList xs small) repr)

theorem sum {xs} (small : Words xs) (room : heapBase + (bytes xs + sumBytes xs) ≤ wordModulus) :
    Agreement capturedListSum ``sourceListSum xs xs.sum (sumBytes xs) := by
  obtain ⟨sym, target, hosts, compiled, preserve⟩ := Captures.sumExport
  obtain ⟨st, word, w, encoded, state, repr⟩ :=
    encode sym target.wasmModule xs small.tagged (reserve := sumBytes xs) room
  exact agreement capturedListSum_unifiedProgram Static.captures.2.2 compiled encoded
    (preserve state (fixtureEncodedNatList xs small) repr)

/-- For length, a successful evaluation exists exactly when the input fits,
with the result fixed by the original Lean function. -/
theorem length_iff {xs} (small : Words xs) (answer : Nat) :
    (∃ gas, evaluate? capturedRecursiveLength ``sourceRecursiveLength gas xs = some answer) ↔
      heapBase + bytes xs ≤ wordModulus ∧ answer = sourceRecursiveLength xs := by
  by_cases room : heapBase + bytes xs ≤ wordModulus
  · rw [(length small room).iff, length_eq, and_iff_right room]
  · simp [room, evaluate?, noRoom small (Nat.lt_of_not_ge room)]


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

module

public import FirTalos.Binary.OperationCode
public import FirTalos.Binary.LinkerFlow
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentRuntime

/-!
# The code for a decrement

The linker puts the call of a generated wrapper in the place of a decrement. The
wrapper is in every output that calls it, with the code that the emitter makes.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRelease
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code bind_ok regl Free Placed Front)
open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep)
open private decrementOnceCall checkedDecrementCalls rewriteInstruction
  from Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (decrementWrapper operationFunction rewriteFunction
  specializeCheckedDecrementInstructions)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall instructionContainsDirectSelfTailCall)

/-- A decrement by one. The checker accepts no others. -/
def IsDecrement (op : RuntimeOp) : Prop := ∃ check known, op = .dec 1 check known

/-- The code calls the wrapper that the emitter makes for the decrement. -/
def Decrements : Maker := fun op p f => ∃ ordinal check known, op = .dec 1 check known ∧
  decrementWrapper ordinal 1 check = .ok f ∧ p = [.call (.declaration f.name)]

/-- Names of the wrappers. -/
def isWrapper : Name → Bool
  | .str .anonymous s => "fir_release_".toList.isPrefixOf s.toList
  | _ => false

theorem release_wrapper (k : Nat) : isWrapper (releaseName k) = true := by
  show "fir_release_".toList.isPrefixOf (String.toList (_ ++ _)) = true
  rw [List.isPrefixOf_iff_prefix]
  simp only [String.toList_append]
  exact ⟨_, by simp; rfl⟩

theorem release_helper (k : Nat) : isHelper (releaseName k) = true := by
  have wrapper : isWrapper (.str .anonymous s!"fir_release_{k}") = true := release_wrapper k
  have none : (ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName).all (fun n => !isWrapper n) = true := by decide_names
  show isHelper (.str .anonymous s!"fir_release_{k}") = true
  generalize s!"fir_release_{k}" = name at wrapper ⊢
  unfold isHelper
  rw [Bool.and_eq_true]
  constructor
  · obtain ⟨t, eq⟩ := List.isPrefixOf_iff_prefix.mp wrapper
    rw [List.isPrefixOf_iff_prefix, ← eq]
    exact ⟨"release_".toList ++ t, by rw [← List.append_assoc]; rfl⟩
  · rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro mem
    have := Array.all_eq_true_iff_forall_mem.mp none _ (by simpa using mem)
    rw [wrapper] at this; cases this

theorem release_free (k : Nat) : Free (releaseName k) := by
  have wrapper := release_wrapper k
  refine ⟨fun e => ?_, fun e => ?_, fun h mem e => ?_⟩
  · rw [e] at wrapper; revert wrapper; decide_names
  · rw [e] at wrapper; revert wrapper; decide +kernel
  · have none : (ResidentArray.boundsFunctions.all fun h => !isWrapper h.name) = true := by decide_names
    have := Array.all_eq_true_iff_forall_mem.mp none h mem
    rw [e, wrapper] at this; cases this

theorem wrapper_name {k : Nat} {check : Bool} {f : Function} (made : decrementWrapper k 1 check = .ok f) : f.name = releaseName k := by
  cases check <;> (cases made; rfl)

theorem wrapper_calls {k : Nat} {check : Bool} {f : Function} (made : decrementWrapper k 1 check = .ok f) :
    Calls (fun n => n = decrementOnceName) f.body := by
  cases check <;> cases made <;> simp [decrementOnceCall, checkedDecrementCalls, Calls, CallsOne]

theorem wrapper_settled {k : Nat} {check : Bool} {f : Function} (made : decrementWrapper k 1 check = .ok f) : Settled f where
  name := by rw [wrapper_name made]; exact (release_free k).1
  calls := (wrapper_calls made).imp (fun n e => by rw [e]; decide_names) _
  tail := by
    have other : decrementOnceName ≠ f.name := by
      rw [wrapper_name made]; intro e
      have := release_wrapper k
      rw [← e] at this; revert this; decide +kernel
    cases check <;> cases made <;>
      simp_all [decrementOnceCall, checkedDecrementCalls, containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]

/-- The functions that the step for the releases makes. -/
theorem releases_form {m out : Fir.Wasm.Module} (ok : internalizeReleases m false = .ok out) : ∃ (ops : Array RuntimeOp) (df : Function) (recycle : Bool) (ws : List Function),
    decrementOnceFunction m.closureDescriptors recycle = .ok df ∧
    ops.toList.zipIdx.mapM (fun x => operationFunction x.2 x.1 recycle) = .ok ws ∧
    out.functions = (specializeCheckedDecrements m).functions.map (rewriteFunction (ops.toList.zipIdx.map fun x => (x.1, releaseName x.2))) ++
      #[releaseHeaderFunction, df] ++ ws.toArray := by
  revert out
  change Post (fun out : Fir.Wasm.Module => _) _
  unfold internalizeReleases
  simp only [Bool.false_eq_true, ite_false]
  post
  exact ⟨_, _, _, _, ‹_›, ‹_›, rfl⟩

theorem list_mapM_image {ε α β : Type} {φ : α → Except ε β} {a : List α} {b : List β} (ok : a.mapM φ = .ok b) :
    ∀ x ∈ a, ∃ y ∈ b, φ x = .ok y := by
  induction a generalizing b with
  | nil => intro x mem; cases mem
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y, hy, ok⟩ := bind_ok ok
    obtain ⟨zs, hz, ok⟩ := bind_ok ok
    cases ok
    intro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y, by simp, hy⟩
    · obtain ⟨w, at_, eq⟩ := ih hz z mem
      exact ⟨w, by simp [at_], eq⟩

theorem once_name {ds : Array (Array AbiKind)} {recycle : Bool} {df : Function} (made : decrementOnceFunction ds recycle = .ok df) :
    df.name = decrementOnceName := by
  unfold decrementOnceFunction at made
  split at made
  · cases made
  obtain ⟨_, _, made⟩ := bind_ok made
  cases made; rfl

/-- The step for the releases puts the call of a wrapper in the place of a decrement. -/
theorem releases_does {op : RuntimeOp} (one : IsDecrement op) : Does Decrements op .releases := by
  obtain ⟨check, known, rfl⟩ := one
  intro m out ok
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  obtain ⟨ops, df, recycle, ws, once, wrappers, form⟩ := releases_form ok
  generalize rs : (ops.toList.zipIdx.map fun x => (x.1, releaseName x.2)) = table at form
  refine ⟨[rewriteInstruction table (.call (.runtime (.dec 1 check known)))], ?_, fun i f at_ cells => ?_⟩
  · rw [rewriteInstruction, Instruction.mapCalls_table]
    split
    · next op' name found =>
      refine .inr ?_
      have same := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      rw [← rs] at mem
      obtain ⟨⟨op, k⟩, inside, eq⟩ := List.mem_map.mp mem
      cases eq
      cases beq_iff_eq.mp same
      obtain ⟨f, there, made⟩ := list_mapM_image wrappers _ inside
      have made : decrementWrapper k 1 check = .ok f := made
      have name := wrapper_name made
      refine ⟨f, ⟨k, check, known, rfl, made, by rw [name]⟩, ⟨⟨f, ?_, .refl f⟩, wrapper_settled made, (wrapper_calls made).imp (fun n e => ?_) _, ?_, ?_⟩, ?_⟩
      · rw [form]; exact Array.mem_append_right _ (by simpa using there)
      · exact ⟨df, by rw [form]; exact Array.mem_append_left _ (Array.mem_append_right _ (by simp)), (once_name once).trans e.symm⟩
      · rw [name]; exact release_helper k
      · cases check <;> cases made <;> simp
      · rw [Calls, CallsOne, Calls]; exact ⟨name.symm, trivial⟩
    · exact .inl rfl
  · refine ⟨rewriteFunction table (specializeCheckedDecrementFunction f), ?_, fun j l block => ?_⟩
    · have here : ((specializeCheckedDecrements m).functions.map (rewriteFunction table))[i]? = some (rewriteFunction table (specializeCheckedDecrementFunction f)) := by
        simp [specializeCheckedDecrements, at_]
      obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp here
      rw [form, Array.append_assoc, Array.getElem?_append_left lt]; exact here
    · show (List.map (rewriteInstruction table) (specializeCheckedDecrementInstructions _ f.body))[j]? = _
      rw [specialize_blocks _ _ cells.blocks, List.getElem?_map, List.getElem?_map, block]
      simp only [Option.map_some]
      rw [specializeCheckedDecrementInstructions, specializeCheckedDecrementInstructions]
      · have one : ∀ b, rewriteInstruction table (.block l b) = .block l (b.map (rewriteInstruction table)) := by
          intro b; rw [rewriteInstruction, Instruction.mapCalls]
        exact congrArg some (one _)
      all_goals simp

/-- Every step of the linker is known for the decrements. -/
theorem decrements_known (s : ResidentLinker.Step) : Known Decrements IsDecrement s := by
  intro plain op one
  by_cases own : s = .releases
  · rw [own]; exact releases_does one
  · refine .other plain ?_
    obtain ⟨check, known, rfl⟩ := one
    cases s <;> first | rfl | exact absurd rfl own

/-- `link_shape` with the code for the decrements. -/
theorem link_decrements {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧ Resolved Decrements IsDecrement out c ρ :=
  link_code (.none (by rintro _ ⟨_, _, rfl⟩; rfl)) (by rintro _ _ f _ ⟨k, _, _, _, made, _⟩; rw [wrapper_name made]; exact release_free k)
    planned (fun s _ _ => decrements_known s) ok

/-- What `Layout.falls` asks for the decrements. -/
theorem decrement_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat} (resolved : Resolved Decrements IsDecrement out c ρ)
    {op : RuntimeOp} (one : IsDecrement op) : FirTalos.Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op one with same | ⟨f, ⟨_, _, _, _, _, call⟩, _⟩
  · rw [same]; simp [FirTalos.Linker.Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]
  · rw [call]; simp [FirTalos.Linker.Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]
end FirTalos.Binary.HelperStays

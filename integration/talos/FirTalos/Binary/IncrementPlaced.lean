module

public import FirTalos.Binary.DecrementPlaced
public import FirTalos.Binary.LinkerFlow
import all Fir.Wasm.Emit.ResidentReferenceCount
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.HelperStays

/-!
# The code for an increment

The linker puts the call of a generated helper in the place of an increment. Its own step
does this, and so do the two steps for strings, which run that step first when they need it.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentReferenceCount
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code bind_ok Free Front)
open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep)
open private incrementBody persistentBody liveHeapBody alignedHeapBody equalsConst
  rewriteInstruction
  from Fir.Wasm.Emit.ResidentReferenceCount
open Fir.Wasm.Emit.ResidentReferenceCount (checkedImmediateBody heapBody Binding Binding.operation
  Binding.name Binding.function)

def IsIncrement (op : RuntimeOp) : Prop := ∃ amount check, op = .inc amount check

/-- The code calls the helper that the emitter makes for the increment. -/
def Increments : Maker := fun op p f => ∃ ordinal amount check, op = .inc amount check ∧
  incrementFunction ordinal amount check = .ok f ∧ p = [.call (.declaration f.name)]

theorem increment_silent {k amount : Nat} {check : Bool} {f : Function} (made : incrementFunction k amount check = .ok f) :
    Calls (fun _ => False) f.body := by
  cases made
  cases check <;>
    simp [checkedImmediateBody, heapBody, alignedHeapBody, liveHeapBody, persistentBody, incrementBody, equalsConst, Calls, CallsOne] <;>
    (by_cases small : amount ≤ 2147483647 <;> simp [small, Calls, CallsOne])

theorem increment_under {k amount : Nat} {check : Bool} {f : Function} (made : incrementFunction k amount check = .ok f) :
    Under "fir_inc_" f.name = true := by cases made; exact under_numbered _ _

theorem increment_free {k amount : Nat} {check : Bool} {f : Function} (made : incrementFunction k amount check = .ok f) : Free f.name :=
  Under.free (increment_under made) (by decide +kernel) (by decide +kernel) (by decide_names)

theorem increment_rooted {a : Array Function} {k amount : Nat} {check : Bool} {f : Function} (made : incrementFunction k amount check = .ok f)
    (mem : f ∈ a) : Rooted a f where
  here := ⟨f, mem, .refl f⟩
  settled := ⟨(increment_free made).1, (increment_silent made).imp (fun _ h => h.elim) _, silent_open (increment_silent made)⟩
  calls := (increment_silent made).imp (fun _ h => h.elim) _
  helper := Under.helper (increment_under made) (by decide +kernel) (by decide_names)
  real := by cases made; simp

theorem increments_puts {op : RuntimeOp} (one : IsIncrement op) (m : Fir.Wasm.Module) :
    Post (fun out => Puts Increments op m.functions out.functions) (internalizeIncrements m false) := by
  obtain ⟨amount, check, rfl⟩ := one
  unfold internalizeIncrements
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    rename_i bs made fs loop
    have loop := loop_adds (fun b => Binding.function b) (fun x a => by post; all_goals rfl) loop
    subst loop
    refine Puts.first ((Track.refl _).push _) (Puts.map (φ := rewriteInstruction _) (Rewriter.mapCalls _ _) ?_ ((Track.refl _).append _))
    rw [rewriteInstruction, Instruction.mapCalls]
    split
    · next name found =>
      obtain ⟨b, mem, same, eq⟩ := entry_of found
      have good := mapM_every (Q := fun b => Binding.operation b = .inc amount check → ∃ k, incrementFunction k amount check = .ok (Binding.function b) ∧
        Binding.name b = (Binding.function b).name) made (fun x mem => ?_) b mem same
      · obtain ⟨k, made, named⟩ := good
        refine .inr ⟨_, ⟨k, amount, check, rfl, made, by rw [← named, eq]⟩, increment_rooted made (Array.mem_append_right _ (Array.mem_map.mpr ⟨b, mem, rfl⟩)), ?_⟩
        rw [Calls, CallsOne, Calls]; exact ⟨by rw [← eq, named], trivial⟩
      · obtain ⟨op, k⟩ := x
        cases op
        all_goals
          post
          all_goals first
            | (intro e; cases e; rename_i f made'; exact ⟨k, made', by cases made'; rfl⟩)
    · exact .inl rfl

section
open Fir.Wasm.Emit.ResidentString (internalizeSelected)
theorem string_puts {op : RuntimeOp} (one : IsIncrement op) (m : Fir.Wasm.Module) (ds : Array Name) (none : (ds.all fun n => !isHelper n) = true) :
    Post (fun out => Puts Increments op m.functions out.functions) (internalizeSelected m ds false) := by
  have box : ¬ (fun o => o = op) (.unbox .uint32) := by obtain ⟨_, _, rfl⟩ := one; simp
  have unboxed := fun a => box_one (W := (· = op)) (op := .unbox .uint32) box a
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  post
  all_goals
    refine Puts.next ?_ (Track.append _ (Track.append _ (Track.map (ResidentString_rewrites none))))
    first
      | with_reducible exact (Track.refl _).puts
      | exact (Post.mapError (increments_puts one _) _ (by assumption)).next (Post.mapError (unboxed _) _ (by assumption))
      | exact Post.mapError (increments_puts one _) _ (by assumption)
      | exact (Post.mapError (unboxed _) _ (by assumption)).puts
end

theorem string_does {op : RuntimeOp} (one : IsIncrement op) : Does Increments op .stringOperations ∧ Does Increments op .stringOperationsAvailable := by
  constructor
  · refine Puts.does fun m => ?_
    unfold applyStep
    refine HelperExports.transform_post ?_
    exact string_puts one _ _ String_none
  · refine Puts.does fun m => ?_
    unfold applyStep
    refine HelperExports.transform_post ?_
    unfold ResidentString.internalizeAvailable
    post
    all_goals first | exact string_puts one _ _ (absent_filter String_available_none _) | exact (Track.refl _).puts

/-- Every step of the linker is known for the increments. -/
theorem increments_known (s : ResidentLinker.Step) : Known Increments IsIncrement s := by
  intro plain op one
  by_cases a : s = .increments
  · rw [a]
    refine Puts.does fun m => ?_
    unfold applyStep
    exact HelperExports.transform_post (increments_puts one _)
  by_cases b : s = .stringOperations
  · rw [b]; exact (string_does one).1
  by_cases c : s = .stringOperationsAvailable
  · rw [c]; exact (string_does one).2
  refine .other plain ?_
  obtain ⟨amount, check, rfl⟩ := one
  cases s <;> first | rfl | exact absurd rfl a | exact absurd rfl b | exact absurd rfl c

/-- What `Layout.falls` asks for the increments. -/
theorem increment_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat} (resolved : Resolved Increments IsIncrement out c ρ)
    {op : RuntimeOp} (one : IsIncrement op) : FirTalos.Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op one with same | ⟨f, ⟨_, _, _, _, _, call⟩, _⟩
  · rw [same]; simp [FirTalos.Linker.Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]
  · rw [call]; simp [FirTalos.Linker.Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]

/-- `link_shape` with the code for the increments and the decrements. Both speak of the same code. -/
theorem link_counts {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, FirTalos.Linker.Placed c ρ f g)) ∧
        Resolved Increments IsIncrement out c ρ ∧ Resolved Decrements IsDecrement out c ρ := by
  obtain ⟨p, s, first, front, c, ρ, shape, both⟩ := link_code (G := Increments.or Decrements) (D := fun op => IsIncrement op ∨ IsDecrement op)
    (.none (by rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> rfl))
    (by
      rintro _ _ f _ (⟨_, _, _, _, made, _⟩ | ⟨k, _, _, _, made, _⟩)
      · exact increment_free made
      · rw [wrapper_name made]; exact release_free k)
    planned (fun s _ _ => (increments_known s).or (decrements_known s)) ok
  refine ⟨p, s, first, front, c, ρ, shape, both.pick (fun _ => .inl) ?_, both.pick (fun _ => .inr) ?_⟩
  · rintro _ _ _ ⟨_, _, rfl⟩ (made | ⟨_, _, _, eq, _⟩)
    · exact made
    · cases eq
  · rintro _ _ _ ⟨_, _, rfl⟩ (⟨_, _, _, eq, _⟩ | made)
    · cases eq
    · exact made
end FirTalos.Binary.HelperStays

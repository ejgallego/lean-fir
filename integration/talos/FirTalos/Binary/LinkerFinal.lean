module

public import FirTalos.Binary.LinkerSteps
public import FirTalos.Binary.LinkerPrune
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentLinker
import all Fir.Wasm.Emit.ResidentArray

/-!
# The whole linker on the functions of a program

`linkModule` first changes the code of the program (`Front`), and then installs
the helpers and prunes. `link` adds the panic report before and after this. The
theorem `link_shape` says what happens to each function after the front part.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm.Emit
open Fir.Wasm (Function CallTarget)
open Fir.Wasm.Emit.ResidentLinker (applyStepsPlanned availableCallSiteRewrites transform)
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open private boundedRewind from Fir.Wasm.Emit.ResidentPanicReport
open FirTalos.Binary.CompiledAbi (mapM_at transform_ok mapError_ok)

/-- A linked function of the program: new code for the calls, globals at new places, more locals. -/
structure Placed (c : Code) (ρ : Nat → Nat) (f g : Function) : Prop where
  name : g.name = f.name
  params : g.params = f.params
  results : g.results = f.results
  locals : ∃ extra, slots g.locals = slots f.locals ++ extra
  body : g.body = regl ρ (subst c f.body)
  /-- Calls of this function stay. -/
  stays : c (.declaration f.name) = [.call (.declaration f.name)]

/-- The kinds that the calls of helpers give to the locals. -/
def typed (policy : ResidentLinker.Policy) (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with functions := m.functions.map (ResidentCallSite.refineFunctionLocals (availableCallSiteRewrites policy.steps m)) }

/-- The part of the linker that changes the code of the program, before the helpers come in. -/
def Front (policy : ResidentLinker.Policy) (m s : Fir.Wasm.Module) : Prop :=
  ∃ routed : Fir.Wasm.Module,
    (match policy.publicExports with
      | none => routed = m
      | some exports => CachedExport.route m exports = .ok routed) ∧
    sourceTailCalls policy.steps (if policy.steps.contains .releases then
      ResidentRelease.specializeCheckedDecrements (typed policy routed) else typed policy routed) = .ok s ∧
    Fir.Wasm.validateModule s = .ok ()

/-- If `out` has a function with the name of a function of `s`, then it has the function of `s`
with its calls replaced. The code for a call and the places of the globals are the same in all functions. -/
def Shaped (s out : Fir.Wasm.Module) : Prop :=
  ∃ (c : Code) (ρ : Nat → Nat), ∀ f ∈ s.functions, f.name ≠ ResidentAllocator.rewindName →
    c (.declaration f.name) = [.call (.declaration f.name)] ∧ ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)

mutual
theorem regl_id (p : List Ins) : regl id p = p := by
  cases p with
  | nil => rw [regl]
  | cons i p => rw [regl, reglOne_id i, regl_id p]
termination_by sizeOf p
theorem reglOne_id (i : Ins) : reglOne id i = i := by
  cases i
  case block l p => rw [reglOne, regl_id p]
  case loop l p => rw [reglOne, regl_id p]
  case ifElse p q => rw [reglOne, regl_id p, regl_id q]
  all_goals simp [reglOne]
termination_by sizeOf i
end

/-- The end of the linker: nothing, or pruning. A function that is still there is the same, with its globals at new places. -/
def Moves (x out : Fir.Wasm.Module) (ρ : Nat → Nat) : Prop :=
  ∀ f ∈ x.functions, (∃ g ∈ out.functions, g.name = f.name) → { f with body := regl ρ f.body } ∈ out.functions

theorem last_moves {x out : Fir.Wasm.Module}
    (last : x = out ∨ ∃ exports, ResidentDeadCode.pruneToExports x exports false = .ok out) : ∃ ρ, Moves x out ρ := by
  rcases last with rfl | ⟨exports, pruned⟩
  · exact ⟨id, fun f mem _ => by rw [regl_id]; exact mem⟩
  · obtain ⟨live, names, table, old, new, P⟩ := prune_shape pruned
    refine ⟨place names table old new (out.cacheGlobalKinds.size + out.globals.size), fun f mem there => ?_⟩
    have alive : live f.name = true := by
      obtain ⟨g, memG, same⟩ := there
      rw [← Array.mem_toList_iff, P.functions] at memG
      obtain ⟨h, memH, rfl⟩ := List.mem_map.mp memG
      rw [← same]; exact (List.mem_filter.mp memH).2
    rw [← Array.mem_toList_iff, P.functions]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨by simpa using mem, alive⟩)

/-- What the steps do to the functions of the program, after the end. -/
theorem shape_moves {s x out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat} (keeps : KeepsFirst s.functions.size c s.functions x.functions)
    (moves : Moves x out ρ) : ∀ f ∈ s.functions, f.name ≠ ResidentAllocator.rewindName →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧ ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g) := by
  intro f mem named
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
  obtain ⟨g, found, k⟩ := keeps i _ lt (Array.getElem?_eq_getElem lt) named
  refine ⟨k.stays, fun ⟨h, memH, same⟩ => ⟨_, moves g (Array.mem_of_getElem? found) ⟨h, memH, same.trans k.name.symm⟩, ?_⟩⟩
  exact ⟨k.name, k.params, k.results, k.locals, by dsimp only; rw [k.body], k.stays⟩

/-- The steps, then pruning if the exports are given. -/
theorem finish_shape {steps : List ResidentLinker.Step} {s x out : Fir.Wasm.Module}
    (ok : applyStepsPlanned s.functions.size steps #[] s = .ok x)
    (last : x = out ∨ ∃ exports, ResidentDeadCode.pruneToExports x exports false = .ok out) : Shaped s out := by
  obtain ⟨c, keeps⟩ := steps_keep _ _ _ _ _ ok
  obtain ⟨ρ, moves⟩ := last_moves last
  exact ⟨c, ρ, shape_moves keeps moves⟩

/-- The linker as its three parts: the front, the steps and the end. -/
theorem linkModule_runs {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    (planned : policy.validateEachStep = false) (ok : ResidentLinker.linkModule policy m = .ok out) :
    ∃ s x, Front policy m s ∧ applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x ∧
      (x = out ∨ ∃ exports, ResidentDeadCode.pruneToExports x exports false = .ok out) := by
  unfold ResidentLinker.linkModule at ok
  rw [planned] at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  have core : ∀ routed : Fir.Wasm.Module, (match policy.publicExports with
      | none => routed = m
      | some exports => CachedExport.route m exports = .ok routed) → ∀ s x : Fir.Wasm.Module,
      sourceTailCalls policy.steps (if policy.steps.contains .releases then
        ResidentRelease.specializeCheckedDecrements (typed policy routed) else typed policy routed) = .ok s →
      Fir.Wasm.validateModule s = .ok () →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x →
      (x = out ∨ ∃ exports, ResidentDeadCode.pruneToExports x exports false = .ok out) →
      ∃ s x, Front policy m s ∧ applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x ∧
        (x = out ∨ ∃ exports, ResidentDeadCode.pruneToExports x exports false = .ok out) :=
    fun routed first s x tails valid steps last => ⟨s, x, ⟨routed, first, tails, valid⟩, steps, last⟩
  split at ok
  case h_2 => cases ok
  cases pub : policy.publicExports with
  | none =>
    simp only [pub] at ok core
    obtain ⟨_, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, tails, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    next valid =>
    obtain ⟨x, steps, ok⟩ := bind_ok ok
    obtain ⟨_, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact core m rfl s _ tails valid steps (.inl rfl)
  | some exports =>
    simp only [pub] at ok core
    obtain ⟨routed, first, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, tails, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    next valid =>
    obtain ⟨x, steps, ok⟩ := bind_ok ok
    obtain ⟨y, pruned, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact core routed (mapError_ok first) s x tails valid steps (.inr ⟨exports, transform_ok pruned⟩)

theorem linkModule_shape {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    (planned : policy.validateEachStep = false) (ok : ResidentLinker.linkModule policy m = .ok out) :
    ∃ s, Front policy m s ∧ Shaped s out :=
  let ⟨s, _, front, steps, last⟩ := linkModule_runs planned ok
  ⟨s, front, finish_shape steps last⟩

theorem same_name {f g : Function} (h : (f == g) = true) : f.name = g.name := by
  cases f; cases g
  simp only [BEq.beq, Fir.Wasm.instBEqFunction.beq, Bool.and_eq_true] at h
  exact eq_of_beq h.1

/-- A name that the panic report leaves alone. -/
def Free (n : Name) : Prop :=
  n ≠ ResidentAllocator.rewindName ∧ n ≠ ResidentPanicReport.appendBoundsName ∧
    ∀ h ∈ ResidentArray.boundsFunctions, h.name ≠ n

/-- The form that reports has the name of the silent form. -/
theorem bounds_names : ∀ x ∈ ResidentArray.boundsFunctions.zip
    (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)), x.2.name = x.1.name := by
  intro x mem
  obtain ⟨i, at_⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨a, b⟩ := Array.getElem?_zip_eq_some.mp at_
  have same : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
      ResidentArray.boundsFunctions.toList.map (·.name) := by rfl
  have := congrArg (·[i]?) same
  simpa [a, b] using this

theorem installBounds_names {d : ResidentPanicReport.Descriptor} {m : Fir.Wasm.Module} {g : Function}
    (mem : g ∈ (ResidentPanicReport.installBounds d m).functions) :
    g.name = ResidentPanicReport.appendBoundsName ∨ ∃ h ∈ m.functions, h.name = g.name := by
  unfold ResidentPanicReport.installBounds at mem
  dsimp only at mem
  split at mem
  · exact .inr ⟨g, mem, rfl⟩
  · rcases Array.mem_push.mp mem with mem | rfl
    · obtain ⟨h, memH, eq⟩ := Array.mem_map.mp mem
      refine .inr ⟨h, memH, ?_⟩
      split at eq
      · next found =>
        have same := same_name (Array.find?_some (p := fun x : Function × Function => x.1 == h) found)
        subst eq
        exact same.symm.trans (bounds_names _ (Array.mem_of_find?_eq_some found)).symm
      · rw [eq]
    · exact .inl rfl

theorem installBounds_keeps (d : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module) {f : Function}
    (mem : f ∈ m.functions) (free : Free f.name) : f ∈ (ResidentPanicReport.installBounds d m).functions := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split
  · exact mem
  · refine Array.mem_push_of_mem _ (Array.mem_map.mpr ⟨f, mem, ?_⟩)
    split
    · next found =>
      have eq := same_name (Array.find?_some (p := fun x : Function × Function => x.1 == f) found)
      have := Array.mem_of_find?_eq_some found
      exact absurd eq (free.2.2 _ (Array.of_mem_zip this).1)
    · rfl

theorem reserveRange_keeps {d : ResidentPanicReport.Descriptor} {m out : Fir.Wasm.Module}
    (ok : ResidentPanicReport.reserveRange d m = .ok out) {f : Function}
    (mem : f ∈ m.functions) (free : f.name ≠ ResidentAllocator.rewindName) : f ∈ out.functions := by
  unfold ResidentPanicReport.reserveRange at ok
  peel ok
  cases ok
  exact Array.mem_map.mpr ⟨f, mem, by simp [free]⟩

theorem reserveRange_names {d : ResidentPanicReport.Descriptor} {m out : Fir.Wasm.Module}
    (ok : ResidentPanicReport.reserveRange d m = .ok out) {g : Function} (mem : g ∈ out.functions) :
    ∃ h ∈ m.functions, h.name = g.name := by
  unfold ResidentPanicReport.reserveRange at ok
  peel ok
  cases ok
  obtain ⟨h, memH, eq⟩ := Array.mem_map.mp mem
  refine ⟨h, memH, ?_⟩
  split at eq
  · subst eq; unfold boundedRewind; split <;> rfl
  · rw [eq]

theorem link_shape {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), ∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g) := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have linked : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert linked
    cases ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨s, front, c, ρ, shape⟩ := linkModule_shape (by exact planned) linked
  refine ⟨p, s, first, front, c, ρ, fun f mem free => ⟨(shape f mem free.1).1, fun ⟨g, memG, same⟩ => ?_⟩⟩
  have there : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨h, memH, eq⟩ := reserveRange_names last memG
    rcases installBounds_names memH with bad | ⟨k, memK, eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) free.2.1
    · exact ⟨k, memK, eq'.trans (eq.trans same)⟩
  obtain ⟨g, at_, placed⟩ := (shape f mem free.1).2 there
  have named : Free g.name := placed.name ▸ free
  exact ⟨g, reserveRange_keeps last (installBounds_keeps _ _ at_ named) named.1, placed⟩
end FirTalos.Linker

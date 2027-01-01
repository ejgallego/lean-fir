module

public import FirTalos.Binary.LinkerAdapt
public import FirTalos.Binary.LinkerCache
import all Fir.Wasm.Emit.ResidentDeadCode

/-! # Pruning drops functions and gives the globals new places -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm.Emit
open Fir.Wasm (Function CallTarget)
open Fir.Wasm.Emit.ResidentDeadCode (remapInstruction remapGlobalIndex remapFunction)
open FirTalos.Binary.CompiledAbi (mapM_at)

theorem mapM_eq {ε α β : Type} {φ : α → Except ε β} {ψ : α → β} : ∀ {xs : List α} {ys : List β},
    (∀ x ∈ xs, ∀ y, φ x = .ok y → y = ψ x) → xs.mapM φ = .ok ys → ys = xs.map ψ
  | [], ys, _, ok => by cases ok; rfl
  | x :: xs, ys, each, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨y, hy, ok⟩ := bind_ok ok
    obtain ⟨zs, hz, ok⟩ := bind_ok ok
    cases ok
    rw [List.map_cons, each x (by simp) y hy, mapM_eq (fun a h => each a (by simp [h])) hz]

theorem regl_map (ρ : Nat → Nat) (p : List Ins) : regl ρ p = p.map (reglOne ρ) := by
  induction p with
  | nil => simp [regl]
  | cons i p ih => rw [regl, ih, List.map_cons]

/-- The new place of a global. One that is not there any more gets the place `gone`. -/
def place (names : Array Name) (at_ : Std.HashMap Name Nat) (old new gone : Nat) (i : Nat) : Nat :=
  match remapGlobalIndex names at_ old new i with | .ok j => j | .error _ => gone

theorem remap_place {names : Array Name} {at_ : Std.HashMap Name Nat} {old new gone i j : Nat}
    (ok : remapGlobalIndex names at_ old new i = .ok j) : place names at_ old new gone i = j := by
  unfold place; rw [ok]

theorem remap_regl (names : Array Name) (at_ : Std.HashMap Name Nat) (old new gone : Nat) :
    ∀ (i j : Ins), remapInstruction names at_ old new i = .ok j → j = reglOne (place names at_ old new gone) i
  | .globalGet i k, j, ok => by
    rw [remapInstruction] at ok
    obtain ⟨a, ha, ok⟩ := bind_ok ok
    cases ok; rw [reglOne, remap_place ha]
  | .globalSet i k, j, ok => by
    rw [remapInstruction] at ok
    obtain ⟨a, ha, ok⟩ := bind_ok ok
    cases ok; rw [reglOne, remap_place ha]
  | .block l b, j, ok => by
    rw [remapInstruction] at ok
    obtain ⟨a, ha, ok⟩ := bind_ok ok
    cases ok
    rw [reglOne, regl_map, mapM_eq (fun x _ y h => remap_regl names at_ old new gone x y h) ha]
  | .loop l b, j, ok => by
    rw [remapInstruction] at ok
    obtain ⟨a, ha, ok⟩ := bind_ok ok
    cases ok
    rw [reglOne, regl_map, mapM_eq (fun x _ y h => remap_regl names at_ old new gone x y h) ha]
  | .ifElse b b', j, ok => by
    rw [remapInstruction] at ok
    obtain ⟨a, ha, ok⟩ := bind_ok ok
    obtain ⟨a', ha', ok⟩ := bind_ok ok
    cases ok
    rw [reglOne, regl_map, regl_map, mapM_eq (fun x _ y h => remap_regl names at_ old new gone x y h) ha,
      mapM_eq (fun x _ y h => remap_regl names at_ old new gone x y h) ha']
  | i, j, ok => by
    cases i
    case globalGet i k =>
      rw [remapInstruction] at ok
      obtain ⟨a, ha, ok⟩ := bind_ok ok
      cases ok; rw [reglOne, remap_place ha]
    case globalSet i k =>
      rw [remapInstruction] at ok
      obtain ⟨a, ha, ok⟩ := bind_ok ok
      cases ok; rw [reglOne, remap_place ha]
    case block l b =>
      rw [remapInstruction] at ok
      obtain ⟨a, ha, ok⟩ := bind_ok ok
      cases ok
      rw [reglOne, regl_map, mapM_eq (fun x _ y h => remap_regl names at_ old new gone x y h) ha]
    case loop l b =>
      rw [remapInstruction] at ok
      obtain ⟨a, ha, ok⟩ := bind_ok ok
      cases ok
      rw [reglOne, regl_map, mapM_eq (fun x _ y h => remap_regl names at_ old new gone x y h) ha]
    case ifElse b b' =>
      rw [remapInstruction] at ok
      obtain ⟨a, ha, ok⟩ := bind_ok ok
      obtain ⟨a', ha', ok⟩ := bind_ok ok
      cases ok
      rw [reglOne, regl_map, regl_map, mapM_eq (fun x _ y h => remap_regl names at_ old new gone x y h) ha,
        mapM_eq (fun x _ y h => remap_regl names at_ old new gone x y h) ha']
    all_goals (rw [remapInstruction] at ok <;> first | (cases ok; rw [reglOne] <;> simp) | simp)
termination_by i => sizeOf i

/-- `n` has the functions of `m` with a live name, in the same order, and their
globals at new places. -/
structure Pruned (m n : Fir.Wasm.Module) (live : Name → Bool) (ρ : Nat → Nat) : Prop where
  functions : n.functions.toList = (m.functions.toList.filter fun f => live f.name).map
    fun f => { f with body := regl ρ f.body }
  initializers : n.initializers = m.initializers.filter live
  globals : n.globals = m.globals

theorem remapFunctions {names : Array Name} {at_ : Std.HashMap Name Nat} {old new : Nat} (gone : Nat) {xs ys : List Function}
    (ok : xs.mapM (remapFunction names at_ old new) = .ok ys) :
    ys = xs.map fun f => { f with body := regl (place names at_ old new gone) f.body } := by
  refine mapM_eq (fun f _ g eq => ?_) ok
  unfold remapFunction at eq
  obtain ⟨b, hb, eq⟩ := bind_ok eq
  cases eq
  rw [regl_map]
  exact congrArg (fun b => { f with body := b }) (mapM_eq (fun x _ y h => remap_regl _ _ _ _ gone x y h) hb)

theorem prune_shape {m n : Fir.Wasm.Module} {exports : Array Name}
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok n) : ∃ live names at_ old new,
      Pruned m n live (place names at_ old new (n.cacheGlobalKinds.size + n.globals.size)) := by
  unfold ResidentDeadCode.pruneToExports ResidentDeadCode.prune at ok
  peel ok
  all_goals
    cases ok
    have := fun gone => remapFunctions gone (mapM_at (by assumption))
    simp only [Array.toList_filter] at this
    exact ⟨_, _, _, _, _, ⟨this _, rfl, rfl⟩⟩
end FirTalos.Linker

import FirTalos.Binary.OperationCode
import FirTalos.Binary.LinkerTable

/-!
# The helper that a row of the linking table calls

The linking theorem asks for the code of a runtime operation by its row in `Linker.table`. When the linker puts the call of a
helper there (`Resolved`), the row is the call of that helper, at its place in the output.
-/

set_option autoImplicit false
namespace FirTalos.Linking
open Lean Wasm
open Fir.Wasm (RuntimeOp)
open FirTalos.Binary.HelperStays (Resolved Maker Moved)
open FirTalos.Linker (Rows find_name defined_target regl reglOne instructions_cons)

/-- The place of the import of an operation belongs to that operation. -/
theorem target_operation {s : Fir.Wasm.Module} {op : RuntimeOp} {t : Fir.Wasm.CallTarget} {k : Nat}
    (target : FirTalos.callIndex? s (.runtime op) = some k) (index : FirTalos.callIndex? s t = some k) : t = .runtime op := by
  simp only [FirTalos.callIndex?, FirTalos.findImportTarget?] at target
  obtain ⟨lt, here, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp target
  cases t with
  | runtime op =>
    simp only [FirTalos.callIndex?, FirTalos.findImportTarget?] at index
    obtain ⟨_, there, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp index
    have := (beq_iff_eq.mp there).symm.trans (beq_iff_eq.mp here)
    cases this; rfl
  | declaration n =>
    rw [FirTalos.callIndex?] at index
    cases e : FirTalos.findImportTarget? s (.declaration n) with
    | none =>
      rw [e] at index
      have index : FirTalos.findFunctionTarget? s n = some k := index
      rw [FirTalos.findFunctionTarget?] at index
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp index
      omega
    | some i =>
      rw [e] at index; cases index
      rw [FirTalos.findImportTarget?] at e
      obtain ⟨_, there, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp e
      have one := beq_iff_eq.mp there
      have two := beq_iff_eq.mp here
      unfold Fir.Wasm.Import.declaration? at one
      unfold Fir.Wasm.Import.operation? at two
      split at one
      · cases one
      · next key => rw [key] at two; cases two

/-- A helper that has no locals and uses no global is in the output as it was made. -/
theorem moved_same {ρ : Nat → Nat} {f h : Fir.Wasm.Function} (moved : Moved ρ f h) (still : regl ρ f.body = f.body) (bare : f.locals = #[]) : h = f := by
  have locals : h.locals = f.locals := by
    have := moved.locals
    rw [bare] at this ⊢
    exact Array.toList_eq_nil_iff.mp (List.map_eq_nil_iff.mp this)
  obtain ⟨n₁, p₁, r₁, l₁, b₁⟩ := h
  obtain ⟨n₂, p₂, r₂, l₂, b₂⟩ := f
  obtain ⟨name, params, results, _, body⟩ := moved
  dsimp only at name params results locals body still
  rw [name, params, results, locals, body, still]

/-- `operation_hit`, and that the code of the linker for the operation is the call of this helper. -/
theorem operation_hit_calls {s out : Fir.Wasm.Module} {w : Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (r : Rows out w)
    (closed : out.imports = #[]) {G : Maker} {D : RuntimeOp → Prop} (resolved : Resolved G D out c ρ) {op : RuntimeOp} (one : D op)
    (calls : ∀ p f, G op p f → p = [.call (.declaration f.name)]) {j k : Nat} {q : Wasm.Program}
    (target : FirTalos.callIndex? s (.runtime op) = some k) (hit : (FirTalos.Linker.table s out c ρ).code j k q) :
    ∃ i f h, q = [.call i] ∧ G op [.call (.declaration f.name)] f ∧ out.functions[i]? = some h ∧ Moved ρ f h ∧
      c (.runtime op) = [.call (.declaration f.name)] := by
  obtain ⟨_, g, t, L, _, _, _, index, _, code⟩ := hit
  cases target_operation target index
  have single : ∀ t, FirTalos.instructions out g L (regl ρ [.call t]) = .ok q → ∃ i, q = [.call i] ∧ FirTalos.callIndex? out t = some i := by
    intro t code
    simp only [regl, reglOne] at code
    obtain ⟨a, as, one, none_, rfl⟩ := instructions_cons code
    rw [FirTalos.instructions] at none_; cases none_
    rw [FirTalos.instruction] at one
    split at one
    · next i there => cases one; exact ⟨i, rfl, there⟩
    · cases one
  rcases resolved _ one with same | ⟨f, made, _, there⟩
  · rw [same] at code
    obtain ⟨i, _, found⟩ := single _ code
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, closed] at found
  · have call := calls _ _ made
    rw [call] at code made
    obtain ⟨i, rfl, found⟩ := single _ code
    obtain ⟨j, lt, eq, index⟩ := defined_target found (by simp [closed])
    rw [closed] at index
    have index : i = j := by simpa using index
    subst index
    injection eq with name
    obtain ⟨h, mem, moved⟩ := there ⟨_, Array.getElem_mem lt, name.symm⟩
    obtain ⟨_, _, _, one⟩ := find_name r.valid mem
    obtain ⟨_, _, _, two⟩ := find_name r.valid (Array.getElem_mem lt)
    rw [moved.name, name, two] at one
    exact ⟨i, f, h, rfl, made, by rw [Array.getElem?_eq_getElem lt, Option.some.inj one], moved, call⟩

/-- The code in the table for an operation is the call of the helper made for it. -/
theorem operation_hit {s out : Fir.Wasm.Module} {w : Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (r : Rows out w)
    (closed : out.imports = #[]) {G : Maker} {D : RuntimeOp → Prop} (resolved : Resolved G D out c ρ) {op : RuntimeOp} (one : D op)
    (calls : ∀ p f, G op p f → p = [.call (.declaration f.name)]) {j k : Nat} {q : Wasm.Program}
    (target : FirTalos.callIndex? s (.runtime op) = some k) (hit : (FirTalos.Linker.table s out c ρ).code j k q) :
    ∃ i f h, q = [.call i] ∧ G op [.call (.declaration f.name)] f ∧ out.functions[i]? = some h ∧ Moved ρ f h :=
  let ⟨i, f, h, row, made, found, moved, _⟩ := operation_hit_calls r closed resolved one calls target hit
  ⟨i, f, h, row, made, found, moved⟩

end FirTalos.Linking

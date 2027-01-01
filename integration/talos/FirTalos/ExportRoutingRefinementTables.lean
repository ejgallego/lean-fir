module

public import FirTalos.ExportRoutingRefinementImage
public import FirTalos.HostedBackend
import all FirTalos.HostedBackend

/-!
# The adapter's executable tables

Separate the successful translations from target validation. This allows
the behavioral theorem to be used directly with checked symbolic rows,
even when only the final module has gone through Talos validation.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open FirTalos.Correctness
open private list_mapM_getElem? from FirTalos.HostedBackend

variable {m n : Fir.Wasm.Module} {pre post : Wasm.Module} {a : AdaptedModule}
  {p : Plan} {spell : Name → String} {i : Nat}

/-- Exactly the two tables consulted by the hosted instruction machine.
The validation fact refers to the symbolic input. -/
structure Tables (m : Fir.Wasm.Module) (w : Wasm.Module) : Prop where
  valid : validateModule m = .ok ()
  imports : w.imports = m.imports.toList.map importDecl
  rows : m.functions.toList.mapM (function m) = .ok w.funcs

theorem Tables.of_adapt (ok : adapt m spell = .ok a) : Tables m a.wasmModule := by
  obtain ⟨_,rows,layout⟩ := adapt_preserves_module_layout ok
  rw [layout]
  exact ⟨adapt_source_valid ok,rfl,rows⟩

theorem Tables.importCount (h : Tables m pre) : pre.imports.length = m.imports.size := by
  simp [h.imports]

private theorem mappedLength {α β ε : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases head : f x with
    | error => simp [head, bind, Except.bind] at ok
    | ok y =>
      cases tail : xs.mapM f with
      | error => simp [head, tail, bind, Except.bind] at ok
      | ok rest =>
        rw [head,tail] at ok
        cases ok
        simp [ih tail]

theorem Tables.length (h : Tables m pre) : pre.funcs.length = m.functions.size := by
  simpa using mappedLength h.rows

theorem Tables.atIndex (h : Tables m pre) (hi : i < m.functions.size) :
    ∃ f, pre.funcs[i]? = some f ∧ function m m.functions[i]! = .ok f :=
  list_mapM_getElem? h.rows (by simpa only [Array.getElem?_toList] using
    Array.getElem?_eq_some_getElem! m.functions i hi)

/-- A guard's explicit return never needs an appended validation marker,
regardless of what the adapter's flow checker returns. -/
private theorem guard_terminal (m n : Fir.Wasm.Module) (s : Slot) (alias name : Name) :
    functionTerminal n ((Row.cached s alias).symbolic m name) = [] := by
  unfold functionTerminal
  dsimp only
  split
  · split
    · simp [Row.symbolic, loadBody]
    · rfl
  · rfl

theorem guard_translation (img : Image m n p) (s : Slot) (alias name : Name)
    (valid : (Row.cached s alias).Valid m n) :
    function n ((Row.cached s alias).symbolic m name) =
      .ok (s.entry m.imports.size) := by
  have mark := (img.stable.call _ _ valid.1.mark).1
  have evaluator := valid.2
  rw [function, guard_terminal]
  simp only [Row.symbolic, loadBody, instructions, instruction, evaluator, mark,
    pure, Except.pure, bind, Except.bind]
  rfl

end FirTalos.ExportRoutingRefinement

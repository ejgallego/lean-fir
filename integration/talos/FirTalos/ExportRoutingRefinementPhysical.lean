module

public import FirTalos.ExportRoutingRefinementTables
public import FirTalos.ExportRoutingRefinementPath
public import FirTalos.ExportRoutingRefinementTransport

/-!
# Dispatch is the actual adapted definition table

A translated body is reused verbatim for a normal row or an evaluator.
For a guard, both numeric calls are resolved and the complete physical
instruction sequence is derived from symbolic translation.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open FirTalos.Correctness

variable {m n : Fir.Wasm.Module} {pre post : Wasm.Module} {a b : AdaptedModule}
  {p : Plan} {spell : Name → String} {i : Nat}

theorem Image.globalKinds (img : Image m n p) (valid : validateModule m = .ok ()) :
    m.globalKinds = n.globalKinds := by
  have globals : n.globals = m.globals := by rw [img.data]
  simp only [Fir.Wasm.Module.globalKinds, img.stable.cache valid img.initializers, globals]

theorem Image.imports (img : Image m n p) (before : Tables m pre) (after : Tables n post) :
    post.imports = pre.imports := by
  rw [before.imports, after.imports, img.stable.imports]

theorem Image.lookup (img : Image m n p)
    (before : Tables m pre) (after : Tables n post) (i : Nat) :
    post.funcs[i]? = p.lookup pre i := by
  by_cases h : i < n.functions.size
  · obtain ⟨f,row,ok⟩ := after.atIndex h
    have alignment := img.row i h
    have valid := img.valid i h
    rw [alignment] at ok
    rw [row, Plan.lookup]
    cases r : p.row i with
    | original j =>
      rw [r] at ok valid
      obtain ⟨g,atJ,translated⟩ := before.atIndex (i := j) valid
      change some f = pre.funcs[j]?
      have moved := function_transport (n := n) n.functions[i]!.name
        (by rw [img.data]) (img.globalKinds before.valid) img.stable.call translated
      rw [atJ, Except.ok.inj (ok.symm.trans moved)]
    | cached s alias =>
      rw [r] at ok valid
      rw [before.importCount]
      exact congrArg some (Except.ok.inj
        (ok.symm.trans (guard_translation img s alias _ valid)))
  · have past : n.functions.size ≤ i := Nat.le_of_not_gt h
    rw [Plan.lookup, img.past i past]
    have old : pre.funcs.length ≤ i := before.length ▸ Nat.le_trans img.stable.size past
    have new : post.funcs.length ≤ i := after.length ▸ past
    simp [List.getElem?_eq_none old, List.getElem?_eq_none new]

end FirTalos.ExportRoutingRefinement

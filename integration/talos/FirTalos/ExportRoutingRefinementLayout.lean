module

public import FirTalos.ExportRoutingRefinementExports
public import FirTalos.ExportRoutingRefinementStore
public import FirTalos.HostedAdapterCoverage

/-!
# Recovering the input to dispatch

The production compiler calls the Talos validator on the routed artifact.
Symbolic validation alone produces all translations needed on the input
side. When the adapter also succeeds there, the recovered module is exactly
its output, including the export, global, and memory sections.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport


open FirTalos.Correctness FirTalos.HostedSteps

variable {m n : Fir.Wasm.Module} {a b : AdaptedModule} {spell : Name → String}
  {p : Plan}

/-- Removing the dispatch definitions and restoring the original rows is
enough to recover the entire original physical module. -/
theorem Image.restore (img : Image m n p)
    (input : adapt m spell = .ok a) (output : adapt n spell = .ok b) :
    a.wasmModule = {b.wasmModule with funcs := a.wasmModule.funcs} := by
  have valid := adapt_source_valid input
  have exports : n.exports = m.exports := by rw [img.data]
  have names : (m.exports.toList.filterMap fun x =>
      (n.functions.findIdx? (·.name == x)).map fun i =>
        {name := spell x, funcIdx := m.imports.size + i : Wasm.Export}) =
      (m.exports.toList.filterMap fun x =>
        (m.functions.findIdx? (·.name == x)).map fun i =>
          {name := spell x, funcIdx := m.imports.size + i : Wasm.Export}) := by
    refine List.filterMap_congr rfl ?_
    intro x member
    obtain ⟨i,found⟩ := valid_export valid (Array.mem_toList_iff.mp member)
    rw [img.stable.index found,found]
  have kinds := img.stable.cache valid img.initializers
  have globals : n.globals = m.globals := by rw [img.data]
  have memory : n.memory = m.memory := by rw [img.data]
  have segments : n.dataSegments = m.dataSegments := by rw [img.data]
  obtain ⟨_,_,old⟩ := adapt_preserves_module_layout input
  obtain ⟨_,_,new⟩ := adapt_preserves_module_layout output
  rw [old,new]
  simp only [img.stable.imports,exports,names,globalDecls,kinds,globals,memory,segments]

/-- There is no second Talos validation premise. This is the actual
translation of the input rows within the preserved physical sections.
The only difference at initialization is the private function identifiers. -/
theorem Image.input (img : Image m n p) (valid : validateModule m = .ok ())
    (output : adapt n spell = .ok b) :
    ∃ pre : Wasm.Module, Tables m pre ∧
      (∀ a, adapt m spell = .ok a → a.wasmModule = pre) ∧
      ∀ (σ : Type) [Inhabited σ], b.wasmModule.initialStore (α := σ) =
        p.reserve pre.imports.length pre.initialStore := by
  obtain ⟨fs,translated⟩ := functions_of_checked valid
  have target := Tables.of_adapt output
  refine ⟨{b.wasmModule with funcs := fs},
    ⟨valid, target.imports.trans (by rw [img.stable.imports]),translated⟩,?_,?_⟩
  · intro a ok
    have eq := Except.ok.inj ((Tables.of_adapt ok).rows.symm.trans translated)
    exact (img.restore ok output).trans (by rw [eq])
  · intro σ _
    simp only [Wasm.Module.initialStore, Plan.reserve, img.length, target.length]


end FirTalos.ExportRoutingRefinement

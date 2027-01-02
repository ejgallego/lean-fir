module

public import FirTalos.Binary.RoutedRows

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean Fir.Wasm Fir.Wasm.Emit

/-- A prepared cache-set declaration comes from the corresponding operation
in the source module. -/
theorem unprepare_cacheSet {m : Fir.Wasm.Module} {name : Lean.Name} {k : AbiKind}
    (I : FirTalos.Routed.Inv m (BinaryNames.prepare m) (BinaryNames.reference m))
    (decl : name ∈ FirTalos.Renaming.defined m)
    (mem : RuntimeOp.cacheSet (Fir.Wasm.Symbol.binaryName name) k ∈
      (BinaryNames.prepare m).runtimeOperations) :
    RuntimeOp.cacheSet name k ∈ m.runtimeOperations := by
  rw [I.eq, FirTalos.Renaming.renMod_eq] at mem
  obtain ⟨op, opMem, opEq⟩ := Array.mem_map.mp mem
  have target : FirTalos.Renaming.renOp (BinaryNames.reference m) (.cacheSet name k) =
      .cacheSet (Fir.Wasm.Symbol.binaryName name) k := by
    change RuntimeOp.cacheSet (BinaryNames.reference m name) k = _
    rw [FirTalos.Renaming.reference_defined decl]
  have opEq' : FirTalos.Renaming.renOp (BinaryNames.reference m) op =
      FirTalos.Renaming.renOp (BinaryNames.reference m) (.cacheSet name k) :=
    opEq.trans target.symm
  have sameOp : op = .cacheSet name k :=
    FirTalos.Renaming.renOp_inj (ρ := BinaryNames.reference m)
      (P := fun x => x ∈ FirTalos.Renaming.externals m ++ FirTalos.Renaming.defined m)
      (fun a b ha hb eq => I.inj ha hb eq)
      (fun x hx => I.closed.operations op opMem x (by simp [hx]))
      (fun x hx => by
        have xEq : x = name := by simpa [FirTalos.Renaming.nameOf?] using hx.symm
        subst x
        exact List.mem_append_right _ decl)
      opEq'
  subst op
  exact opMem

/-- Prepared initializers retain every source initializer under its binary
name. -/
theorem prepared_init {m : Fir.Wasm.Module} {name : Lean.Name}
    (decl : name ∈ FirTalos.Renaming.defined m)
    (mem : name ∈ m.initializers) :
    Fir.Wasm.Symbol.binaryName name ∈ (BinaryNames.prepare m).initializers := by
  rw [FirTalos.Renaming.prepare_eq, FirTalos.Renaming.renMod_eq]
  apply Array.mem_map.mpr
  exact ⟨name, mem, FirTalos.Renaming.reference_defined decl⟩

end FirTalos.RoutedOps

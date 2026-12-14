import FirTalos.ConcreteSupportedExportCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Resolve the compiled destination local slot of a `.pap` let-binding to an
in-bounds Talos local index whose checked `i32` store succeeds for every
concrete `Word32` address while preserving total local-frame length. -/
theorem papResult_slot
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf module hosts)
    {decl : LCNF.LetDecl .impure} {kind : AbiKind} {locals : Wasm.Locals}
    (resultCompiled : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, kind))
    (lengths : (functionBindings sf).length = locals.params.length + locals.locals.length) :
    ∃ index,
      findFVar? (functionBindings sf) decl.fvarId = some index ∧
      (functionBindings sf)[index]?.map Prod.snd = some kind ∧
      index < locals.params.length + locals.locals.length ∧
      ∀ word : Word32,
        ∃ updated,
          locals.set? index (.i32 (UInt32.ofNat word.value)) = some updated ∧
          updated.params.length + updated.locals.length =
            locals.params.length + locals.locals.length := by
  obtain ⟨index, found, kindAt⟩ := spec.localsAligned resultCompiled
  have valid : index < locals.params.length + locals.locals.length := by
    rw [← lengths]
    exact findFVar?_lt_length found
  refine ⟨index, found, kindAt, valid, ?_⟩
  intro word
  obtain ⟨updated, updatedEq⟩ :=
    locals_set?_exists (value := .i32 (UInt32.ofNat word.value)) valid
  obtain ⟨paramsEq, localsEq⟩ := locals_lengths_of_set? updatedEq
  exact ⟨updated, updatedEq, by rw [paramsEq, localsEq]⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

import FirTalos.Adapter

/-! Return adaptation from symbolic instructions and resolved indices.
These facts apply before any particular source program is chosen. -/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets

/-- Three resolved source locals and a resolved call determine the numeric
binary-call body independently of the local ABI kinds and label context. -/
theorem binaryImportReturnInstructions
    {sourceModule : Fir.Wasm.Module} {source : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext} {left right result : FVarId}
    {callee : CallTarget} {leftIndex rightIndex resultIndex callIndex : Nat}
    (leftFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      left = some leftIndex)
    (rightFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      right = some rightIndex)
    (resultFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      result = some resultIndex)
    (callFound : FirTalos.callIndex? sourceModule callee = some callIndex) :
    FirTalos.instructions sourceModule source labels
      [.localGet left, .localGet right, .call callee, .localSet result,
        .localGet result, .ret] =
      .ok [.localGet leftIndex, .localGet rightIndex, .call callIndex,
        .localSet resultIndex, .localGet resultIndex, .ret] := by
  simp [FirTalos.instructions, FirTalos.instruction, leftFound, rightFound,
    resultFound, callFound, Bind.bind, Except.bind, pure, Except.pure]

/-- An explicit final return suppresses the adapter's extra physical marker,
regardless of the source checker's result. -/
theorem functionTerminalOfFinalReturn
    (sourceModule : Fir.Wasm.Module) (source : Fir.Wasm.Function)
    (last : source.body.getLast? = some .ret) :
    FirTalos.functionTerminal sourceModule source = [] := by
  unfold FirTalos.functionTerminal
  dsimp only
  rw [last]
  cases checkInstructions
      { module := sourceModule, function := source,
        locals := (source.params ++ source.locals).toList }
      (some []) source.body <;> simp

/-- The binary body bridge also identifies the complete production-adapted
function, retaining its mapped signature and physical locals. -/
theorem binaryImportReturnFunction
    {sourceModule : Fir.Wasm.Module} {source : Fir.Wasm.Function}
    {left right result : FVarId} {callee : CallTarget}
    {leftIndex rightIndex resultIndex callIndex : Nat}
    (body : source.body = [.localGet left, .localGet right, .call callee,
      .localSet result, .localGet result, .ret])
    (leftFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      left = some leftIndex)
    (rightFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      right = some rightIndex)
    (resultFound : FirTalos.findFVar? (source.params.toList ++ source.locals.toList)
      result = some resultIndex)
    (callFound : FirTalos.callIndex? sourceModule callee = some callIndex) :
    FirTalos.function sourceModule source = .ok {
      params := source.params.toList.map (FirTalos.abiKind ∘ Prod.snd)
      locals := source.locals.toList.map (FirTalos.abiKind ∘ Prod.snd)
      results := source.results.toList.map FirTalos.abiKind
      body := [.localGet leftIndex, .localGet rightIndex, .call callIndex,
        .localSet resultIndex, .localGet resultIndex, .ret] } := by
  have instructions := binaryImportReturnInstructions (labels := [])
    leftFound rightFound resultFound callFound
  have terminal := functionTerminalOfFinalReturn sourceModule source
    (by simp [body])
  simp only [FirTalos.function, body, instructions, terminal,
    Bind.bind, Except.bind, pure, Except.pure, List.append_nil, Function.comp_def]

end FirBlueprint.Targets

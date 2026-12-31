import Lean.Elab.Command
import Fir.Compiler.LinkCoverage.Batch1

/-! Names for private declarations of the tail call and cached export emitters. -/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

/-! ### Phase D: Helper Tail Calls, Dead-Code Pruning, Full `linkModule`, and `ResidentPanicReport.link` -/

section PhaseDAliases

namespace Internal

open Lean Elab Command in
local elab "open_priv_d " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let hidden := mkPrivateNameCore mod.getId decl.getId
  let full := if env.contains hidden then hidden else decl.getId
  unless env.contains full do
    throwError "declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.containsDirectSelfTailCall as tcContainsDirectSelf
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.instructionContainsDirectSelfTailCall as tcInstrContainsDirectSelf
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.rewriteInstructions as tcRewriteInstrs
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.rewriteInstruction as tcRewriteInstr
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.restartInstructions as tcRestartInstrs
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.parameterAssignments as tcParamAssigns
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.localInitializations as tcLocalInits
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.zeroValue as tcZeroValue
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.freshLoopLabel as tcFreshLoopLabel
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.functionBodyFallsThrough as tcBodyFallsThrough
open_priv_d Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.validatePolicy as rlValidatePolicy
open_priv_d Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.CachedExport.routeOne as ceRouteOne
open_priv_d Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.CachedExport.freshEvaluator as ceFreshEvaluator
open_priv_d Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.CachedExport.singletonResult? as ceSingletonResult?
open_priv_d Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rfb_and_rarr_ext_eval as lcRfbAndRarrExtEval

end Internal

end PhaseDAliases

end Fir.Compiler.LinkCoverageGeneral

import FirBlueprint.Targets.OriginNatHandler
import FirBlueprint.Targets.OriginIntHandler
import FirBlueprint.Targets.OriginStringReader
import FirBlueprint.Targets.OriginStringWriter
import FirBlueprint.Targets.OriginByteArray
import FirBlueprint.Targets.OriginArrayWrite
import FirBlueprint.Targets.OriginArrayRead
import FirBlueprint.Targets.OriginArrayPush
import FirBlueprint.Targets.OriginArrayPop
import FirBlueprint.Targets.OriginArraySwap
import FirBlueprint.Targets.OriginArrayInit
import FirBlueprint.Targets.OriginArrayConvert
import FirBlueprint.Targets.OriginArraySize
import FirBlueprint.Targets.OriginFixedTable
import FirBlueprint.Targets.OriginValidated

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

open private validationExternals dispatchNamedExternal? fixedWidthExternalHandlers
  from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem eitherResult {test : Prop} [Decidable test]
    {yes no : Except RuntimeFault ExternalResponse}
    {response : ExternalResponse} {goal : Prop}
    (left : yes = .ok response → goal) (right : no = .ok response → goal) :
    (if test then yes else no) = .ok response → goal := by
  split <;> assumption

/-- The actual validation allowlist preserves arbitrary live closure
properties, including through array updates and named conversions. -/
theorem validation_preserves : PreservesClosures validationExternals.call := by
  intro rule req rt response valid
  repeat refine eitherResult (natBinaryExternal_preserves _ (req := req) valid) ?_
  repeat refine eitherResult (natDecisionExternal_preserves _ (req := req) valid) ?_
  repeat refine eitherResult (stringToNatExternal_preserves _ (req := req) valid) ?_
  refine eitherResult (stringCharToNatExternal_preserves _ (req := req) valid) ?_
  repeat refine eitherResult (stringNatToNatExternal_preserves _ (req := req) valid) ?_
  refine eitherResult (stringExtractExternal_preserves (req := req) valid) ?_
  refine eitherResult (stringAppendExternal_preserves (req := req) valid) ?_
  refine eitherResult (stringPushnExternal_preserves (req := req) valid) ?_
  repeat refine eitherResult (stringBinaryUInt8External_preserves _ (req := req) valid) ?_
  refine eitherResult (recordEffectExternal_preserves (req := req) valid) ?_
  refine eitherResult (recordByteArrayExternal_preserves (req := req) valid) ?_
  refine eitherResult (byteArraySizeExternal_preserves (req := req) valid) ?_
  refine eitherResult (byteArrayGetExternal_preserves (req := req) valid) ?_
  refine eitherResult (byteArraySetExternal_preserves (req := req) valid) ?_
  refine eitherResult (arraySetExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayUSetExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayEmptyWithCapacityExternal_preserves (req := req) valid) ?_
  refine eitherResult (arraySizeExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayUSizeExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayPushExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayPopExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayReplicateExternal_preserves (req := req) valid) ?_
  refine eitherResult (arraySwapExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayMkExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayToListExternal_preserves (req := req) valid) ?_
  refine eitherResult (inhabitedUInt8External_preserves (req := req) valid) ?_
  refine eitherResult (inhabitedFloatExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayGetBangExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayGetBangBorrowedExternal_preserves (req := req) valid) ?_
  refine eitherResult (arrayUGetExternal_preserves true (req := req) valid) ?_
  refine eitherResult (arrayUGetExternal_preserves false (req := req) valid) ?_
  refine eitherResult (intOfNatExternal_preserves (req := req) valid) ?_
  refine eitherResult (intNegExternal_preserves (req := req) valid) ?_
  refine eitherResult (intToNatExternal_preserves _ (req := req) valid) ?_
  repeat refine eitherResult (intBinaryExternal_preserves _ (req := req) valid) ?_
  repeat refine eitherResult (intNatBinaryExternal_preserves _ (req := req) valid) ?_
  repeat refine eitherResult (intDecisionExternal_preserves _ (req := req) valid) ?_
  intro ok
  cases selected : dispatchNamedExternal? fixedWidthExternalHandlers req rt with
  | none => simp [selected] at ok
  | some result =>
    simp [selected] at ok
    subst result
    exact dispatchNamed_preserves _ fixedWidthTable_preserves valid selected

/-- No successful validation response introduces a new live closure payload. -/
theorem validation_noInjection : validationExternals.Implements NoClosureInjection :=
  PreservesClosures.noInjection validation_preserves

variable {context : Fir.Wasm.Context} {filter : Option (Array Name)}
  {entry : Name} {args : Array Value}
  {n : Nat} {t : MachineState} {location : Location} {cell : HeapCell}
  {fn : Name} {arity : Nat} {fixed : Array Value}

/-- Specializing the reachability result to the validation host
discharges the host condition even for runs with external calls. -/
theorem validation_closure_candidate
    (accepted : Fir.Wasm.WasmSupported context.program)
    (selection : context.closureCandidates? = filter.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (covered : PapCoverage context.program filter)
    (saturated : ∀ d, context.program.findDecl? entry = some d → d.params.size ≤ args.size)
    (path : ExecSteps validationExternals n (initialState context.program entry args) t)
    (found : findCell? t.runtime.heap location = some cell)
    (live : cell.live = true)
    (obj : cell.object = .closure fn arity fixed) :
    ∃ target, context.program.findDecl? fn = some target ∧
      arity = target.params.size ∧ fixed.size < arity ∧
      target ∈ (context.closureCandidates?.getD context.program.decls).toList := by
  exact validated_closure_candidate accepted selection covered validation_noInjection
    saturated path found live obj

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.WarmPlan
import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.UnifiedFragmentAcceptance
/-! Diagnostic for FIR-BUG-wasm-none-live-matcher-requirement.
Only the second parameter of the target changes. This probes the
hypotheses of an implication, with no assumption of well-typed LCNF. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Contracts.UnifiedFragment

run_cmd do
  for bad in [false, true] do
    let proj := decl `project #[param x PairProgram.ty, param y (if bad then u64Type else PairProgram.ty)]
      PairProgram.ty (.code (.return x))
    let prog : Fir.LeanIR.ImpureProgram := ⟨#[PairProgram.entry [], proj]⟩
    let some ks := declarationParameterKinds? prog proj | throwError "missing parameter kinds"
    let candidate := fun i =>
      (compileClosureCandidateAt c c .tobject [] #[.tobject] proj ks i).isSome
    logInfo m!"mismatched {bad}, supported {supportedProgram prog}, unified {checkUnifiedProgram prog `main}"
    logInfo m!"project at zero {candidate 0}, at one {candidate 1}"
    let args := #[Value.object (.tagged 11), .object (.tagged 23)]
    let .done obs := runProgram 8 rejectExternals prog `main args | throwError "source timed out"
    unless obs.outcome == .returned (.object (.tagged 11)) do throwError "source failed"
    logInfo "source returned 11"
    let .ok full := checkUnifiedCompilation prog | throwError "compiler rejected"
    let .ok small := lowerSupportedWithClosureTargets prog (targets prog) | throwError "filtered rejected"
    for (name, sym) in [("ordinary", full.symbolic), ("filtered", small)] do
      let .ok target := FirTalos.adapt sym | throwError "adapter failed"
      let .ok hosts := resolveHosts sym | throwError "host failed"
      let m := target.wasmModule
      let some idx := m.findExport "main" | throwError "no main"
      let start := initialStore sym m
      let some (heap, stack) :=
        NamedEntry.embedInputs? prog (PairProgram.entry []) args start.host.runtime.heap
        | throwError "encoding failed"
      let ready := replaceHeap start heap
      match Wasm.run 100 m idx ready stack hosts.env with
      | .Success [.i32 bits] st =>
        let .ok result := readTag st.host.runtime.heap (Word32.ofUInt32 bits)
          | throwError "unreadable result"
        logInfo m!"{name} returned {result}"
      | .Trap _ msg => logInfo m!"{name} trapped with {msg}"
      | _ => throwError "unexpected execution outcome"

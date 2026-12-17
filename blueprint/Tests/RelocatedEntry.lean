import FirBlueprint.Targets.SharedBoxContinuation
import FirBlueprint.Targets.PapTargetPair
import Fir.Wasm.Emit.ClosureDispatch

/-!
A preceding indirect call introduces another partial application and
candidates before the tested projection. This forces actual closure ID,
matcher import and callee relocation. Execute the nonempty continuation
and inspect the released closure and the captured box.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete
open FirBlueprint.Targets.SharedBox.Continuation
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

namespace FirBlueprint.Tests.RelocatedEntry

private def relocated (n : Nat) : Fir.LeanIR.ImpureProgram :=
  let ty := PairProgram.ty
  let earlier := decl `earlier #[param u ty, param p ty] ty (.code <|
    .let (letDecl c ty (.pap `other #[.fvar u])) <|
    .let PairProgram.applyPair (.return r))
  let extra := (Array.range n).map fun i =>
    { PairProgram.project false with name := Name.mkSimple s!"unused{i}" }
  ⟨#[earlier, { PairProgram.project false with name := `other }] ++ extra ++
    #[projectDecl, mainDecl]⟩

run_cmd do
  for n in [0, 3, 12] do
    let prog := relocated n
    unless supportedProgram prog && targets prog == #[`other, `project] &&
        Emit.ClosureDispatch.partialApplicationTargets prog == targets prog do
      throwError "unexpected selection at n={n}"
    let .ok full := lowerSupported prog | throwError "ordinary lowering failed"
    let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
      | throwError "early lowering failed"
    let .ok (late, _) := Emit.ClosureDispatch.pruneClosedProgram prog full
      | throwError "pruning failed"
    let matcher := CallTarget.runtime (.closureMatches `project 2 1)
    let callee := CallTarget.declaration `project
    let some fullId := full.closureDispatch.findIdx? (· == `project) | throwError "no full ID"
    let some earlyId := early.closureDispatch.findIdx? (· == `project) | throwError "no early ID"
    let some fm := FirTalos.callIndex? full matcher | throwError "no ordinary matcher"
    let some em := FirTalos.callIndex? early matcher | throwError "no filtered matcher"
    let some fc := FirTalos.callIndex? full callee | throwError "no ordinary callee"
    let some ec := FirTalos.callIndex? early callee | throwError "no filtered callee"
    let isPrefix := early.imports == full.imports.extract 0 early.imports.size
    logInfo m!"n={n} header {fullId}/{earlyId} matcher {fm}/{em} callee {fc}/{ec} prefix={isPrefix}"
    unless early.functions == late.functions && early.imports == late.imports &&
        full.closureDispatch == late.closureDispatch && fullId != earlyId &&
        !isPrefix && fm != em && fc != ec do
      throwError "relocation control did not discriminate at n={n}"
    for (label, sm) in [("ordinary", full), ("early", early), ("late", late)] do
      let .ok () := validateModule sm | throwError "{label} validation failed"
      let .ok target := FirTalos.adapt sm | throwError "{label} adaptation failed"
      let .ok hosts := resolveHosts sm | throwError "{label} host resolution failed"
      let m := target.wasmModule
      let some idx := m.findExport "main" | throwError "{label} missing entry"
      let box := Word32.ofUInt32 (UInt32.ofNat heapBase)
      let parent := Word32.ofUInt32 (UInt32.ofNat (heapBase + boxScalarAllocationBytes))
      for v in ([0, 42, 2147483648, 18446744073709551615] : List UInt64) do
        let args := #[Value.scalar (.uint64 v), .object (.tagged 7)]
        let .done obs := runProgram 12 rejectExternals prog `main args
          | throwError "{label} source exhausted"
        unless obs.outcome == .returned (.scalar (.uint64 v)) &&
            obs.heap == (releasedCells v).heap do throwError "{label} wrong source result"
        let init := initialStore sm m
        let .ok (heap, tag) := encodeTagged init.host.runtime.heap 7 | throwError "tag"
        let stack := [Wasm.Value.i32 tag.value.toUInt32, .i64 v, .i64 99]
        let .Success [.i64 got, .i64 99] st :=
            Wasm.run 128 m idx (replaceHeap init heap) stack hosts.env
          | throwError "{label} failed execution or stack suffix"
        let h := st.host.runtime.heap
        let .ok hdr := h.readLiveHeader box | throwError "{label} lost captured box"
        let .ok (.uint64 payload) := readBoxedScalar h .uint64 box | throwError "{label} box"
        let .error (.deadObject dead) := h.readLiveHeader parent | throwError "{label} live parent"
        let some snapshot := st.host.closureApplication? | throwError "{label} no snapshot"
        let #[.word32 captured] := snapshot.captures | throwError "{label} capture missing"
        unless got == v && payload == v && st.host.failure?.isNone &&
            hdr.refCount == 1 && dead == parent && snapshot.object == parent &&
            snapshot.function == `project && captured == box do
          throwError "{label} result, ownership, or identity mismatch at {v}"

end FirBlueprint.Tests.RelocatedEntry

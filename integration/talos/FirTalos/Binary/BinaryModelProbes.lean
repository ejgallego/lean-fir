module

public import FirTalos.Binary.BinaryModel
public import FirTalos.Binary.LinkedRuns
meta import FirTalos.Binary.BinaryModel
meta import FirTalos.Binary.LinkedRuns

/-!
# Tier 3 binary target-model probes and axiom checks

Executable and proof probes exercising:
1. Axiom hygiene (`[propext, Classical.choice, Quot.sound]` only) for all
   `BinaryModel` theorems and `TargetModel` fields.
2. Resident panic-report decoding (`readPanicReports`) on empty, single-message,
   and overflowed linear-memory buffers.
3. End-to-end compilation of a real scalar `ImpureProgram` through
   `compileBinaryArtifact` and `typedBinaryBackend`, verifying decoding,
   self-containment, and `binaryRuns` execution on a concrete `TargetInit`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.BinaryModelProbes

open Lean
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder

/-! ## 1. Axiom checks -/

#print axioms FirTalos.Binary.BinaryModel.binaryModel
#print axioms FirTalos.Binary.BinaryModel.binaryHeapRel_represents
#print axioms FirTalos.Binary.BinaryModel.binaryHeadroom_roomy
#print axioms FirTalos.Binary.BinaryModel.reportDescriptor_eq_linked
#print axioms FirTalos.Binary.BinaryModel.bytesOnly_binaryRuns
#print axioms FirTalos.Binary.BinaryModel.binary_abi
#print axioms FirTalos.Binary.BinaryModel.binary_selfContained
#print axioms FirTalos.Binary.BinaryModel.compileBinaryArtifact_invariants
#print axioms FirTalos.Binary.BinaryModel.binaryArtifact_selfContained_invariants
#print axioms FirTalos.Binary.BinaryModel.binaryModel_cut_real
#print axioms FirTalos.Binary.BinaryModel.binaryModel_validCutIsReal
#print axioms FirTalos.Binary.BinaryModel.reportDescriptor_eq_residentPlace
#print axioms FirTalos.Binary.BinaryModel.readMemoryState_residentMemoryRel
#print axioms FirTalos.Binary.BinaryModel.binary_transport_step
#print axioms FirTalos.Binary.BinaryModel.moduleRuns_eq_translated
#print axioms FirTalos.Binary.BinaryModel.binaryRuns_eq_translated
#print axioms FirTalos.Binary.BinaryModel.binaryRuns_eq_adapted
#print axioms FirTalos.Binary.BinaryModel.compileBinary_binaryRuns_eq_translated
#print axioms FirTalos.Binary.BinaryModel.moduleRuns_of_run_success
#print axioms FirTalos.Binary.BinaryModel.moduleRuns_of_run_exhausted
#print axioms FirTalos.Binary.Endless.Observer.runs_same
#print axioms FirTalos.Linking.Linked.runs

/-! ## 2. Panic-report extraction probes -/

private def sampleDesc : ResidentPanicReport.Descriptor :=
  { start := heapBase
    byteLength := align8 (ResidentPanicReport.reportHeaderBytes + floorReportBytes) }

private def writeReportMessage (mem : Wasm.Mem) (desc : ResidentPanicReport.Descriptor)
    (msg : String) (overflow : Bool) : Wasm.Mem :=
  let payload := msg.toUTF8.toList
  let recOffset := desc.start + ResidentPanicReport.reportHeaderBytes
  let mem := mem.write32 (UInt32.ofNat desc.start) (UInt32.ofNat (4 + payload.length))
  let mem := mem.write32 (UInt32.ofNat (desc.start + ResidentPanicReport.overflowOffset))
    (if overflow then 1 else 0)
  let mem := mem.write32 (UInt32.ofNat recOffset) (UInt32.ofNat payload.length)
  mem.writeBytes (recOffset + 4) payload

private def emptyReportMem : Wasm.Mem := Wasm.Mem.empty 2

private def singleReportMem : Wasm.Mem :=
  writeReportMessage emptyReportMem sampleDesc ResidentPanicReport.boundsMessage false

private def overflowReportMem : Wasm.Mem :=
  writeReportMessage emptyReportMem sampleDesc ResidentPanicReport.boundsMessage true

#guard match readPanicReports emptyReportMem sampleDesc with
  | .ok (reports, false) => reports.isEmpty
  | _ => false

#guard match readPanicReports singleReportMem sampleDesc with
  | .ok (#[.report msg], false) => msg == ResidentPanicReport.boundsMessage
  | _ => false

#guard match readPanicReports overflowReportMem sampleDesc with
  | .ok (#[.report msg], true) => msg == ResidentPanicReport.boundsMessage
  | _ => false

/-! ## 3. End-to-end compiled binary execution probe -/

private def idParam : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := ⟨`x⟩
    binderName := `x
    type := Lean.Compiler.LCNF.ImpureType.uint32
    borrow := false }

private def secondParam : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := ⟨`y⟩
    binderName := `y
    type := Lean.Compiler.LCNF.ImpureType.uint32
    borrow := false }

private def scalarIdProgram : ImpureProgram :=
  { decls := #[
      { name := `binary_probe_id
        levelParams := []
        type := Lean.Compiler.LCNF.ImpureType.uint32
        params := #[idParam]
        value := .code (.return ⟨`x⟩)
        inlineAttr? := none },
      { name := `binary_probe_second
        levelParams := []
        type := Lean.Compiler.LCNF.ImpureType.uint32
        params := #[idParam, secondParam]
        value := .code (.return ⟨`y⟩)
        inlineAttr? := none }] }

private def scalarIdInit : TargetInit :=
  { args := #[.word32 (Word32.ofUInt32 42)]
    hostAddrs := []
    state := { mem := MemoryState.initial, caches := [] }
    world := 7 }

private def scalarSecondInit : TargetInit :=
  { args := #[.word32 (Word32.ofUInt32 10), .word32 (Word32.ofUInt32 99)]
    hostAddrs := []
    state := { mem := MemoryState.initial, caches := [] }
    world := 11 }

#guard match typedBinaryBackend.compile scalarIdProgram #[`binary_probe_id, `binary_probe_second] with
  | .error _ => false
  | .ok art =>
    match typedBinaryBackend.lookupExport art `binary_probe_id,
          typedBinaryBackend.lookupExport art `binary_probe_second,
          decodeWasmModule art.bytes with
    | some (idIdx, _), some (sndIdx, _), .ok decoded =>
      let st1 := binaryInitialStore decoded (binarySlots art) scalarIdInit
      let st2 := binaryInitialStore decoded (binarySlots art) scalarSecondInit
      match Wasm.run 64 decoded idIdx st1 (binaryEntryArgs scalarIdInit) {},
            Wasm.run 64 decoded sndIdx st2 (binaryEntryArgs scalarSecondInit) {} with
      | .Success [.i32 r1] f1, .Success [.i32 r2] f2 =>
        match readPanicReports f1.mem (reportDescriptor decoded),
              readPanicReports f2.mem (reportDescriptor decoded) with
        | .ok (rep1, false), .ok (rep2, false) =>
          r1 == 42 && r2 == 99 && rep1.isEmpty && rep2.isEmpty && (binaryImports art).isEmpty
        | _, _ => false
      | _, _ => false
    | _, _, _ => false

/-! ## The source names of cache slots and closure targets

The linked module has other names for `fir_const` and `fir_second`, and it has no
operation that builds a closure. The model takes both from `BinaryArtifact.source`. The
closure tables of the linked module are those of the source in the same order, so the
numbers in the emitted code select the same entries. -/

namespace SourceNames
open Lean.Compiler.LCNF

private def param (n : Name) (borrow : Bool := false) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := ImpureType.tobject, borrow }

private def bind (n : Name) (type : Expr) (value : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type, value }

private def decl (name : Name) (type : Expr) (params : Array (Param .impure)) (code : Code .impure) : Decl .impure :=
  { name, levelParams := [], type, params, value := .code code, inlineAttr? := none }

private def program : ImpureProgram := { decls := #[
  decl `fir_const ImpureType.object #[] (.let (bind `s ImpureType.object (.lit (.str "x"))) (.return ⟨`s⟩)),
  decl `fir_second ImpureType.tobject #[param `x, param `y] (.dec ⟨`x⟩ 1 true false none (.return ⟨`y⟩)),
  decl `readConst ImpureType.object #[param `p true]
    (.let (bind `y ImpureType.object (.fap `fir_const #[])) (.return ⟨`y⟩)),
  decl `makeClosure ImpureType.object #[param `p]
    (.let (bind `y ImpureType.object (.pap `fir_second #[.fvar ⟨`p⟩])) (.return ⟨`y⟩))] }

#guard match compileBinaryArtifact program #[`readConst, `makeClosure] with
  | .error _ => false
  | .ok art =>
    binarySlots art == [`fir_const] && (binaryClosures art).map Prod.fst == [`fir_second] &&
      art.linked.closureDispatch == art.source.closureDispatch.map Symbol.binaryName &&
      art.linked.closureDescriptors == art.source.closureDescriptors &&
      art.linked.initializers == art.source.initializers.map Symbol.binaryName

end SourceNames

end FirTalos.Binary.BinaryModelProbes

import FirTalos.Binary.BinaryScalarContract
import Fir.LeanIR.InterpreterExamples

/-!
# A concrete program for the scalar contract

An example for `FirTalos.Binary.BinaryScalarContract`, in its own file because it
evaluates a whole program and nothing else depends on it.
-/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

namespace FirTalos.Binary.BinaryScalarContract

open Lean Lean.Compiler
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedSteps
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode
  FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryModel
  FirTalos.Binary.BinaryPureBridge FirTalos.Binary.CompilerImports
  FirTalos.Binary.LowerStorage FirTalos.Binary.MainTheorem
  FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract FirTalos.Linker

/-! ## 5. Concrete executable `.wasm` witness and axiom checks -/

section Witness

open Fir.LeanIR.InterpreterExamples

private def chooseDecl : Spec.Decl :=
  decl `choose #[param c u8Type, param x u64Type, param y u64Type] u64Type
    (.code (.cases (.mk ``Bool u64Type c #[
      .ctorAlt falseInfo (.return x), .default (.return y)])))

private def identityDecl : Spec.Decl :=
  decl `identity #[param z u64Type] u64Type (.code (.return z))

private def constChainDecl : Spec.Decl :=
  decl `constChain #[param z u64Type] u64Type
    (.code (.let (letDecl x u64Type (.lit (.uint64 42))) (.return x)))

private def answerDecl : Spec.Decl :=
  decl `answer #[] u64Type
    (.code (.let (letDecl x u64Type (.lit (.uint64 7))) (.return x)))

/-- Concrete multi-declaration `PureLowered` program mixing a `UInt8` `cases`
branch (`choose`), a direct return (`identity`), and a scalar literal chain
(`constChain`). Nullary constants like `answerDecl` now receive a cache slot
and are covered by the general cached-constant binary contract. -/
def witnessProgram : ImpureProgram :=
  { decls := #[chooseDecl, identityDecl, constChainDecl] }

def witnessModule : Spec.Module :=
  Spec.Module.ofProgram witnessProgram fun _ => {}

def witnessEntries : Array Name := #[`choose, `identity, `constChain]

theorem witnessProgram_scalarCase : ScalarCaseProgram witnessProgram := by
  intro d mem
  simp only [witnessProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .branch rfl rfl rfl rfl rfl rfl rfl
  · exact .chain rfl (.done z)
  · exact .chain rfl (.bind rfl (by rintro ⟨_, h⟩; cases h) (.done x))

/-- Standalone cached nullary scalar constant witness program (`binarySlots art = [`answer]`). -/
def answerProgram : ImpureProgram :=
  { decls := #[answerDecl] }

def answerModule : Spec.Module :=
  Spec.Module.ofProgram answerProgram fun _ => { initClass := .closedLazy }

theorem answerProgram_scalarCase : ScalarCaseProgram answerProgram := by
  intro d mem
  simp only [answerProgram, List.mem_toArray, List.mem_singleton] at mem
  subst mem
  exact .chain rfl (.bind rfl (by rintro ⟨_, h⟩; cases h) (.done x))

theorem witness_answer_accepted : Accepted answerModule `answer := by
  refine .of_tier1 ?_ (Fir.Compiler.Unrefined.unrefined_of_program (by decide_cbv))
  unfold Spec.checkTier1Ownership Spec.checkWith
  have hMod : Spec.checkModule .bits32 answerModule = true := by cbv
  rw [hMod]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hCert : (Spec.RC.certify true .bits32 answerModule `answer).isOk = true := by decide +kernel
  cases hC : Spec.RC.certify true .bits32 answerModule `answer with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at hCert

private theorem witnessModule_check : Spec.checkModule .bits32 witnessModule = true := by
  cbv

private theorem witness_accepted_aux (entry : Name)
    (h : (Spec.RC.certify true .bits32 witnessModule entry).isOk = true) :
    Accepted witnessModule entry := by
  refine .of_tier1 ?_ (Fir.Compiler.Unrefined.unrefined_of_program (by decide_cbv))
  unfold Spec.checkTier1Ownership Spec.checkWith
  rw [witnessModule_check]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hC : Spec.RC.certify true .bits32 witnessModule entry with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at h

theorem witness_choose_accepted : Accepted witnessModule `choose :=
  witness_accepted_aux _ (by decide +kernel)

theorem witness_identity_accepted : Accepted witnessModule `identity :=
  witness_accepted_aux _ (by decide +kernel)

theorem witness_constChain_accepted : Accepted witnessModule `constChain :=
  witness_accepted_aux _ (by decide +kernel)

#guard (Spec.checkTier1Ownership .bits32 witnessModule `choose).isOk
#guard (Spec.checkTier1Ownership .bits32 witnessModule `identity).isOk
#guard (Spec.checkTier1Ownership .bits32 witnessModule `constChain).isOk

/-- Concrete Tier 3 `MeetsContract binaryModel` theorem for `choose` on real
compiled `.wasm` bytes from `typedBinaryBackend`. -/
theorem witness_choose_meetsContract
    (art : CompiledArtifact typedBinaryBackend witnessModule.program witnessEntries `choose)
    (src : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible witnessModule src)
    (tgt : TargetOracle) :
    MeetsContract binaryModel art src tgt :=
  ScalarCaseProgram.binary_meetsContract witnessProgram_scalarCase art witness_choose_accepted
    admissible (decl := witnessProgram.decls[0]) (t := .uint64) rfl rfl rfl tgt

/-- Concrete Tier 3 `MeetsContract binaryModel` theorem for `constChain`. -/
theorem witness_constChain_meetsContract
    (art : CompiledArtifact typedBinaryBackend witnessModule.program witnessEntries `constChain)
    (src : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible witnessModule src)
    (tgt : TargetOracle) :
    MeetsContract binaryModel art src tgt :=
  ScalarCaseProgram.binary_meetsContract witnessProgram_scalarCase art witness_constChain_accepted
    admissible (decl := witnessProgram.decls[2]) (t := .uint64) rfl rfl rfl tgt

/-- Concrete Tier 3 `MeetsContract binaryModel` theorem for `identity`. -/
theorem witness_identity_meetsContract
    (art : CompiledArtifact typedBinaryBackend witnessModule.program witnessEntries `identity)
    (src : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible witnessModule src)
    (tgt : TargetOracle) :
    MeetsContract binaryModel art src tgt :=
  ScalarCaseProgram.binary_meetsContract witnessProgram_scalarCase art witness_identity_accepted
    admissible (decl := witnessProgram.decls[1]) (t := .uint64) rfl rfl rfl tgt

/-- Concrete non-vacuous Tier 3 `MeetsContract binaryModel` theorem for the
cached nullary constant `answer` (`{ decls := #[answerDecl] }`, `binarySlots art = [`answer]`). -/
theorem witness_answer_meetsContract
    (art : CompiledArtifact typedBinaryBackend answerModule.program #[`answer] `answer)
    (src : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible answerModule src)
    (tgt : TargetOracle) :
    MeetsContract binaryModel art src tgt :=
  ScalarCaseProgram.binary_meetsContract_nullary answerProgram_scalarCase art
    witness_answer_accepted admissible (decl := answerProgram.decls[0]) (t := .uint64)
    rfl rfl rfl tgt

-- Executable end-to-end check: production `typedBinaryBackend.compile`
-- succeeds on `witnessProgram`, produces `.wasm` bytes within `maxBinaryBytes`,
-- decodes cleanly, is self-contained (`binaryImports = []`), and agrees with
-- source execution across all 256 `UInt8` inputs for `choose`, plus `identity`
-- and `constChain`.
#guard match typedBinaryBackend.compile witnessProgram witnessEntries with
  | .error _ => false
  | .ok art =>
    art.bytes.size ≤ maxBinaryBytes &&
    (binaryImports art).isEmpty &&
    (binarySlots art).isEmpty &&
    match typedBinaryBackend.lookupExport art `choose,
          typedBinaryBackend.lookupExport art `identity,
          typedBinaryBackend.lookupExport art `constChain,
          decodeWasmModule art.bytes with
    | some (chooseIdx, _), some (idIdx, _), some (chainIdx, _), .ok decoded =>
      let chooseOk := (List.range 256).all fun n =>
        let u := n.toUInt8
        let expected : UInt64 := if n == 0 then 37 else 91
        let init : TargetInit := {
          args := #[.word32 (Word32.ofUInt8 u), .word64 37, .word64 91]
          hostAddrs := []
          state := { mem := MemoryState.initial, caches := [] }
          world := 0 }
        let st := binaryInitialStore decoded (binarySlots art) init
        match Wasm.run 64 decoded chooseIdx st (binaryEntryArgs init) {} with
        | .Success [.i64 r] f =>
          match readPanicReports f.mem (reportDescriptor decoded) with
          | .ok (reps, false) => r == expected && reps.isEmpty
          | _ => false
        | _ => false
      let idInit : TargetInit := {
        args := #[.word64 12345]
        hostAddrs := []
        state := { mem := MemoryState.initial, caches := [] }
        world := 0 }
      let chainInit := idInit
      let idOk := match Wasm.run 64 decoded idIdx (binaryInitialStore decoded (binarySlots art) idInit)
          (binaryEntryArgs idInit) {} with
        | .Success [.i64 r] _ => r == 12345
        | _ => false
      let chainOk := match Wasm.run 64 decoded chainIdx (binaryInitialStore decoded (binarySlots art) chainInit)
          (binaryEntryArgs chainInit) {} with
        | .Success [.i64 r] _ => r == 42
        | _ => false
      chooseOk && idOk && chainOk
    | _, _, _, _ => false

-- Nullary constant `answerDecl` now receives a cache slot in the compiled binary.
#guard match typedBinaryBackend.compile { decls := #[answerDecl] } #[`answer] with
  | .error _ => false
  | .ok art =>
    art.bytes.size ≤ maxBinaryBytes &&
    (binaryImports art).isEmpty &&
    binarySlots art == [`answer] &&
    match typedBinaryBackend.lookupExport art `answer, decodeWasmModule art.bytes with
    | some (ansIdx, _), .ok decoded =>
      let ansInit : TargetInit := {
        args := #[]
        hostAddrs := []
        state := { mem := MemoryState.initial, caches := [] }
        world := 0 }
      match Wasm.run 128 decoded ansIdx (binaryInitialStore decoded (binarySlots art) ansInit)
          (binaryEntryArgs ansInit) {} with
      | .Success [.i64 r] _ => r == 7
      | _ => false
    | _, _ => false

end Witness

#print axioms FirTalos.Binary.BinaryScalarContract.witnessProgram_scalarCase
#print axioms FirTalos.Binary.BinaryScalarContract.witness_choose_accepted
#print axioms FirTalos.Binary.BinaryScalarContract.witness_identity_accepted
#print axioms FirTalos.Binary.BinaryScalarContract.witness_constChain_accepted
#print axioms FirTalos.Binary.BinaryScalarContract.witness_choose_meetsContract
#print axioms FirTalos.Binary.BinaryScalarContract.witness_constChain_meetsContract
#print axioms FirTalos.Binary.BinaryScalarContract.witness_identity_meetsContract
#print axioms FirTalos.Binary.BinaryScalarContract.answerProgram_scalarCase
#print axioms FirTalos.Binary.BinaryScalarContract.witness_answer_accepted
#print axioms FirTalos.Binary.BinaryScalarContract.witness_answer_meetsContract

end FirTalos.Binary.BinaryScalarContract

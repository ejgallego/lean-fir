module

public import FirTalos.Binary.DecideLocals
public import FirTalos.ResidentArrayReads
public import FirTalos.Binary.ReleaseInstalled
import all Fir.Wasm.Emit.ResidentArray

/-!
# Checked and trusted resident array size

Transport both helper bodies across local-kind adaptation. The trusted
implementation only needs a readable header. A caller that requires an
array must justify its kind separately.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Fir.Wasm
open Fir.Wasm.Emit (ResidentArray.sizeFunction)
open FirTalos.Binary.HelperStays (Same)

/-- A local-kind-only linker adaptation of `Array.size` has the same adapted
binary function. Its return terminator is preserved because `Same` keeps the
body and the source helper ends in `.ret`. -/
theorem arraySize_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same ResidentArray.sizeFunction actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm ResidentArray.sizeFunction = .ok tf := by
  have last : ResidentArray.sizeFunction.body.getLast? = some .ret := by
    change FirTalos.ResidentArrayReads.sizer.body.getLast? = some .ret
    rw [FirTalos.ResidentArrayReads.size_shape]
    simp
  have transport := function_same (m := sm) same last
  rw [transport] at adapted
  exact adapted

end FirTalos.Linking

namespace FirTalos.ResidentArrayReads

open Lean (FVarId)
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete
open Fir.Wasm.Emit (ResidentArray.usizeFunction)
open Fir.Wasm.Emit.ResidentArray (sizeFunctionFor)
open private erasedParam arrayParam sizeLocal rawLocal savedScratchLocal taggedResultLocal
  from Fir.Wasm.Emit.ResidentArray
open Fir.Wasm.Emit.ResidentArray (InputValidation.trusted)

variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
  {st : Wasm.Store host}

/-- The `Array.size` body installed by the trusted closed-application family. -/
def trustedSizer : Function := sizeFunctionFor InputValidation.trusted

def trustedSizeProgram : Wasm.Program :=
  ResidentArray.loadArraySizeProgram 1 2 ++
    ([.localGet 2, .localGet 2, .add, .const 1, .add] ++
      ResidentNat.retypeRawObjectResultProgram 3 4 5)

theorem trusted_size_shape : trustedSizer.body =
    ResidentArray.loadArraySizeSourceProgram trustedSizer.params[1]!.1 trustedSizer.locals[0]!.1 ++
      [.localGet trustedSizer.locals[0]!.1, .localGet trustedSizer.locals[0]!.1, .i32Add,
        .i32Const .uint32 1, .i32Add, .localSet trustedSizer.locals[1]!.1,
        .i32Const .uint32 0, .i32Load .uint32 0, .localSet trustedSizer.locals[2]!.1,
        .i32Const .uint32 0, .localGet trustedSizer.locals[1]!.1, .i32Store .uint32 0,
        .i32Const .uint32 0, .i32Load .tagged 0, .localSet trustedSizer.locals[3]!.1,
        .i32Const .uint32 0, .localGet trustedSizer.locals[2]!.1, .i32Store .uint32 0,
        .localGet trustedSizer.locals[3]!.1, .ret] := by
  rfl

set_option maxRecDepth 2000 in
theorem trusted_size_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm trustedSizer = .ok tf) :
    tf.body = trustedSizeProgram ++ FirTalos.functionTerminal sm trustedSizer := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have array : FirTalos.findFVar? (trustedSizer.params.toList ++
      trustedSizer.locals.toList) trustedSizer.params[1]!.1 = some 1 := by
    simp [trustedSizer, sizeFunctionFor, FirTalos.findFVar?, erasedParam, arrayParam, sizeLocal,
      rawLocal, savedScratchLocal, taggedResultLocal]
  have size : FirTalos.findFVar? (trustedSizer.params.toList ++
      trustedSizer.locals.toList) trustedSizer.locals[0]!.1 = some 2 := by
    simp [trustedSizer, sizeFunctionFor, FirTalos.findFVar?, erasedParam, arrayParam, sizeLocal,
      rawLocal, savedScratchLocal, taggedResultLocal]
  have raw : FirTalos.findFVar? (trustedSizer.params.toList ++
      trustedSizer.locals.toList) trustedSizer.locals[1]!.1 = some 3 := by
    simp [trustedSizer, sizeFunctionFor, FirTalos.findFVar?, erasedParam, arrayParam, sizeLocal,
      rawLocal, savedScratchLocal, taggedResultLocal]
  have saved : FirTalos.findFVar? (trustedSizer.params.toList ++
      trustedSizer.locals.toList) trustedSizer.locals[2]!.1 = some 4 := by
    simp [trustedSizer, sizeFunctionFor, FirTalos.findFVar?, erasedParam, arrayParam, sizeLocal,
      rawLocal, savedScratchLocal, taggedResultLocal]
  have result : FirTalos.findFVar? (trustedSizer.params.toList ++
      trustedSizer.locals.toList) trustedSizer.locals[3]!.1 = some 5 := by
    simp [trustedSizer, sizeFunctionFor, FirTalos.findFVar?, erasedParam, arrayParam, sizeLocal,
      rawLocal, savedScratchLocal, taggedResultLocal]
  rw [trusted_size_shape]
  simp [trustedSizeProgram, ResidentArray.loadArraySizeSourceProgram,
    ResidentArray.loadArraySizeProgram, ResidentNat.retypeRawObjectResultProgram,
    FirTalos.instructions, FirTalos.instruction, array, size, raw, saved, result,
    Bind.bind, Except.bind, pure, Except.pure]

/-- This code reads the length field for *any* readable header. -/
theorem trusted_size_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {hdr : Header} {a : UInt32} {erased : Wasm.Value} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm trustedSizer = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (at_ : HeaderAt st.mem a hdr) :
    Wasm.TerminatesWith env module idx st (.i32 a :: erased :: tail)
      (fun final values => final = st ∧ values = .i32 (hdr.aux1 + hdr.aux1 + 1) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [trusted_size_adapted adapted]
  have params : tf.params.length = 2 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  have pages : 0 < st.mem.pages := by
    apply Nat.pos_of_ne_zero
    intro zero
    have bound := at_.bound
    rw [zero, Nat.zero_mul] at bound
    have : headerBytes = 32 := rfl
    omega
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold trustedSizeProgram
  refine wp_field (i := 5) (locals := ⟨[erased, .i32 a], [.i32 0, .i32 0, .i32 0, .i32 0], []⟩)
    (vs := []) at_ rfl rfl ?_
  have room : ¬ st.mem.pages * 65536 < 4 := by omega
  simp [ResidentNat.retypeRawObjectResultProgram, Wasm.Locals.set?, room,
    ResidentMemoryRel.read32_write32_self, ResidentMemoryRel.write32_restore,
    FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results,
    UInt32.add_comm]

end FirTalos.ResidentArrayReads

namespace FirTalos.Linking

open Fir.Wasm
open Fir.Wasm.Emit (ResidentArray.sizeFunction)
open FirTalos.Binary.HelperStays (Same)
open FirTalos.ResidentArrayReads (trustedSizer)

/-- The trusted `Array.size` function also ends in return. -/
theorem trustedSize_lastRet : trustedSizer.body.getLast? = some .ret := by
  rw [FirTalos.ResidentArrayReads.trusted_size_shape]
  simp

/-- A local-kind-only adaptation of the trusted `Array.size` helper transports
its adapted Wasm function back to the emitted trusted source helper. -/
theorem trustedSize_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same trustedSizer actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm trustedSizer = .ok tf := by
  have transport := function_same (m := sm) same trustedSize_lastRet
  rw [transport] at adapted
  exact adapted

end FirTalos.Linking

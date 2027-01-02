module

public import Fir.LeanIR.CoreBodiesStrings
public import FirTalos.Binary.DecideTail
public import Batteries.Tactic.OpenPrivate
public import FirTalos.ResidentArrayReads
public import FirTalos.ResidentArrayOwned
public import FirTalos.ResidentArrayBang
public import FirTalos.Binary.ExternalArrayCode
public import FirTalos.Binary.ExternalArrayHeader
public import FirTalos.Binary.ExternalArrayReply
public import FirTalos.Binary.ExternalArraySize
public import FirTalos.Binary.HostedIncrement
public import FirTalos.Binary.IncrementInstalled
public import FirTalos.Binary.LinkerStringRead
public import FirTalos.Binary.LinkerNatArith
public import FirTalos.Binary.RuntimeHeadroomStore
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentByteArray
import all Fir.Wasm.Emit.ResidentCallSite
import all Fir.Wasm.Emit.ResidentString
import all FirTalos.Binary.ExternalArrayHeader
import all FirTalos.Binary.LinkerNatArith
import all FirTalos.Binary.LinkerStringRead
import all FirTalos.HostedCacheABI

/-!
# Resident `Array` read externals — linker refinement, placement, and helper shipping

Self-contained helper refinement, `ExternalSlots.Installs` / `ResidentLinker` shipping,
and frame/memory-bound lemmas for the resident `Array` read externals emitted by
`Fir.Wasm.Emit.ResidentArray` against `Fir.Compiler.Primitives.arrayHost`:

1. **Zero-dependency pure-read trusted helpers (plug directly into `ScalarHelperOperation`
   and `ExternalSlots.Installs`):**
   - `Array.usize` (`usizeFunctionFor .trusted` / `.checked`)
   - `Array.ugetBorrowed` (`ugetBorrowedFunctionFor .trusted .trusted` / `.checked .checked`)
   - `Array.getInternalBorrowed` (`getBorrowedFunctionFor .trusted .trusted`)
   (and `Array.size` alongside them in the unified `ArrayReadPureDecl` / `ArrayPureHelper` family).
2. **Owned-read trusted helpers (single callee `ResidentReferenceCount.incrementOnceName`,
   plug into `RetainingHelperOperation` over `RetainingStore`, instantiated for BOTH
   `HostedStoreRel` and `RoomStore`):**
   - `Array.uget` (`ugetFunctionFor .trusted .trusted` / `.checked .checked`)
   - `Array.getInternal` (`getFunctionFor .trusted .trusted`)
3. **Bounds-checking helpers (`Array.get!InternalBorrowed`, `Array.get!Internal`):**
   - Local-kind adaptation transport (`bang_adapted_of_same`) over `ResidentArrayBang.bang_runs`.

All 5 core read operations (`usize`, `ugetBorrowed`, `getInternalBorrowed`, `uget`,
`getInternal`) never allocate (`t.heapCursor = s.heapCursor`), never exhaust
(`arrayHost_not_exhausted`), and produce no observable events (`obs = none`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.LinkerArrayRead

open Lean Wasm Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps
open FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.ResidentArrayReads FirTalos.ResidentArrayOwned FirTalos.ResidentArrayBang
open FirTalos.ResidentIncrement
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.ExternalSlots FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Binary.LinkerStringRead (ReadHelperInvariants)
open Fir.Wasm.Emit.ResidentReferenceCount (incrementOnceName)

open Fir.Wasm.Emit.ResidentArray (usizeFunctionFor ugetBorrowedFunctionFor getBorrowedFunctionFor
  ugetFunctionFor getFunctionFor sizeFunctionFor)
open Fir.Wasm.Emit.ResidentArray (ProofIndexValidation.trusted)
open Fir.Wasm.Emit.ResidentArray (functionsFor InputValidation.trusted)

open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep)
open private externalImport_resultKinds from FirTalos.HostedCacheABI

/-! ## Section 1: Checked & trusted helper code, adaptation, and Wasm execution -/

/-- Trusted `Array.usize` helper installed by `.arraysTrustedAvailable`. -/
def trustedUsizer : Fir.Wasm.Function := usizeFunctionFor InputValidation.trusted

/-- Trusted `Array.ugetBorrowed` helper installed by `.arraysTrustedAvailable`. -/
def trustedUgetBorrowed : Fir.Wasm.Function :=
  ugetBorrowedFunctionFor InputValidation.trusted ProofIndexValidation.trusted

/-- Trusted `Array.getInternalBorrowed` helper installed by `.arraysTrustedAvailable`. -/
def trustedGetBorrowed : Fir.Wasm.Function :=
  getBorrowedFunctionFor InputValidation.trusted ProofIndexValidation.trusted

/-- Trusted `Array.uget` (owned) helper installed by `.arraysTrustedAvailable`. -/
def trustedUgetOwned : Fir.Wasm.Function :=
  ugetFunctionFor InputValidation.trusted ProofIndexValidation.trusted

/-- Trusted `Array.getInternal` (owned) helper installed by `.arraysTrustedAvailable`. -/
def trustedGetOwned : Fir.Wasm.Function :=
  getFunctionFor InputValidation.trusted ProofIndexValidation.trusted

/-! ### 1A. `Array.usize` (checked & trusted) -/

theorem usize_lastRet : ResidentArray.usizeFunction.body.getLast? = some .ret := by
  rw [FirTalos.ResidentArrayReads.usize_shape]; simp

theorem arrayUsize_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same ResidentArray.usizeFunction actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm ResidentArray.usizeFunction = .ok tf := by
  rw [function_same (m := sm) same usize_lastRet] at adapted; exact adapted

def trustedUsizeProgram : Wasm.Program :=
  ResidentArray.loadArraySizeProgram 1 2 ++
    ([.localGet 2] ++ ResidentPrimitives.unsignedI32RoundTrip ++ [.ret])

theorem trustedUsize_shape : trustedUsizer.body =
    ResidentArray.loadArraySizeSourceProgram trustedUsizer.params[1]!.1 trustedUsizer.locals[0]!.1 ++
      [.localGet trustedUsizer.locals[0]!.1, .i64ExtendI32U .uint64, .i32WrapI64 .usize, .ret] := by rfl

theorem trustedUsize_lastRet : trustedUsizer.body.getLast? = some .ret := by
  rw [trustedUsize_shape]; simp

theorem trustedUsize_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same trustedUsizer actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm trustedUsizer = .ok tf := by
  rw [function_same (m := sm) same trustedUsize_lastRet] at adapted; exact adapted

theorem trustedUsize_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm trustedUsizer = .ok tf) :
    tf.body = trustedUsizeProgram ++ FirTalos.functionTerminal sm trustedUsizer := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have p1 : FirTalos.findFVar? (trustedUsizer.params.toList ++ trustedUsizer.locals.toList)
      trustedUsizer.params[1]!.1 = some 1 := by decide_locals
  have l0 : FirTalos.findFVar? (trustedUsizer.params.toList ++ trustedUsizer.locals.toList)
      trustedUsizer.locals[0]!.1 = some 2 := by decide_locals
  rw [trustedUsize_shape]
  simp [trustedUsizeProgram, ResidentArray.loadArraySizeSourceProgram,
    ResidentArray.loadArraySizeProgram, ResidentPrimitives.unsignedI32RoundTrip,
    FirTalos.instructions, FirTalos.instruction, p1, l0, Bind.bind, Except.bind, pure, Except.pure]

theorem trustedUsize_runs {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {hdr : Header} {a : UInt32} {erased : Wasm.Value} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm trustedUsizer = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (at_ : HeaderAt st.mem a hdr) :
    Wasm.TerminatesWith env module idx st (.i32 a :: erased :: tail)
      (fun final values => final = st ∧ values = .i32 hdr.aux1 :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [trustedUsize_adapted adapted]
  have params : tf.params.length = 2 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold trustedUsizeProgram
  refine wp_field (i := 5) (locals := ⟨[erased, .i32 a], [.i32 0], []⟩) (vs := []) at_ rfl rfl ?_
  simp [ResidentPrimitives.unsignedI32RoundTrip, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, params, results]

/-! ### 1B. `Array.ugetBorrowed` (checked & trusted) -/

theorem ugetBorrowed_lastRet : borrowed.body.getLast? = some .ret := by rfl

theorem ugetBorrowed_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same borrowed actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm borrowed = .ok tf := by
  rw [function_same (m := sm) same ugetBorrowed_lastRet] at adapted; exact adapted

def trustedUgetBorrowedProgram : Wasm.Program :=
  ([.localGet 2] ++ ResidentPrimitives.unsignedI32RoundTrip ++ [.localSet 5]) ++
    (ResidentArray.elementAddressProgram 1 5 7 ++ [.localGet 7, .load32 0, .ret])

theorem trustedUgetBorrowed_shape : trustedUgetBorrowed.body =
    [.localGet trustedUgetBorrowed.params[2]!.1, .i64ExtendI32U .uint64, .i32WrapI64 .uint32,
      .localSet trustedUgetBorrowed.locals[1]!.1] ++
      (ResidentArray.elementAddressSourceProgram trustedUgetBorrowed.params[1]!.1
        trustedUgetBorrowed.locals[1]!.1 trustedUgetBorrowed.locals[3]!.1 ++
      [.localGet trustedUgetBorrowed.locals[3]!.1, .i32Load .tobject 0, .ret]) := by rfl

theorem trustedUgetBorrowed_lastRet : trustedUgetBorrowed.body.getLast? = some .ret := by rfl

theorem trustedUgetBorrowed_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same trustedUgetBorrowed actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm trustedUgetBorrowed = .ok tf := by
  rw [function_same (m := sm) same trustedUgetBorrowed_lastRet] at adapted; exact adapted

theorem trustedUgetBorrowed_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm trustedUgetBorrowed = .ok tf) :
    tf.body = trustedUgetBorrowedProgram ++ FirTalos.functionTerminal sm trustedUgetBorrowed := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have p1 : FirTalos.findFVar? (trustedUgetBorrowed.params.toList ++ trustedUgetBorrowed.locals.toList)
      trustedUgetBorrowed.params[1]!.1 = some 1 := by decide_locals
  have p2 : FirTalos.findFVar? (trustedUgetBorrowed.params.toList ++ trustedUgetBorrowed.locals.toList)
      trustedUgetBorrowed.params[2]!.1 = some 2 := by decide_locals
  have l1 : FirTalos.findFVar? (trustedUgetBorrowed.params.toList ++ trustedUgetBorrowed.locals.toList)
      trustedUgetBorrowed.locals[1]!.1 = some 5 := by decide_locals
  have l3 : FirTalos.findFVar? (trustedUgetBorrowed.params.toList ++ trustedUgetBorrowed.locals.toList)
      trustedUgetBorrowed.locals[3]!.1 = some 7 := by decide_locals
  rw [trustedUgetBorrowed_shape]
  refine instructions_append ?_ (instructions_append ?_ ?_)
  · simp [ResidentPrimitives.unsignedI32RoundTrip, FirTalos.instructions, FirTalos.instruction,
      p2, l1, Bind.bind, Except.bind, pure, Except.pure]
  · simp [ResidentArray.elementAddressSourceProgram, ResidentArray.elementAddressProgram,
      ResidentPrimitives.scale4Source, ResidentPrimitives.scale4Program, FirTalos.instructions,
      FirTalos.instruction, p1, l1, l3, Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, l3, Bind.bind, Except.bind, pure, Except.pure]

theorem trustedUgetBorrowed_runs {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {a i : UInt32} {erased proof : Wasm.Value} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm trustedUgetBorrowed = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (bound : (ResidentArray.elementAddressWord a i).toNat + 4 ≤ st.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith env module idx st (proof :: .i32 i :: .i32 a :: erased :: tail)
      (fun final values => final = st ∧
        values = .i32 (st.mem.read32 (ResidentArray.elementAddressWord a i)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [trustedUgetBorrowed_adapted adapted]
  have params : tf.params.length = 4 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  have load : ¬ st.mem.pages * 65536 < (ResidentArray.elementAddressWord a i).toNat + 4 := by
    unfold wasmPageBytes at bound; omega
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    trustedUgetBorrowedProgram, ResidentPrimitives.unsignedI32RoundTrip,
    ResidentArray.elementAddressProgram, ResidentPrimitives.scale4Program]
  simp [Wasm.Locals.set?, ite_eq_right load, (address_eq a i).1,
    FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

/-! ### 1C. `Array.getInternalBorrowed` (checked & trusted) -/

theorem getBorrowed_lastRet : getter.body.getLast? = some .ret := by rfl

theorem getBorrowed_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same getter actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm getter = .ok tf := by
  rw [function_same (m := sm) same getBorrowed_lastRet] at adapted; exact adapted

def trustedGetBorrowedProgram : Wasm.Program :=
  [.localGet 2, .const 1, .shrU, .localSet 5] ++
    (ResidentArray.elementAddressProgram 1 5 7 ++
      [.localGet 7, .load32 0, .localSet 8, .localGet 8, .ret])

theorem trustedGetBorrowed_shape : trustedGetBorrowed.body =
    [.localGet trustedGetBorrowed.params[2]!.1, .i32Const .uint32 1, .i32ShrU,
      .localSet trustedGetBorrowed.locals[1]!.1] ++
      (ResidentArray.elementAddressSourceProgram trustedGetBorrowed.params[1]!.1
        trustedGetBorrowed.locals[1]!.1 trustedGetBorrowed.locals[3]!.1 ++
      [.localGet trustedGetBorrowed.locals[3]!.1, .i32Load .tobject 0,
        .localSet trustedGetBorrowed.locals[4]!.1,
        .localGet trustedGetBorrowed.locals[4]!.1, .ret]) := by rfl

theorem trustedGetBorrowed_lastRet : trustedGetBorrowed.body.getLast? = some .ret := by rfl

theorem trustedGetBorrowed_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same trustedGetBorrowed actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm trustedGetBorrowed = .ok tf := by
  rw [function_same (m := sm) same trustedGetBorrowed_lastRet] at adapted; exact adapted

theorem trustedGetBorrowed_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm trustedGetBorrowed = .ok tf) :
    tf.body = trustedGetBorrowedProgram ++ FirTalos.functionTerminal sm trustedGetBorrowed := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have p1 : FirTalos.findFVar? (trustedGetBorrowed.params.toList ++ trustedGetBorrowed.locals.toList)
      trustedGetBorrowed.params[1]!.1 = some 1 := by decide_locals
  have p2 : FirTalos.findFVar? (trustedGetBorrowed.params.toList ++ trustedGetBorrowed.locals.toList)
      trustedGetBorrowed.params[2]!.1 = some 2 := by decide_locals
  have l1 : FirTalos.findFVar? (trustedGetBorrowed.params.toList ++ trustedGetBorrowed.locals.toList)
      trustedGetBorrowed.locals[1]!.1 = some 5 := by decide_locals
  have l3 : FirTalos.findFVar? (trustedGetBorrowed.params.toList ++ trustedGetBorrowed.locals.toList)
      trustedGetBorrowed.locals[3]!.1 = some 7 := by decide_locals
  have l4 : FirTalos.findFVar? (trustedGetBorrowed.params.toList ++ trustedGetBorrowed.locals.toList)
      trustedGetBorrowed.locals[4]!.1 = some 8 := by decide_locals
  rw [trustedGetBorrowed_shape]
  refine instructions_append ?_ (instructions_append ?_ ?_)
  · simp [FirTalos.instructions, FirTalos.instruction, p2, l1, Bind.bind, Except.bind, pure, Except.pure]
  · simp [ResidentArray.elementAddressSourceProgram, ResidentArray.elementAddressProgram,
      ResidentPrimitives.scale4Source, ResidentPrimitives.scale4Program, FirTalos.instructions,
      FirTalos.instruction, p1, l1, l3, Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, l3, l4, Bind.bind, Except.bind, pure, Except.pure]

theorem trustedGetBorrowed_runs {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {a word i : UInt32} {erased proof : Wasm.Value} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm trustedGetBorrowed = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (unbox : word >>> 1 = i)
    (bound : (ResidentArray.elementAddressWord a i).toNat + 4 ≤ st.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith env module idx st (proof :: .i32 word :: .i32 a :: erased :: tail)
      (fun final values => final = st ∧
        values = .i32 (st.mem.read32 (ResidentArray.elementAddressWord a i)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [trustedGetBorrowed_adapted adapted]
  have params : tf.params.length = 4 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  have load : ¬ st.mem.pages * 65536 < (ResidentArray.elementAddressWord a i).toNat + 4 := by
    unfold wasmPageBytes at bound; omega
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    trustedGetBorrowedProgram,
    ResidentArray.elementAddressProgram, ResidentPrimitives.scale4Program]
  simp [Wasm.Locals.set?, unbox, ite_eq_right load, (address_eq a i).1,
    FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

/-! ### 1D. `Array.uget` (owned, checked & trusted) -/

theorem ugetOwned_lastRet : ugetOwned.body.getLast? = some .ret := by rfl

theorem ugetOwned_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same ugetOwned actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm ugetOwned = .ok tf := by
  rw [function_same (m := sm) same ugetOwned_lastRet] at adapted; exact adapted

def trustedUgetOwnedProgram (inc : Nat) : Wasm.Program :=
  ([.localGet 2] ++ ResidentPrimitives.unsignedI32RoundTrip ++ [.localSet 5]) ++
    (ResidentArray.elementAddressProgram 1 5 7 ++
      [.localGet 7, .load32 0, .localSet 8, .localGet 8, .call inc, .localGet 8, .ret])

theorem trustedUgetOwned_shape : trustedUgetOwned.body =
    [.localGet trustedUgetOwned.params[2]!.1, .i64ExtendI32U .uint64, .i32WrapI64 .uint32,
      .localSet trustedUgetOwned.locals[1]!.1] ++
      (ResidentArray.elementAddressSourceProgram trustedUgetOwned.params[1]!.1
        trustedUgetOwned.locals[1]!.1 trustedUgetOwned.locals[3]!.1 ++
      [.localGet trustedUgetOwned.locals[3]!.1, .i32Load .tobject 0,
        .localSet trustedUgetOwned.locals[4]!.1,
        .localGet trustedUgetOwned.locals[4]!.1, .call (.declaration incrementOnceName),
        .localGet trustedUgetOwned.locals[4]!.1, .ret]) := by rfl

theorem trustedUgetOwned_lastRet : trustedUgetOwned.body.getLast? = some .ret := by rfl

theorem trustedUgetOwned_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same trustedUgetOwned actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm trustedUgetOwned = .ok tf := by
  rw [function_same (m := sm) same trustedUgetOwned_lastRet] at adapted; exact adapted

theorem trustedUgetOwned_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {inc : Nat}
    (adapted : FirTalos.function sm trustedUgetOwned = .ok tf)
    (i : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc) :
    tf.body = trustedUgetOwnedProgram inc ++ FirTalos.functionTerminal sm trustedUgetOwned := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have p1 : FirTalos.findFVar? (trustedUgetOwned.params.toList ++ trustedUgetOwned.locals.toList)
      trustedUgetOwned.params[1]!.1 = some 1 := by decide_locals
  have p2 : FirTalos.findFVar? (trustedUgetOwned.params.toList ++ trustedUgetOwned.locals.toList)
      trustedUgetOwned.params[2]!.1 = some 2 := by decide_locals
  have l1 : FirTalos.findFVar? (trustedUgetOwned.params.toList ++ trustedUgetOwned.locals.toList)
      trustedUgetOwned.locals[1]!.1 = some 5 := by decide_locals
  have l3 : FirTalos.findFVar? (trustedUgetOwned.params.toList ++ trustedUgetOwned.locals.toList)
      trustedUgetOwned.locals[3]!.1 = some 7 := by decide_locals
  have l4 : FirTalos.findFVar? (trustedUgetOwned.params.toList ++ trustedUgetOwned.locals.toList)
      trustedUgetOwned.locals[4]!.1 = some 8 := by decide_locals
  rw [trustedUgetOwned_shape]
  refine instructions_append ?_ (instructions_append ?_ ?_)
  · simp [ResidentPrimitives.unsignedI32RoundTrip, FirTalos.instructions, FirTalos.instruction,
      p2, l1, Bind.bind, Except.bind, pure, Except.pure]
  · simp [ResidentArray.elementAddressSourceProgram, ResidentArray.elementAddressProgram,
      ResidentPrimitives.scale4Source, ResidentPrimitives.scale4Program, FirTalos.instructions,
      FirTalos.instruction, p1, l1, l3, Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, l3, l4, i, Bind.bind, Except.bind, pure, Except.pure]

theorem trustedUgetOwned_runs {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx inc : Nat}
    {a i e : UInt32} {erased proof : Wasm.Value} {tail : List Wasm.Value}
    {P : Wasm.Store host → Prop}
    (adapted : FirTalos.function sm trustedUgetOwned = .ok tf)
    (installed : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc)
    (share : ∀ tail, Wasm.TerminatesWith env module inc st (.i32 e :: tail)
      (fun final values => values = tail ∧ P final))
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (read : st.mem.read32 (ResidentArray.elementAddressWord a i) = e)
    (bound : (ResidentArray.elementAddressWord a i).toNat + 4 ≤ st.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith env module idx st (proof :: .i32 i :: .i32 a :: erased :: tail)
      (fun final values => P final ∧ values = .i32 e :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [trustedUgetOwned_adapted adapted installed]
  have params : tf.params.length = 4 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  have load : ¬ st.mem.pages * 65536 < (ResidentArray.elementAddressWord a i).toNat + 4 := by
    unfold wasmPageBytes at bound; omega
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    trustedUgetOwnedProgram, ResidentPrimitives.unsignedI32RoundTrip,
    ResidentArray.elementAddressProgram, ResidentPrimitives.scale4Program]
  simp [Wasm.Locals.set?, ite_eq_right load, (address_eq a i).1, read]
  apply Wasm.wp_call_tw (share [])
  rintro final _ ⟨rfl, post⟩
  simpa [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results] using post

/-! ### 1E. `Array.getInternal` (owned, checked & trusted) -/

theorem getOwned_lastRet : getOwned.body.getLast? = some .ret := by rfl

theorem getOwned_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same getOwned actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm getOwned = .ok tf := by
  rw [function_same (m := sm) same getOwned_lastRet] at adapted; exact adapted

def trustedGetOwnedProgram (inc : Nat) : Wasm.Program :=
  [.localGet 2, .const 1, .shrU, .localSet 5] ++
    (ResidentArray.elementAddressProgram 1 5 7 ++
      [.localGet 7, .load32 0, .localSet 8, .localGet 8, .call inc, .localGet 8, .ret])

theorem trustedGetOwned_shape : trustedGetOwned.body =
    [.localGet trustedGetOwned.params[2]!.1, .i32Const .uint32 1, .i32ShrU,
      .localSet trustedGetOwned.locals[1]!.1] ++
      (ResidentArray.elementAddressSourceProgram trustedGetOwned.params[1]!.1
        trustedGetOwned.locals[1]!.1 trustedGetOwned.locals[3]!.1 ++
      [.localGet trustedGetOwned.locals[3]!.1, .i32Load .tobject 0,
        .localSet trustedGetOwned.locals[4]!.1,
        .localGet trustedGetOwned.locals[4]!.1, .call (.declaration incrementOnceName),
        .localGet trustedGetOwned.locals[4]!.1, .ret]) := by rfl

theorem trustedGetOwned_lastRet : trustedGetOwned.body.getLast? = some .ret := by rfl

theorem trustedGetOwned_adapted_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {tf : Wasm.Function}
    (same : Same trustedGetOwned actual)
    (adapted : FirTalos.function sm actual = .ok tf) :
    FirTalos.function sm trustedGetOwned = .ok tf := by
  rw [function_same (m := sm) same trustedGetOwned_lastRet] at adapted; exact adapted

theorem trustedGetOwned_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function} {inc : Nat}
    (adapted : FirTalos.function sm trustedGetOwned = .ok tf)
    (i : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc) :
    tf.body = trustedGetOwnedProgram inc ++ FirTalos.functionTerminal sm trustedGetOwned := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have p1 : FirTalos.findFVar? (trustedGetOwned.params.toList ++ trustedGetOwned.locals.toList)
      trustedGetOwned.params[1]!.1 = some 1 := by decide_locals
  have p2 : FirTalos.findFVar? (trustedGetOwned.params.toList ++ trustedGetOwned.locals.toList)
      trustedGetOwned.params[2]!.1 = some 2 := by decide_locals
  have l1 : FirTalos.findFVar? (trustedGetOwned.params.toList ++ trustedGetOwned.locals.toList)
      trustedGetOwned.locals[1]!.1 = some 5 := by decide_locals
  have l3 : FirTalos.findFVar? (trustedGetOwned.params.toList ++ trustedGetOwned.locals.toList)
      trustedGetOwned.locals[3]!.1 = some 7 := by decide_locals
  have l4 : FirTalos.findFVar? (trustedGetOwned.params.toList ++ trustedGetOwned.locals.toList)
      trustedGetOwned.locals[4]!.1 = some 8 := by decide_locals
  rw [trustedGetOwned_shape]
  refine instructions_append ?_ (instructions_append ?_ ?_)
  · simp [FirTalos.instructions, FirTalos.instruction, p2, l1, Bind.bind, Except.bind, pure, Except.pure]
  · simp [ResidentArray.elementAddressSourceProgram, ResidentArray.elementAddressProgram,
      ResidentPrimitives.scale4Source, ResidentPrimitives.scale4Program, FirTalos.instructions,
      FirTalos.instruction, p1, l1, l3, Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, l3, l4, i, Bind.bind, Except.bind, pure, Except.pure]

theorem trustedGetOwned_runs {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx inc : Nat}
    {a word i e : UInt32} {erased proof : Wasm.Value} {tail : List Wasm.Value}
    {P : Wasm.Store host → Prop}
    (adapted : FirTalos.function sm trustedGetOwned = .ok tf)
    (installed : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc)
    (share : ∀ tail, Wasm.TerminatesWith env module inc st (.i32 e :: tail)
      (fun final values => values = tail ∧ P final))
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (unbox : word >>> 1 = i)
    (read : st.mem.read32 (ResidentArray.elementAddressWord a i) = e)
    (bound : (ResidentArray.elementAddressWord a i).toNat + 4 ≤ st.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith env module idx st (proof :: .i32 word :: .i32 a :: erased :: tail)
      (fun final values => P final ∧ values = .i32 e :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [trustedGetOwned_adapted adapted installed]
  have params : tf.params.length = 4 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  have load : ¬ st.mem.pages * 65536 < (ResidentArray.elementAddressWord a i).toNat + 4 := by
    unfold wasmPageBytes at bound; omega
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    trustedGetOwnedProgram,
    ResidentArray.elementAddressProgram, ResidentPrimitives.scale4Program]
  simp [Wasm.Locals.set?, unbox, ite_eq_right load, (address_eq a i).1, read]
  apply Wasm.wp_call_tw (share [])
  rintro final _ ⟨rfl, post⟩
  simpa [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results] using post

/-! ### 1F. `ResidentReferenceCount.incrementOnceFunction` same-body execution -/

theorem incrementOnce_same_runs {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {ti : Wasm.Function} {idx : Nat} {s t : MemoryState} {a : Word32} {tail : List Wasm.Value}
    (same : Same once actual)
    (adapted : FirTalos.function sm actual = .ok ti)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some ti)
    (memory : ResidentMemoryRel s st.mem)
    (canonical : ∀ hdr, s.readLiveHeader a = .ok hdr → hdr.ExactWords s.memory a)
    (run : incrementReference s a 1 true = .ok t) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => values = tail ∧ ∃ mem, final = { st with mem := mem } ∧
        ResidentMemoryRel t mem ∧ FirTalos.ResidentIncrement.SameTail st.mem mem) := by
  obtain ⟨f0, hEmit⟩ : ∃ f0, ResidentReferenceCount.incrementFunction 0 1 true = .ok f0 ∧
      f0.params = once.params ∧ f0.results = once.results ∧
      f0.locals.toList.map (fun x => (x.1, x.2.valueType)) =
        once.locals.toList.map (fun x => (x.1, x.2.valueType)) ∧
      f0.body = once.body :=
    ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  exact FirTalos.ResidentIncrement.increment_copy_runs hEmit.1
    (same.params.trans hEmit.2.1.symm)
    (same.results.trans hEmit.2.2.1.symm)
    (same.locals.trans hEmit.2.2.2.1.symm)
    (same.body.trans hEmit.2.2.2.2.symm)
    adapted notImport found memory canonical run

/-! ## Section 2: Mirrored-memory read & retain bridges -/

section MirroredReads

open private arrayHeader_mirrored mappedArrayLive from FirTalos.Binary.ExternalArrayHeader

private theorem arrayElement_mirrored {start : Nat} {tables : ClosureTables}
    {h : Heap .bits32} {s u : MemoryState} {am : AddrMap}
    {l : Location} {c : HeapCell .bits32} {a v : Word32} {hdr : Header} {k : Nat}
    (heapRel : HeapRel tables h s am) (free : Free s.released h s am)
    (view : FirTalos.Linking.Mirrors start s u)
    (map : am l = some a) (cell : h[l]? = some c) (live : c.live = true)
    (readS : s.readLiveHeader a = .ok hdr)
    (arrayHdr : ArrayHeader (UInt32.ofNat a.value) hdr)
    (lt : k < hdr.aux1.toNat)
    (slot : s.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k) = .ok v) :
    u.memory.readWord32 (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k) = .ok v := by
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr readS
  have insideS := read_inside slot
  have allocBytes : headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k + 4 ≤ hdr.allocationBytes.toNat := by
    obtain ⟨hdr', r', _, _, obj⟩ := heapRel.at_live cell live map
    cases readS.symm.trans r'
    cases o : c.object with
    | array xs =>
      simp only [ObjectRel, o] at obj
      obtain ⟨_, _, _, _, _, bytes, _⟩ := obj
      simp only [residentArrayAllocationBytes, align8, headerBytes, Fir.Wasm.Concrete.target] at bytes ⊢
      have hCap : hdr.aux1.toNat ≤ hdr.aux2.toNat := arrayHdr.size
      omega
    | ctor x =>
      simp only [ObjectRel, o] at obj
      obtain ⟨hdr'', r'', kind', _⟩ := obj.header
      cases readS.symm.trans r''
      rw [arrayHdr.kind] at kind'; cases kind'
    | «opaque» => simp only [ObjectRel, o] at obj
    | string _ | boxed _ | natural _ | integer _ | byteArray _ | closure _ _ _ =>
      simp only [ObjectRel, o] at obj
      rw [arrayHdr.kind] at obj; cases obj.1
  have ownBytes : ∀ i, i < 4 →
      u.memory.readByte (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k + i) =
      s.memory.readByte (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k + i) := by
    intro i hi
    have offLo : a.value ≤ a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k + i := by omega
    have offHi : a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k + i <
        a.value + hdr.allocationBytes.toNat := by omega
    have own := view.own free.blocks cell live map readS offLo offHi
    have inS : a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k + i < s.memory.size := by
      omega
    exact FirTalos.Linking.readByte_of_get (view.bytes _ own inS) inS
  unfold LinearMemory.readWord32 LinearMemory.readUInt32 at slot ⊢
  rw [show u.memory.readByte (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k) =
        s.memory.readByte (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k) from by
        simpa using ownBytes 0 (by decide),
      ownBytes 1 (by decide), ownBytes 2 (by decide), ownBytes 3 (by decide)]
  exact slot

/-- Mirrored-memory bridge for `Array.usize`. -/
theorem usize_runs_mirrored {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {idx : Nat}
    {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s u t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {tail : List Wasm.Value} {start : Nat}
    (name : q.name = `Array.usize) (wf : q.wellFormed m)
    (rel : MemRel true tables h s am) (live : LiveArgs h q.args)
    (view : FirTalos.Linking.Mirrors start s u) (above : heapBase ≤ start)
    (memory : ResidentMemoryRel u st.mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (hostAnswer : arrayHost m q.name args s w = .ok x t z event)
    (run : ∀ {a : UInt32} {hdr : Header} {erased : Wasm.Value},
      HeaderAt st.mem a hdr → ArrayHeader a hdr →
      Wasm.TerminatesWith env module idx st (.i32 a :: erased :: tail)
        (fun final values => final = st ∧ values = .i32 hdr.aux1 :: tail)) :
    t = s ∧ z = w ∧ event = none ∧ ∃ e a v,
      args.toList = [e, .word32 a] ∧ x = .word32 v ∧
      ∀ erased, Wasm.TerminatesWith env module idx st
        (.i32 (UInt32.ofNat a.value) :: erased :: tail)
        (fun final values => final = st ∧ values = .i32 (UInt32.ofNat v.value) :: tail) := by
  obtain ⟨_, d, declared, _, params, _, _, _, env', typed⟩ := wf
  have pairs := typed_pairs live typed vals
  have heapRel : HeapRel tables h s am := MemRel.heap rel
  have free : Free s.released h s am := by simpa [MemRel] using rel.2
  unfold arrayHost at hostAnswer
  rw [declared] at hostAnswer
  have op : readOp q.name = some .usize := by rw [name]; rfl
  simp only [op, Option.bind_some, ← params] at hostAnswer
  split at hostAnswer
  case isFalse => cases hostAnswer
  split at hostAnswer
  · cases hostAnswer
  next r result =>
  split at hostAnswer
  case isFalse => cases hostAnswer
  have whole : args.toList = (q.params.toList.zip args.toList).map Prod.snd := by
    have sizes := (Spec.RC.bindParams_typed typed).1
    have sizes' := vals.1
    exact (List.map_snd_zip (by simp only [Array.length_toList]; omega)).symm
  generalize q.params.toList.zip args.toList = l at result pairs whole
  generalize q.params.toList.zip q.args.toList = l' at pairs
  have shape : ∃ e p c b, l = [e, (p, c)] ∧ (hostReader s).array p c = some b ∧ r = .count b.1 true := by
    unfold find at result
    split at result <;> try contradiction
    obtain ⟨b, block, rfl⟩ := Option.map_eq_some_iff.mp result
    exact ⟨_, _, _, b, rfl, block, rfl⟩
  obtain ⟨e, p, c, ⟨n, f⟩, rfl, block, rfl⟩ := shape
  cases pairs with
  | cons _ pairs =>
    cases pairs with
    | cons both _ =>
      obtain ⟨val, liveArg, _, ok⟩ := both
      simp only [hostReader] at block
      split at block <;> try cases block
      next addr plain =>
      have word := checked_word (fun t e => plain t e) ok
      obtain ⟨loc, cell, map, cellAt, alive⟩ := mappedArrayLive liveArg val word block
      obtain ⟨hdr, readU, sizeEq, exactU, boundU, arr⟩ :=
        arrayHeader_mirrored heapRel free view above map cellAt alive block
      simp only [arrayAnswer, lane, TargetReply.ok.injEq] at hostAnswer
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hostAnswer
      have hLane : UInt32.ofBitVec (BitVec.ofNat 32 n) = hdr.aux1 := by
        rw [← sizeEq]
        apply UInt32.toNat_inj.mp
        show (BitVec.ofNat 32 hdr.aux1.toNat).toNat = hdr.aux1.toNat
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by simpa [UInt32.size] using hdr.aux1.toNat_lt)
      refine ⟨rfl, rfl, rfl, _, addr, Word32.ofUInt32 hdr.aux1, whole,
        by rw [hLane], fun erased => ?_⟩
      have hWordEq : UInt32.ofNat (Word32.ofUInt32 hdr.aux1).value = hdr.aux1 := by
        simp [Word32.ofUInt32]
      rw [hWordEq]
      exact run (headerAt memory exactU boundU) arr

/-- Mirrored-memory slot recovery for any proof-indexed array read (`Array.ugetBorrowed`,
`Array.getInternalBorrowed`, `Array.uget`, `Array.getInternal`). -/
theorem itemSlot_mirrored {start : Nat} {mem : Wasm.Mem} {tables : ClosureTables}
    {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s u t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {ti : ImpureType} {loan : Bool}
    (op : readOp q.name = some (.get loan))
    (index : q.params.toList[2]?.map paramType = some ti)
    (wf : q.wellFormed m) (rel : MemRel true tables h s am) (live : LiveArgs h q.args)
    (view : FirTalos.Linking.Mirrors start s u) (above : heapBase ≤ start)
    (memory : ResidentMemoryRel u mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (answer : arrayHost m q.name args s w = .ok x t z event) :
    ∃ e a ci p v k hdr,
      args.toList = [e, .word32 a, ci, p] ∧
      (decode s ti ci).bind position = some k ∧
      (∃ y w3, SpecValueRel am ci y ∧ LiveArgs h #[y] ∧ checkedValue y ti = .ok w3) ∧
      (∃ yv, SpecValueRel am (.word32 v) yv ∧ LiveValue h yv ∧ yv.matchesType .tobject = true) ∧
      HeaderAt mem (UInt32.ofNat a.value) hdr ∧
      ArrayHeader (UInt32.ofNat a.value) hdr ∧
      k < hdr.aux1.toNat ∧
      k < 1073741824 ∧
      mem.read32 (ResidentArray.elementAddressWord (UInt32.ofNat a.value) (UInt32.ofNat k)) =
        UInt32.ofNat v.value ∧
      (ResidentArray.elementAddressWord (UInt32.ofNat a.value) (UInt32.ofNat k)).toNat + 4 ≤
        mem.pages * wasmPageBytes ∧
      arrayAnswer s w (.item loan (.word32 v) none) = .ok x t z event := by
  obtain ⟨_, d, declared, _, params, _, _, _, _, typed⟩ := wf
  have pairs := typed_pairs live typed vals
  have heapRel : HeapRel tables h s am := MemRel.heap rel
  have free : Free s.released h s am := by simpa [MemRel] using rel.2
  have both := find_agree (host_agree heapRel) (.get loan) pairs
  unfold arrayHost at answer
  rw [declared, op] at answer
  simp only [Option.bind_some, ← params] at answer
  split at answer
  case isFalse => cases answer
  split at answer
  · cases answer
  next r result =>
  have element_ : ∀ c r', r = .item loan c r' →
      ∃ yv, SpecValueRel am c yv ∧ LiveValue h yv ∧ yv.matchesType .tobject = true := by
    rintro c r' rfl
    rw [result] at both
    generalize source : find (sourceReader h) _ _ = g at both
    cases both with
    | item _ _ val => exact ⟨_, val.1, val.2, (find_item source).1⟩
  split at answer
  case isFalse => cases answer
  have sizes := (RC.bindParams_typed typed).1
  have sizes' := vals.1
  have whole : args.toList = (q.params.toList.zip args.toList).map Prod.snd :=
    (List.map_snd_zip (by simp only [Array.length_toList]; omega)).symm
  have kinds : q.params.toList = (q.params.toList.zip args.toList).map Prod.fst :=
    (List.map_fst_zip (by simp only [Array.length_toList]; omega)).symm
  rw [kinds] at index
  generalize q.params.toList.zip args.toList = l at result pairs whole index
  generalize q.params.toList.zip q.args.toList = l' at pairs
  unfold find at result
  split at result <;> try contradiction
  next loan' eArg pArr cArr pIdx cIdx lastArg eq =>
  cases eq
  split at result
  case isFalse => cases result
  cases pairs with
  | cons _ pairs =>
  cases pairs with
  | cons bothArr pairs =>
  cases pairs with
  | cons third _ =>
  obtain ⟨valArr, liveArr, _, okArr⟩ := bothArr
  split at result
  case h_2 => cases result
  next b k block position_ =>
  obtain ⟨y, element, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨n, f⟩ := b
  simp only [hostReader] at block position_
  split at block <;> try cases block
  next a plain =>
  have word := checked_word (fun t e => plain t e) okArr
  obtain ⟨loc, cell, map, cellAt, alive⟩ := mappedArrayLive liveArr valArr word block
  obtain ⟨hdr, readU, sizeEq, exactU, boundU, arrHdr⟩ :=
    arrayHeader_mirrored heapRel free view above map cellAt alive block
  obtain ⟨hdrS, readS, _, _, _⟩ := heapRel.at_live cellAt alive map
  have hSameHdr : hdr = hdrS := by
    have rU' := view.sameHeader free.blocks cellAt alive map readS
    exact Option.some.inj (by rw [← Except.ok.inj (readU.symm.trans rU')])
  subst hSameHdr
  simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq] at index
  obtain ⟨val3, live3, w3, ok3⟩ := third
  rw [index] at position_ ok3
  simp only [arrayBlock, readS] at block
  split at block <;> cases block
  simp only at element
  split at element
  case isFalse => cases element
  next lt =>
  cases slotS : s.memory.readWord32
      (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * k) with
  | error err => rw [slotS] at element; cases element
  | ok v =>
    rw [slotS] at element
    cases element
    have slotU := arrayElement_mirrored heapRel free view map cellAt alive readS arrHdr lt slotS
    have insideU := read_inside slotU
    have address := ResidentArray.elementAddressWord_ofNat a.value k
    have top := memory.size_le
    refine ⟨_, a, cIdx, _, v, k, hdr, whole, position_, ⟨_, w3, val3, live3, ok3⟩,
      element_ _ _ rfl, headerAt memory exactU boundU, arrHdr, lt, ?_, ?_, ?_, answer⟩
    · simp only [UInt32.size, headerBytes, Fir.Wasm.Concrete.target] at top insideU
      omega
    · rw [address]; exact memory.readWord32_eq_read32 insideU slotU
    · rw [address, memory.address_roundtrip insideU, ← memory.size_eq]; omega

/-- Index-is-immediate helper over `HeapRel` + `LiveArgs` + `LargeNaturals` (no `LiveMappedHeapRel` needed). -/
private theorem index_immediate_of_large {tables : ClosureTables} {s : MemoryState} {am : AddrMap}
    {h : Heap .bits32} {c : ConcreteValue} {y w : Value .bits32} {k : Nat}
    (rel : HeapRel tables h s am) (live : LiveArgs h #[y]) (large : LargeNaturals h)
    (val : SpecValueRel am c y) (ok : checkedValue y .tobject = .ok w)
    (decoded : (decode s .tobject c).bind position = some k) (small : k < 1073741824) :
    ∃ fits : k ≤ maxImmediatePayload, c = .word32 (Word32.encodeImmediate k fits) := by
  have liveVal : LiveValue h y := LiveArgs.value live (Array.mem_singleton.mpr rfl)
  rw [(decode_eq rel liveVal val ok).1] at decoded
  cases val with
  | tagged n p =>
    simp only [content, position, Option.bind_some, Option.some.injEq] at decoded
    subst decoded
    exact ⟨p, rfl⟩
  | heap l a map _ =>
    obtain ⟨d, cell, isLive⟩ := liveVal l rfl
    exfalso
    have isNatural : d.object = .natural k := by
      cases o : d.object <;> simp [content, cell, isLive, o, isLeaf, position] at decoded
      rw [decoded]
    have big := large l d k cell isLive isNatural
    have most : WordSize.bits32.maxTaggedPayload = 2147483647 := by decide
    omega
  | erased => cases decoded
  | _ => cases ok

/-- Mirrored-memory bridge for `Array.ugetBorrowed`. -/
theorem ugetBorrowed_runs_mirrored {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {idx : Nat}
    {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s u t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {tail : List Wasm.Value} {start : Nat}
    (name : q.name = `Array.ugetBorrowed)
    (index : q.params.toList[2]?.map paramType = some (.scalar .usize))
    (wf : q.wellFormed m) (rel : MemRel true tables h s am) (live : LiveArgs h q.args)
    (view : FirTalos.Linking.Mirrors start s u) (above : heapBase ≤ start)
    (memory : ResidentMemoryRel u st.mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (hostAnswer : arrayHost m q.name args s w = .ok x t z event)
    (run : ∀ {a i : UInt32} {hdr : Header} {erased proof : Wasm.Value},
      HeaderAt st.mem a hdr → ArrayHeader a hdr → i < hdr.aux1 →
      (ResidentArray.elementAddressWord a i).toNat + 4 ≤ st.mem.pages * wasmPageBytes →
      Wasm.TerminatesWith env module idx st (proof :: .i32 i :: .i32 a :: erased :: tail)
        (fun final values => final = st ∧
          values = .i32 (st.mem.read32 (ResidentArray.elementAddressWord a i)) :: tail)) :
    t = s ∧ z = w ∧ event = none ∧ ∃ e a i p v,
      args.toList = [e, .word32 a, .word32 i, p] ∧ x = .word32 v ∧
      ∀ erased proof, Wasm.TerminatesWith env module idx st
        (proof :: .i32 (UInt32.ofNat i.value) :: .i32 (UInt32.ofNat a.value) :: erased :: tail)
        (fun final values => final = st ∧ values = .i32 (UInt32.ofNat v.value) :: tail) := by
  obtain ⟨e, a, ci, p, v, k, hdr, whole, decoded, _, _, hdrAt, arrHdr, lt, small, readEq, bound, ans⟩ :=
    itemSlot_mirrored (loan := true) (by rw [name]; rfl) index wf rel live view above memory vals hostAnswer
  simp only [arrayAnswer, Option.map_none, TargetReply.ok.injEq] at ans
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ans
  cases ci with
  | word32 i =>
    simp only [decode, position, Option.bind_some, Option.some.injEq] at decoded
    have hK : k = i.value := by rw [← decoded]; exact Nat.mod_eq_of_lt i.isLt
    subst hK
    refine ⟨rfl, rfl, rfl, e, a, i, p, v, whole, rfl, fun erased proof => ?_⟩
    rw [← readEq]
    refine run hdrAt arrHdr ?_ bound
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
    exact lt
  | _ => simp [decode] at decoded

/-- Mirrored-memory bridge for `Array.getInternalBorrowed` (requires `LargeNaturals h`). -/
theorem getInternalBorrowed_runs_mirrored {host : Type} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {st : Wasm.Store host} {idx : Nat}
    {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s u t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {tail : List Wasm.Value} {start : Nat}
    (name : q.name = `Array.getInternalBorrowed)
    (index : q.params.toList[2]?.map paramType = some .tobject)
    (wf : q.wellFormed m) (rel : MemRel true tables h s am) (live : LiveArgs h q.args)
    (large : LargeNaturals h)
    (view : FirTalos.Linking.Mirrors start s u) (above : heapBase ≤ start)
    (memory : ResidentMemoryRel u st.mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (hostAnswer : arrayHost m q.name args s w = .ok x t z event)
    (run : ∀ {a word i : UInt32} {hdr : Header} {erased proof : Wasm.Value},
      HeaderAt st.mem a hdr → ArrayHeader a hdr → word >>> 1 = i → i < hdr.aux1 →
      (ResidentArray.elementAddressWord a i).toNat + 4 ≤ st.mem.pages * wasmPageBytes →
      Wasm.TerminatesWith env module idx st (proof :: .i32 word :: .i32 a :: erased :: tail)
        (fun final values => final = st ∧
          values = .i32 (st.mem.read32 (ResidentArray.elementAddressWord a i)) :: tail)) :
    t = s ∧ z = w ∧ event = none ∧ ∃ e a i p v,
      args.toList = [e, .word32 a, .word32 i, p] ∧ x = .word32 v ∧
      ∀ erased proof, Wasm.TerminatesWith env module idx st
        (proof :: .i32 (UInt32.ofNat i.value) :: .i32 (UInt32.ofNat a.value) :: erased :: tail)
        (fun final values => final = st ∧ values = .i32 (UInt32.ofNat v.value) :: tail) := by
  obtain ⟨e, a, ci, p, v, k, hdr, whole, decoded, ⟨y3, w3, val3, live3, ok3⟩, _, hdrAt, arrHdr,
    lt, small, readEq, bound, ans⟩ :=
    itemSlot_mirrored (loan := true) (by rw [name]; rfl) index wf rel live view above memory vals hostAnswer
  simp only [arrayAnswer, Option.map_none, TargetReply.ok.injEq] at ans
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ans
  obtain ⟨fits, rfl⟩ := index_immediate_of_large (MemRel.heap rel) live3 large val3 ok3 decoded small
  refine ⟨rfl, rfl, rfl, e, a, Word32.encodeImmediate k fits, p, v, whole, rfl, fun erased proof => ?_⟩
  rw [← readEq]
  refine run hdrAt arrHdr (Word32.encodeImmediate_shr_one k fits) ?_ bound
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
  exact lt

/-- Mirrored-memory RC share bridge for owned array reads (`Array.uget` and `Array.getInternal`):
links `arrayAnswer s w (.item false (.word32 v) none) = .ok x t z event` to `fir_inc_once` on
the mirrored linked memory `u` / `st.mem`, preserving `NoAlloc`, `InObject`, `Shares`,
`ResidentMemoryRel`, and `SameTail`. -/
theorem share_runs_mirrored {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {sm : Fir.Wasm.Module} {incActual : Fir.Wasm.Function} {ti : Wasm.Function}
    {inc start : Nat}
    {tables : ClosureTables} {h : Heap .bits32} {s u t : MemoryState} {am : AddrMap}
    {w z : Nat} {x : ConcreteValue} {event : Option Observed} {v : Word32} {yv : Value .bits32}
    (rel : MemRel true tables h s am)
    (view : FirTalos.Linking.Mirrors start s u)
    (memory : ResidentMemoryRel u st.mem)
    (val : SpecValueRel am (.word32 v) yv)
    (liveV : LiveValue h yv)
    (objV : yv.matchesType .tobject = true)
    (answer : arrayAnswer s w (.item false (.word32 v) none) = .ok x t z event)
    (incSame : Same once incActual)
    (once_ : FirTalos.function sm incActual = .ok ti)
    (notImport : module.imports[inc]? = none)
    (found : module.funcs[inc - module.imports.length]? = some ti) :
    z = w ∧ event = none ∧ x = .word32 v ∧
    ∃ u',
      InObject h am s t ∧ InObject h am u u' ∧
      Shares (Mine start s) t.memory u'.memory ∧ u'.FrontierInvariant ∧
      ∀ tail, Wasm.TerminatesWith env module inc st (.i32 (UInt32.ofNat v.value) :: tail)
        (fun final values => values = tail ∧
          ∃ mem, final = { st with mem := mem } ∧ ResidentMemoryRel u' mem ∧
            FirTalos.ResidentIncrement.SameTail st.mem mem) := by
  have heapRel : HeapRel tables h s am := MemRel.heap rel
  have free : Free s.released h s am := by simpa [MemRel] using rel.2
  simp only [arrayAnswer, Option.map_none] at answer
  split at answer
  case h_2 => cases answer
  next t' incS =>
  simp only [TargetReply.ok.injEq] at answer
  obtain ⟨rfl, rfl, rfl, rfl⟩ := answer
  cases val with
  | tagged n p =>
    have noHeap : (Word32.encodeImmediate n p).classify ≠ .heap := by simp
    have hEqS : t' = s := increment_same noHeap incS
    subst hEqS
    have incU : incrementReference u (Word32.encodeImmediate n p) 1 true = .ok u := by
      simp [incrementReference, pure, Except.pure]
    have hExact : ∀ hdr, u.readLiveHeader (Word32.encodeImmediate n p) = .ok hdr →
        hdr.ExactWords u.memory (Word32.encodeImmediate n p) :=
      fun hdr readU => view.exactWords free (.inl noHeap) heapRel readU
    refine ⟨rfl, rfl, rfl, u, ⟨rfl, rfl, rfl, .inl rfl⟩, ⟨rfl, rfl, rfl, .inl rfl⟩,
      fun p own => view.bytes p own.1 own.2, view.frontier, fun tail =>
        incrementOnce_same_runs incSame once_ notImport found memory hExact incU⟩
  | erased =>
    have hCls : Word32.zero.classify = .sentinel := by decide
    have noHeap : Word32.zero.classify ≠ .heap := by rw [hCls]; decide
    have hEqS : t' = s := increment_same noHeap incS
    subst hEqS
    have incU : incrementReference u Word32.zero 1 true = .ok u := by
      simp [incrementReference, hCls, pure, Except.pure]
    have hExact : ∀ hdr, u.readLiveHeader Word32.zero = .ok hdr →
        hdr.ExactWords u.memory Word32.zero :=
      fun hdr readU => view.exactWords free (.inl noHeap) heapRel readU
    refine ⟨rfl, rfl, rfl, u, ⟨rfl, rfl, rfl, .inl rfl⟩, ⟨rfl, rfl, rfl, .inl rfl⟩,
      fun p own => view.bytes p own.1 own.2, view.frontier, fun tail =>
        incrementOnce_same_runs incSame once_ notImport found memory hExact incU⟩
  | heap l _ map hCls =>
    obtain ⟨c, cell, isLive⟩ := liveV l rfl
    have hExact : ∀ hdr, u.readLiveHeader v = .ok hdr → hdr.ExactWords u.memory v :=
      fun hdr readU => view.exactWords free (.inr ⟨l, c, cell, isLive, map⟩) heapRel readU
    obtain ⟨hdr, readS, _⟩ := heapRel.at_live cell isLive map
    have readU := view.sameHeader free.blocks cell isLive map readS
    have facts := MemoryState.PrefixExtension.readLiveHeader_facts s v hdr readS
    obtain ⟨write, spec⟩ := writes_increment (a := v) (amount := 1) (check := true) hdr facts.2.2.2.1
    obtain ⟨inside, rS, wroteS, rfl⟩ := spec readS incS
    obtain ⟨rU, wroteU, one, two, shares, valid⟩ :=
      view.write heapRel free.blocks cell isLive map readS inside wroteS
    have incU : incrementReference u v 1 true = .ok { u with memory := rU } := by
      have hRelU := view.heapRel heapRel free.blocks
      have hObj : SpecObjectRel am v (.object (.heap l)) := .heap l v map hCls
      have hRet : Spec.retains h (.object (.heap l)) 1 true =
          .ok (h.setIfInBounds l (c.retain 1)) := by
        rw [retains_cell, cell]; simp [isLive]
      obtain ⟨u', incU', _⟩ := hRelU.inc_value_with CountStable.trivial True.intro hObj hRet
      obtain ⟨_, rU', wroteU', rfl⟩ := spec readU incU'
      cases wroteU.symm.trans wroteU'
      exact incU'
    refine ⟨rfl, rfl, rfl, { u with memory := rU }, one, two, shares, valid, fun tail =>
      incrementOnce_same_runs incSame once_ notImport found memory hExact incU⟩
  | _ => cases objV

/-! ## Section 3: `LargeLiveCall`, `RetainingStore`, and `arrayHost` frame lemmas -/

/-- `LiveCall` strengthened with `LargeNaturals h` (satisfied at every `HeapWF` state via
`ResidentArrayReads.largeNaturals`), needed for `Nat`-indexed array reads (`Array.getInternal*`). -/
def LargeLiveCall (m : Spec.Module) (tables : ClosureTables) (n : Name)
    (args : Array ConcreteValue) (s : MemoryState) : Prop :=
  ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (am : AddrMap),
    n = q.name ∧ q.wellFormed m ∧ LiveArgs h q.args ∧ LargeNaturals h ∧
    MemRel true tables h s am ∧ TraceRel (SpecValueRel am) args q.args

noncomputable def largeLiveTarget (m : Spec.Module) (tables : ClosureTables)
    (tgt : TargetOracle) : TargetOracle := by
  classical
  exact fun n args s w =>
    if LargeLiveCall m tables n args s then tgt n args s w
    else .refuse "no related canonical live arguments"

theorem LargeLiveCall.toLiveCall {m : Spec.Module} {tables : ClosureTables}
    {n : Name} {args : Array ConcreteValue} {s : MemoryState}
    (h : LargeLiveCall m tables n args s) : LiveCall m tables n args s := by
  obtain ⟨q, hp, am, rfl, wf, live, _, mem, vals⟩ := h
  exact ⟨q, hp, am, rfl, wf, live, mem, vals⟩

theorem call_of_largeLive {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {req : ConcreteExternalRequest} {rt : ConcreteRuntimeState}
    {resp : ConcreteExternalResponse}
    (ok : (hostedServices.externals (largeLiveTarget m tables tgt)).call req rt = .ok resp) :
    (hostedServices.externals tgt).call req rt = .ok resp := by
  cases panic : req.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using ok
  | false =>
    by_cases pass : LargeLiveCall m tables req.name (req.args.map ConcreteValue.ofLaneValue) rt.heap
    · simpa only [hostedServices, panic, ExternalOracleReply, largeLiveTarget, pass, ↓reduceIte] using ok
    · simp [hostedServices, panic, ExternalOracleReply, largeLiveTarget, pass] at ok

theorem largeLive_observe_none {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {e : ConcreteExternalEvent} (silent : hostedServices.observe tgt e = none) :
    hostedServices.observe (largeLiveTarget m tables tgt) e = none := by
  cases panic : e.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using silent
  | false =>
    by_cases pass : LargeLiveCall m tables e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore
    · simpa only [hostedServices, panic, largeLiveTarget, pass, ↓reduceIte] using silent
    · simp [hostedServices, panic, largeLiveTarget, pass]

theorem largeLive_cursorGrow {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {Ext : Name → Prop} (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt)) :
    ExternalCallCursorGrow Ext (hostedServices.externals (largeLiveTarget m tables tgt)) :=
  fun member ok => grows member (call_of_largeLive ok)

theorem largeLive_of_return {m : Spec.Module} {tables : ClosureTables} {tgt : TargetOracle}
    {a a' : Wasm.Store Host} {op : ExternalOperation} {kind : AbiKind}
    {args vs : List Wasm.Value} {lanes : List LaneValue}
    (pinned : a.host.externals = hostedServices.externals (largeLiveTarget m tables tgt))
    (ordinary : op.isPanicCore = false)
    (decoded : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    LargeLiveCall m tables op.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap := by
  by_contra bad
  have refused : a.host.externals.call (concreteExternalRequest op kind lanes.toArray)
      a.host.runtime =
      .error (.source (.externalFailure op.name "no related canonical live arguments")) := by
    rw [pinned]
    simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
      ↓reduceIte, ExternalOracleReply, largeLiveTarget, bad]
  simp [externalFn, externalStep, decoded, ConcreteExternalImpl.invoke, refused, trap] at ran

theorem array_largeReadFault {mod : Spec.Module} {tables : ClosureTables}
    {start g : Nat} {R : Wasm.Store Host → Wasm.Store Unit → Prop}
    {ends : Wasm.Store Host → Prop} {op : ExternalOperation} {kind : AbiKind}
    (store : ScalarStore (largeLiveTarget mod tables (arrayHost mod)) start g R ends)
    (ordinary : op.isPanicCore = false) :
    ReadFault R ends (externalFn op kind) := by
  apply store.readFault ordinary
  intro xs s w witness
  unfold largeLiveTarget
  split
  · exact arrayHost_not_exhausted mod _ _ _ _ _
  · exact fun bad => by cases bad

/-- Generalization of `arraySize_liveCall_response_of_return` to ANY ordinary `arrayHost` operation
on `liveTarget`. -/
theorem arrayRead_liveCall_response_of_return
    {m : Spec.Module} {tables : ClosureTables} {decl : Name}
    {a a' : Wasm.Store Host} {op : ExternalOperation} {kind : AbiKind}
    {args vs : List Wasm.Value}
    (pinned : a.host.externals = hostedServices.externals (liveTarget m tables (arrayHost m)))
    (name : op.name = decl) (ordinary : op.isPanicCore = false)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    ∃ (lanes : List LaneValue) (x : ConcreteValue) (heap : MemoryState)
      (world : Nat) (obs : Option Observed) (ev : ConcreteExternalEvent),
      decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes ∧
      arrayHost m decl (lanes.map ConcreteValue.ofLaneValue).toArray
        a.host.runtime.heap a.host.runtime.world = .ok x heap world obs ∧
      LiveCall m tables decl (lanes.map ConcreteValue.ofLaneValue).toArray
        a.host.runtime.heap ∧
      ev = (concreteExternalRequest op kind lanes.toArray).event
        a.host.runtime.heap a.host.runtime.world x.toLaneValue world ∧
      a' = replaceRuntime a (a.host.runtime.applyExternalResponse
        (concreteExternalRequest op kind lanes.toArray)
        { value := x.toLaneValue, heap, world }) ∧
      vs = [physicalOfLane x.toLaneValue] := by
  have ret := ran
  change externalStep op kind a args = .Return vs a' at ret
  unfold externalStep at ret
  cases decoded : decodePhysicalLanes 0 op.signature.params.toList args with
  | error failure => simp only [decoded] at ret; cases ret
  | ok lanes =>
    rw [decoded] at ret
    let req := concreteExternalRequest op kind lanes.toArray
    cases called : a.host.externals.call req a.host.runtime with
    | error failure => simp [ConcreteExternalImpl.invoke, req, called] at ret; cases ret
    | ok response =>
      have callGuarded :
          (hostedServices.externals (liveTarget m tables (arrayHost m))).call req a.host.runtime =
            .ok response := by rw [← pinned]; exact called
      have hPlain := call_of_live (tgt := arrayHost m) callGuarded
      simp [hostedServices, ExternalOracleReply, req, concreteExternalRequest, ordinary] at hPlain
      have targetAnswer :
          ∃ x : ConcreteValue, ∃ heap : MemoryState, ∃ world : Nat, ∃ obs : Option Observed,
            arrayHost m op.name (lanes.map ConcreteValue.ofLaneValue).toArray
              a.host.runtime.heap a.host.runtime.world = .ok x heap world obs ∧
            response = { value := x.toLaneValue, heap, world } := by
        cases answer : arrayHost m op.name (lanes.map ConcreteValue.ofLaneValue).toArray
            a.host.runtime.heap a.host.runtime.world with
        | ok x heap world obs =>
          rw [answer] at hPlain; simp only [Except.ok.injEq] at hPlain
          exact ⟨x, heap, world, obs, rfl, hPlain.symm⟩
        | refuse _ | panic _ | exhausted _ => simp [answer] at hPlain
      obtain ⟨x, heap, world, obs, answer, rfl⟩ := targetAnswer
      have laneMatches : (x.toLaneValue.valueType == kind.valueType) = true := by
        cases condition : (x.toLaneValue.valueType == kind.valueType) with
        | false => simp [ConcreteExternalImpl.invoke, req, called, condition] at ret; cases ret
        | true => rfl
      have expected := externalFn_invoke_of_oracle_success op kind a args lanes
        x heap world decoded called laneMatches
      injection ran.symm.trans expected with values store
      have live : LiveCall m tables decl
          (lanes.map ConcreteValue.ofLaneValue).toArray a.host.runtime.heap := by
        simpa [name] using live_of_return (tgt := arrayHost m) pinned ordinary decoded ran
      refine ⟨lanes, x, heap, world, obs,
        (concreteExternalRequest op kind lanes.toArray).event
          a.host.runtime.heap a.host.runtime.world x.toLaneValue world,
        rfl, (by simpa [name] using answer), live, rfl, by simpa [req] using store, by simpa using values⟩

/-- `largeLiveTarget` counterpart of `arrayRead_liveCall_response_of_return`. -/
theorem arrayRead_largeLiveCall_response_of_return
    {m : Spec.Module} {tables : ClosureTables} {decl : Name}
    {a a' : Wasm.Store Host} {op : ExternalOperation} {kind : AbiKind}
    {args vs : List Wasm.Value}
    (pinned : a.host.externals = hostedServices.externals (largeLiveTarget m tables (arrayHost m)))
    (name : op.name = decl) (ordinary : op.isPanicCore = false)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    ∃ (lanes : List LaneValue) (x : ConcreteValue) (heap : MemoryState)
      (world : Nat) (obs : Option Observed) (ev : ConcreteExternalEvent),
      decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes ∧
      arrayHost m decl (lanes.map ConcreteValue.ofLaneValue).toArray
        a.host.runtime.heap a.host.runtime.world = .ok x heap world obs ∧
      LargeLiveCall m tables decl (lanes.map ConcreteValue.ofLaneValue).toArray
        a.host.runtime.heap ∧
      ev = (concreteExternalRequest op kind lanes.toArray).event
        a.host.runtime.heap a.host.runtime.world x.toLaneValue world ∧
      a' = replaceRuntime a (a.host.runtime.applyExternalResponse
        (concreteExternalRequest op kind lanes.toArray)
        { value := x.toLaneValue, heap, world }) ∧
      vs = [physicalOfLane x.toLaneValue] := by
  have ret := ran
  change externalStep op kind a args = .Return vs a' at ret
  unfold externalStep at ret
  cases decoded : decodePhysicalLanes 0 op.signature.params.toList args with
  | error failure => simp only [decoded] at ret; cases ret
  | ok lanes =>
    rw [decoded] at ret
    let req := concreteExternalRequest op kind lanes.toArray
    cases called : a.host.externals.call req a.host.runtime with
    | error failure => simp [ConcreteExternalImpl.invoke, req, called] at ret; cases ret
    | ok response =>
      have callGuarded :
          (hostedServices.externals (largeLiveTarget m tables (arrayHost m))).call req a.host.runtime =
            .ok response := by rw [← pinned]; exact called
      have hPlain := call_of_largeLive (tgt := arrayHost m) callGuarded
      simp [hostedServices, ExternalOracleReply, req, concreteExternalRequest, ordinary] at hPlain
      have targetAnswer :
          ∃ x : ConcreteValue, ∃ heap : MemoryState, ∃ world : Nat, ∃ obs : Option Observed,
            arrayHost m op.name (lanes.map ConcreteValue.ofLaneValue).toArray
              a.host.runtime.heap a.host.runtime.world = .ok x heap world obs ∧
            response = { value := x.toLaneValue, heap, world } := by
        cases answer : arrayHost m op.name (lanes.map ConcreteValue.ofLaneValue).toArray
            a.host.runtime.heap a.host.runtime.world with
        | ok x heap world obs =>
          rw [answer] at hPlain; simp only [Except.ok.injEq] at hPlain
          exact ⟨x, heap, world, obs, rfl, hPlain.symm⟩
        | refuse _ | panic _ | exhausted _ => simp [answer] at hPlain
      obtain ⟨x, heap, world, obs, answer, rfl⟩ := targetAnswer
      have laneMatches : (x.toLaneValue.valueType == kind.valueType) = true := by
        cases condition : (x.toLaneValue.valueType == kind.valueType) with
        | false => simp [ConcreteExternalImpl.invoke, req, called, condition] at ret; cases ret
        | true => rfl
      have expected := externalFn_invoke_of_oracle_success op kind a args lanes
        x heap world decoded called laneMatches
      injection ran.symm.trans expected with values store
      have live : LargeLiveCall m tables decl
          (lanes.map ConcreteValue.ofLaneValue).toArray a.host.runtime.heap := by
        simpa [name] using largeLive_of_return (tgt := arrayHost m) pinned ordinary decoded ran
      refine ⟨lanes, x, heap, world, obs,
        (concreteExternalRequest op kind lanes.toArray).event
          a.host.runtime.heap a.host.runtime.world x.toLaneValue world,
        rfl, (by simpa [name] using answer), live, rfl, by simpa [req] using store, by simpa using values⟩

/-- Frame & non-allocation guarantee: `arrayHost` NEVER advances `heapCursor` on ANY array read
(neither borrowed nor owned — `incrementReference` updates refCounts strictly in-place). -/
theorem arrayHost_cursor_unchanged {m : Spec.Module} {name : Name} {args : Array ConcreteValue}
    {s t : MemoryState} {w z : Nat} {x : ConcreteValue} {obs : Option Observed}
    (ok : arrayHost m name args s w = .ok x t z obs) :
    t.heapCursor = s.heapCursor ∧ z = w := by
  unfold arrayHost at ok
  split at ok
  · cases ok
  split at ok
  case isFalse => cases ok
  split at ok
  · cases ok
  split at ok
  case isFalse => cases ok
  next r _ _ =>
  cases r with
  | count n word =>
    cases word with
    | true => simp [arrayAnswer] at ok; obtain ⟨_, rfl, rfl, _⟩ := ok; exact ⟨rfl, rfl⟩
    | false =>
      simp only [arrayAnswer] at ok
      split at ok
      · injection ok with _ hT hZ _; exact ⟨congrArg MemoryState.heapCursor hT.symm, hZ.symm⟩
      · cases ok
  | item loan v rep =>
    cases loan with
    | true => simp [arrayAnswer] at ok; obtain ⟨_, rfl, rfl, _⟩ := ok; exact ⟨rfl, rfl⟩
    | false =>
      cases v with
      | word32 a =>
        simp only [arrayAnswer] at ok
        cases inc : incrementReference s a 1 true with
        | error _ => rw [inc] at ok; cases ok
        | ok s' =>
          rw [inc] at ok
          injection ok with _ hT hZ _
          subst hT hZ
          have hCur : s'.heapCursor = s.heapCursor := by
            unfold incrementReference at inc
            split at inc
            · split at inc <;> cases inc; rfl
            · cases read : liftMemory (s.readLiveHeader a) with
              | error _ => simp [read, bind, Except.bind] at inc
              | ok hdr =>
                simp only [read, bind, Except.bind] at inc
                split at inc
                · split at inc <;> cases inc; rfl
                · split at inc
                  · cases inc; rfl
                  · split at inc <;>
                    · unfold writeLiveHeader at inc
                      simp only [bind, Except.bind, pure, Except.pure] at inc
                      split at inc
                      · cases inc
                      · cases inc; rfl
            · split at inc <;> cases inc; rfl
            · cases inc
          exact ⟨hCur, rfl⟩
      | _ => simp [arrayAnswer] at ok

/-- Store interface for retaining (RC-incrementing, non-allocating) external helpers such as
`Array.uget` and `Array.getInternal`: extends `ScalarStore` with `Writing.replace` so an in-place
header RC increment + silent trace event preserves `R`. -/
structure RetainingStore (tgt : TargetOracle) (start g : Nat)
    (R : Wasm.Store Host → Wasm.Store Unit → Prop) (ends : Wasm.Store Host → Prop) : Prop
    extends ScalarStore tgt start g R ends where
  base : heapBase ≤ start
  replace : ∀ {a b s' mem}, R a b → NoAlloc start a.host.runtime.heap s' b.mem mem →
    StoreView start g (replaceHeap a s') { b with mem := mem } →
    R (replaceHeap a s') { b with mem := mem }

/-- Apply both the in-place RC heap update and the silent external response trace push. -/
theorem RetainingStore.retainResponse {tgt : TargetOracle} {start g : Nat}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    (store : RetainingStore tgt start g R ends)
    {a : Wasm.Store Host} {b : Wasm.Store Unit} {s' : MemoryState} {mem : Wasm.Mem}
    {q : ConcreteExternalRequest} {r : ConcreteExternalResponse}
    (rel : R a b)
    (quiet : NoAlloc start a.host.runtime.heap s' b.mem mem)
    (view' : StoreView start g (replaceHeap a s') { b with mem := mem })
    (heap : r.heap = s') (clock : r.world = a.host.runtime.world)
    (hidden : hostedServices.observe tgt
      (q.event a.host.runtime.heap a.host.runtime.world r.value r.world) = none) :
    R (replaceRuntime a (a.host.runtime.applyExternalResponse q r)) { b with mem := mem } := by
  have rel1 : R (replaceHeap a s') { b with mem := mem } := store.replace rel quiet view'
  have rel2 := store.silent rel1 hidden
  have eqStore :
      replaceRuntime (replaceHeap a s')
        { (replaceHeap a s').host.runtime with
          trace := (replaceHeap a s').host.runtime.trace.push
            (q.event a.host.runtime.heap a.host.runtime.world r.value r.world) } =
      replaceRuntime a (a.host.runtime.applyExternalResponse q r) := by
    simp only [replaceRuntime, replaceHeap, clearFailure,
      ConcreteRuntimeState.applyExternalResponse, heap, clock]
  rwa [eqStore] at rel2

/-- `RetainingStore` instance for `HostedStoreRel` (exact target of the joint binary theorem). -/
theorem retainingStore_resident {tgt : TargetOracle} {n : Wasm.Module} {T : Table}
    {start g world : Nat} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hLowCongr : LowCongr start (ReportImage n (hostedServices.observe tgt))) :
    RetainingStore tgt start g (Pinned (hostedServices.externals tgt)
      (HostedStoreRel n T start g world dispatch descriptors
        (ReportImage n (hostedServices.observe tgt)))) HostedExhausted where
  toScalarStore := scalarStore_resident
  base := hStartBase
  replace rel quiet view' :=
    ⟨(hostedStoreRel_writing hStartBase hLowCongr).replace rel.1 quiet view', rel.2⟩

/-- `RetainingStore` instance for `RoomStore` (exact headroom store of the joint binary theorem). -/
theorem retainingStore_room {tgt : TargetOracle} {n : Wasm.Module} {T : Table}
    {start g world : Nat} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHeaderRoom : ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFits : start ≤ UInt32.size) :
    RetainingStore tgt start g (Pinned (hostedServices.externals tgt)
      (RoomStore n T start g world dispatch descriptors)) (fun _ => False) where
  toScalarStore := scalarStore_room
  base := hStartBase
  replace rel quiet view' :=
    ⟨(roomWriting hStartBase hLow hHeaderRoom hHigh hFits).replace rel.1 quiet view', rel.2⟩

/-- Local proof obligation for a retaining external helper calling `fir_inc_once`. -/
def RetainingHelperOperation (art : BinaryArtifact) (hosted : HostedArtifact)
    (tgt : TargetOracle) (name : Name) (l : Nat) (helper : Fir.Wasm.Function) : Prop :=
  ∀ {rows decoded hosts},
    Decoded art.linked art.bytes rows decoded → hosted.symbolic = art.source →
    resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts →
    ∀ {imp} (srcImp : Fir.Wasm.Import),
      hosted.symbolic.imports[l]? = some srcImp →
      hosted.adapted.wasmModule.imports[l]? = some imp →
      srcImp.key = .external name →
      ∀ {i inc actual incActual adapted incAdapted},
        Same helper actual →
        FirTalos.function art.linked actual = .ok adapted →
        (translated art.linked rows).funcs[i]? = some adapted →
        FirTalos.callIndex? art.linked (.declaration incrementOnceName) = some inc →
        Same once incActual →
        FirTalos.function art.linked incActual = .ok incAdapted →
        (translated art.linked rows).funcs[inc]? = some incAdapted →
        ∀ {g}, Linker.HeapStart art.linked g →
        ∀ {R ends}, RetainingStore tgt (linkedReportFinish art.linked) g R ends →
        ∀ {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
          {z : FirTalos.Linking.Shape},
          Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends
            z l [.call i]

/-! ## Section 4: `Operation`, `ScalarHelperOperation`, `RetainingHelperOperation`, and source imports -/

/-! ### 4A. `Array.usize` -/

theorem arrayUsize_operation
    {mod : Spec.Module} {tables : ClosureTables} {op : ExternalOperation} {kind : AbiKind}
    {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {z : FirTalos.Linking.Shape} {l i g start : Nat} {imp : Wasm.ImportDecl}
    {sm : Fir.Wasm.Module} {helper actual : Fir.Wasm.Function} {tf : Wasm.Function}
    (name : op.name = `Array.usize) (ordinary : op.isPanicCore = false)
    (store : ScalarStore (liveTarget mod tables (arrayHost mod)) start g R ends)
    (base : heapBase ≤ start)
    (row : helper = ResidentArray.usizeFunction ∨ helper = trustedUsizer)
    (same : Same helper actual)
    (adapted : FirTalos.function sm actual = .ok tf)
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[l]? = some imp) (results : imp.results.length = 1)
    (host : env.funcs[l]? = some (externalFn op kind))
    (fault : ReadFault R ends (externalFn op kind)) :
    Operation m n env R view full ends z l [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  obtain ⟨lanes, x, out, world, obs, ev, decoded, ans, ok, rfl, rfl, rfl⟩ :=
    arrayRead_liveCall_response_of_return (store.pinned rel) name ordinary ran
  obtain ⟨q, h, am, eq, wf, live, mem, vals⟩ := ok
  obtain ⟨resident, memory, mirror⟩ := store.mirror rel
  have ne : n.imports[i]? = none := by rw [closed]; rfl
  have body : n.funcs[i - n.imports.length]? = some tf := by rw [closed]; exact found
  have runs : ∀ {w : UInt32} {hdr : Header} {erased : Wasm.Value},
      HeaderAt b.mem w hdr → ArrayHeader w hdr →
      Wasm.TerminatesWith {} n i b (.i32 w :: erased :: tail)
        (fun final values => final = b ∧ values = .i32 hdr.aux1 :: tail) := by
    rcases row with rfl | rfl
    · exact fun head valid => usize_runs (arrayUsize_adapted_of_same same adapted) ne body head valid
    · exact fun head _ => trustedUsize_runs (trustedUsize_adapted_of_same same adapted) ne body head
  have ans' := ans; rw [eq] at ans'
  obtain ⟨rfl, rfl, rfl, erased, w, v, xs, rfl, run⟩ :=
    usize_runs_mirrored (st := b) (env := {}) (module := n) (idx := i) (tail := tail)
      eq.symm wf mem live mirror base memory vals ans' runs
  have stack := physical_args_of_decode decoded
  simp only [Array.toList_map] at stack
  simp only at xs; rw [xs] at stack; subst args
  obtain ⟨fuel, all⟩ := run (physicalOfLane erased.toLaneValue)
  refine ⟨fuel, fun k ge => ?_⟩
  obtain ⟨values, final, exec, unchanged, value⟩ := all k ge
  subst final
  refine ⟨values, b, exec, by rw [results, value]; rfl, ?_⟩
  refine store.response rel rfl rfl (live_observe_none ?_)
  simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest, ordinary,
    Bool.false_eq_true, ↓reduceIte, name, List.map_toArray, ans]

def usizeImport (imp : Fir.Wasm.Import) : Bool :=
  match imp.key with
  | .external n =>
    if n == `Array.usize then
      imp.signature.results.size == 1 && imp.externalTypes?.any (fun t => !t.isPanicCore)
    else true
  | .runtime _ => true

theorem usize_helper_operation
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    {mod : Spec.Module} {tables : ClosureTables} {l : Nat} {helper : Fir.Wasm.Function}
    (row : helper = ResidentArray.usizeFunction ∨ helper = trustedUsizer)
    (checked : art.source.imports.all usizeImport = true) :
    ScalarHelperOperation art hosted (liveTarget mod tables (arrayHost mod)) `Array.usize l helper := by
  intro rows decoded hosts d same resolved imp srcImp orig impAt key i actual adapted
    sameFn adapt func g heap R ends store V view full z
  have mem : srcImp ∈ art.source.imports := same ▸ Array.mem_of_getElem? orig
  have ok := Array.all_eq_true_iff_forall_mem.mp checked srcImp mem
  obtain ⟨types, kind, host, metadata, results, _, hostAt, fn⟩ :=
    resolveHostsIn_external_at resolved orig key
  simp only [usizeImport, key, beq_self_eq_true, ↓reduceIte, metadata, Option.any_some,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  have len : imp.results.length = 1 := by
    have imports := (Linker.rows hosted.adaptedFromSource).imports
    rw [imports, List.getElem?_map, Array.getElem?_toList, orig] at impAt
    rw [← Option.some.inj impAt]
    simpa [FirTalos.importDecl] using ok.1
  cases kind with
  | none => have bad := ok.1; rw [results] at bad; cases bad
  | some k =>
    let op : ExternalOperation := {
      name := `Array.usize, paramTypes := types.params, resultType := types.result,
      signature := srcImp.signature, isPanicCore := types.isPanicCore }
    have hostFn : hosts.env.funcs[l]? = some (externalFn op k) := by
      simp [op, FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt, fn]
    have base : heapBase ≤ linkedReportFinish art.linked := by rw [heap.finish]; decide
    exact arrayUsize_operation (op := op) rfl ok.2 store base row sameFn adapt
      (by simp [translated, d.closed]) (FirTalos.ExecSteps.functions_fit d.translated)
      func impAt len hostFn (array_readFault (op := op) store ok.2)

theorem usizeImport_of_source {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : ∀ d attr, mod.program.findDecl? `Array.usize = some d →
      d.value = .extern attr → Spec.isPanicCore `Array.usize attr = false ∧
      ImpureType.ofExpr? d.type = some (.scalar .usize)) :
    art.source.imports.all usizeImport = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro imp mem; unfold usizeImport
  cases key : imp.key with
  | runtime => rfl
  | external n =>
    by_cases hit : n = `Array.usize
    · subst n
      obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key accepted compiled mem key
      obtain ⟨ordinary, ret⟩ := typed d attr found ext
      obtain ⟨id, metadata, _⟩ := externalImport_metadata imported
      have name : d.name = `Array.usize := by rw [key] at id; exact (ImportKey.external.inj id).symm
      have kinds := externalImport_resultKinds imported
      unfold resultKinds at kinds
      rw [abiKind?_eq_impureType_ofExpr? d.type _ ret] at kinds
      have out : imp.signature.results = #[.usize] := (Except.ok.inj kinds).symm
      simp [metadata, ext, name, ordinary, out]
    · simp [hit]

/-! ### 4B. `Array.ugetBorrowed` -/

theorem arrayUgetBorrowed_operation
    {mod : Spec.Module} {tables : ClosureTables} {op : ExternalOperation} {kind : AbiKind}
    {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {z : FirTalos.Linking.Shape} {l i g start : Nat} {imp : Wasm.ImportDecl}
    {sm : Fir.Wasm.Module} {helper actual : Fir.Wasm.Function} {tf : Wasm.Function}
    (name : op.name = `Array.ugetBorrowed) (ordinary : op.isPanicCore = false)
    (indexParam : ∀ d, mod.program.findDecl? `Array.ugetBorrowed = some d →
      d.params.toList[2]?.map paramType = some (.scalar .usize))
    (store : ScalarStore (liveTarget mod tables (arrayHost mod)) start g R ends)
    (base : heapBase ≤ start)
    (row : helper = borrowed ∨ helper = trustedUgetBorrowed)
    (same : Same helper actual)
    (adapted : FirTalos.function sm actual = .ok tf)
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[l]? = some imp) (results : imp.results.length = 1)
    (host : env.funcs[l]? = some (externalFn op kind))
    (fault : ReadFault R ends (externalFn op kind)) :
    Operation m n env R view full ends z l [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  obtain ⟨lanes, x, out, world, obs, ev, decoded, ans, ok, rfl, rfl, rfl⟩ :=
    arrayRead_liveCall_response_of_return (store.pinned rel) name ordinary ran
  obtain ⟨q, h, am, eq, wf, live, mem, vals⟩ := ok
  obtain ⟨resident, memory, mirror⟩ := store.mirror rel
  have ne : n.imports[i]? = none := by rw [closed]; rfl
  have body : n.funcs[i - n.imports.length]? = some tf := by rw [closed]; exact found
  have hIdx : q.params.toList[2]?.map paramType = some (.scalar .usize) := by
    obtain ⟨_, d, decl, _, paramsEq, _⟩ := wf
    rw [← eq] at decl
    rw [paramsEq]
    exact indexParam d decl
  have runs : ∀ {w idxW : UInt32} {hdr : Header} {erased proof : Wasm.Value},
      HeaderAt b.mem w hdr → ArrayHeader w hdr → idxW < hdr.aux1 →
      (ResidentArray.elementAddressWord w idxW).toNat + 4 ≤ b.mem.pages * wasmPageBytes →
      Wasm.TerminatesWith {} n i b (proof :: .i32 idxW :: .i32 w :: erased :: tail)
        (fun final values => final = b ∧
          values = .i32 (b.mem.read32 (ResidentArray.elementAddressWord w idxW)) :: tail) := by
    rcases row with rfl | rfl
    · exact fun head valid lt bd => uget_runs (ugetBorrowed_adapted_of_same same adapted) ne body head valid lt bd
    · exact fun _ _ _ bd => trustedUgetBorrowed_runs (trustedUgetBorrowed_adapted_of_same same adapted) ne body bd
  have ans' := ans; rw [eq] at ans'
  obtain ⟨rfl, rfl, rfl, erased, w, idxW, proof, v, xs, rfl, run⟩ :=
    ugetBorrowed_runs_mirrored (st := b) (env := {}) (module := n) (idx := i) (tail := tail)
      eq.symm hIdx wf mem live mirror base memory vals ans' runs
  have stack := physical_args_of_decode decoded
  simp only [Array.toList_map] at stack
  simp only at xs; rw [xs] at stack; subst args
  obtain ⟨fuel, all⟩ := run (physicalOfLane erased.toLaneValue) (physicalOfLane proof.toLaneValue)
  refine ⟨fuel, fun k ge => ?_⟩
  obtain ⟨values, final, exec, unchanged, value⟩ := all k ge
  subst final
  refine ⟨values, b, exec, by rw [results, value]; rfl, ?_⟩
  refine store.response rel rfl rfl (live_observe_none ?_)
  simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest, ordinary,
    Bool.false_eq_true, ↓reduceIte, name, List.map_toArray, ans]

def ugetBorrowedImport (imp : Fir.Wasm.Import) : Bool :=
  match imp.key with
  | .external n =>
    if n == `Array.ugetBorrowed then
      imp.signature.results.size == 1 && imp.externalTypes?.any (fun t => !t.isPanicCore)
    else true
  | .runtime _ => true

theorem ugetBorrowed_helper_operation
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    {mod : Spec.Module} {tables : ClosureTables} {l : Nat} {helper : Fir.Wasm.Function}
    (row : helper = borrowed ∨ helper = trustedUgetBorrowed)
    (indexParam : ∀ d, mod.program.findDecl? `Array.ugetBorrowed = some d →
      d.params.toList[2]?.map paramType = some (.scalar .usize))
    (checked : art.source.imports.all ugetBorrowedImport = true) :
    ScalarHelperOperation art hosted (liveTarget mod tables (arrayHost mod)) `Array.ugetBorrowed l helper := by
  intro rows decoded hosts d same resolved imp srcImp orig impAt key i actual adapted
    sameFn adapt func g heap R ends store V view full z
  have mem : srcImp ∈ art.source.imports := same ▸ Array.mem_of_getElem? orig
  have ok := Array.all_eq_true_iff_forall_mem.mp checked srcImp mem
  obtain ⟨types, kind, host, metadata, results, _, hostAt, fn⟩ :=
    resolveHostsIn_external_at resolved orig key
  simp only [ugetBorrowedImport, key, beq_self_eq_true, ↓reduceIte, metadata, Option.any_some,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  have len : imp.results.length = 1 := by
    have imports := (Linker.rows hosted.adaptedFromSource).imports
    rw [imports, List.getElem?_map, Array.getElem?_toList, orig] at impAt
    rw [← Option.some.inj impAt]
    simpa [FirTalos.importDecl] using ok.1
  cases kind with
  | none => have bad := ok.1; rw [results] at bad; cases bad
  | some k =>
    let op : ExternalOperation := {
      name := `Array.ugetBorrowed, paramTypes := types.params, resultType := types.result,
      signature := srcImp.signature, isPanicCore := types.isPanicCore }
    have hostFn : hosts.env.funcs[l]? = some (externalFn op k) := by
      simp [op, FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt, fn]
    have base : heapBase ≤ linkedReportFinish art.linked := by rw [heap.finish]; decide
    exact arrayUgetBorrowed_operation (op := op) rfl ok.2 indexParam store base row sameFn adapt
      (by simp [translated, d.closed]) (FirTalos.ExecSteps.functions_fit d.translated)
      func impAt len hostFn (array_readFault (op := op) store ok.2)

theorem ugetBorrowedImport_of_source {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : ∀ d attr, mod.program.findDecl? `Array.ugetBorrowed = some d →
      d.value = .extern attr → Spec.isPanicCore `Array.ugetBorrowed attr = false ∧
      ImpureType.ofExpr? d.type = some .tobject) :
    art.source.imports.all ugetBorrowedImport = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro imp mem; unfold ugetBorrowedImport
  cases key : imp.key with
  | runtime => rfl
  | external n =>
    by_cases hit : n = `Array.ugetBorrowed
    · subst n
      obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key accepted compiled mem key
      obtain ⟨ordinary, ret⟩ := typed d attr found ext
      obtain ⟨id, metadata, _⟩ := externalImport_metadata imported
      have name : d.name = `Array.ugetBorrowed := by rw [key] at id; exact (ImportKey.external.inj id).symm
      have kinds := externalImport_resultKinds imported
      unfold resultKinds at kinds
      rw [abiKind?_eq_impureType_ofExpr? d.type _ ret] at kinds
      have out : imp.signature.results = #[.tobject] := (Except.ok.inj kinds).symm
      simp [metadata, ext, name, ordinary, out]
    · simp [hit]

/-! ### 4C. `Array.getInternalBorrowed` (trusted zero-callee helper) -/

theorem arrayGetInternalBorrowed_operation
    {mod : Spec.Module} {tables : ClosureTables} {op : ExternalOperation} {kind : AbiKind}
    {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {z : FirTalos.Linking.Shape} {l i g start : Nat} {imp : Wasm.ImportDecl}
    {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function} {tf : Wasm.Function}
    (name : op.name = `Array.getInternalBorrowed) (ordinary : op.isPanicCore = false)
    (indexParam : ∀ d, mod.program.findDecl? `Array.getInternalBorrowed = some d →
      d.params.toList[2]?.map paramType = some .tobject)
    (store : ScalarStore (largeLiveTarget mod tables (arrayHost mod)) start g R ends)
    (base : heapBase ≤ start)
    (same : Same trustedGetBorrowed actual)
    (adapted : FirTalos.function sm actual = .ok tf)
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[l]? = some imp) (results : imp.results.length = 1)
    (host : env.funcs[l]? = some (externalFn op kind))
    (fault : ReadFault R ends (externalFn op kind)) :
    Operation m n env R view full ends z l [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  obtain ⟨lanes, x, out, world, obs, ev, decoded, ans, ok, rfl, rfl, rfl⟩ :=
    arrayRead_largeLiveCall_response_of_return (store.pinned rel) name ordinary ran
  obtain ⟨q, h, am, eq, wf, live, large, mem, vals⟩ := ok
  obtain ⟨resident, memory, mirror⟩ := store.mirror rel
  have ne : n.imports[i]? = none := by rw [closed]; rfl
  have body : n.funcs[i - n.imports.length]? = some tf := by rw [closed]; exact found
  have hIdx : q.params.toList[2]?.map paramType = some .tobject := by
    obtain ⟨_, d, decl, _, paramsEq, _⟩ := wf
    rw [← eq] at decl; rw [paramsEq]; exact indexParam d decl
  have ans' := ans; rw [eq] at ans'
  obtain ⟨rfl, rfl, rfl, erased, w, idxW, proof, v, xs, rfl, run⟩ :=
    getInternalBorrowed_runs_mirrored (st := b) (env := {}) (module := n) (idx := i) (tail := tail)
      eq.symm hIdx wf mem live large mirror base memory vals ans'
      (fun _ _ unbox _ bd => trustedGetBorrowed_runs (trustedGetBorrowed_adapted_of_same same adapted) ne body unbox bd)
  have stack := physical_args_of_decode decoded
  simp only [Array.toList_map] at stack
  simp only at xs; rw [xs] at stack; subst args
  obtain ⟨fuel, all⟩ := run (physicalOfLane erased.toLaneValue) (physicalOfLane proof.toLaneValue)
  refine ⟨fuel, fun k ge => ?_⟩
  obtain ⟨values, final, exec, unchanged, value⟩ := all k ge
  subst final
  refine ⟨values, b, exec, by rw [results, value]; rfl, ?_⟩
  refine store.response rel rfl rfl (largeLive_observe_none ?_)
  simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest, ordinary,
    Bool.false_eq_true, ↓reduceIte, name, List.map_toArray, ans]

def getInternalBorrowedImport (imp : Fir.Wasm.Import) : Bool :=
  match imp.key with
  | .external n =>
    if n == `Array.getInternalBorrowed then
      imp.signature.results.size == 1 && imp.externalTypes?.any (fun t => !t.isPanicCore)
    else true
  | .runtime _ => true

theorem getInternalBorrowed_helper_operation
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    {mod : Spec.Module} {tables : ClosureTables} {l : Nat}
    (indexParam : ∀ d, mod.program.findDecl? `Array.getInternalBorrowed = some d →
      d.params.toList[2]?.map paramType = some .tobject)
    (checked : art.source.imports.all getInternalBorrowedImport = true) :
    ScalarHelperOperation art hosted (largeLiveTarget mod tables (arrayHost mod))
      `Array.getInternalBorrowed l trustedGetBorrowed := by
  intro rows decoded hosts d same resolved imp srcImp orig impAt key i actual adapted
    sameFn adapt func g heap R ends store V view full z
  have mem : srcImp ∈ art.source.imports := same ▸ Array.mem_of_getElem? orig
  have ok := Array.all_eq_true_iff_forall_mem.mp checked srcImp mem
  obtain ⟨types, kind, host, metadata, results, _, hostAt, fn⟩ :=
    resolveHostsIn_external_at resolved orig key
  simp only [getInternalBorrowedImport, key, beq_self_eq_true, ↓reduceIte, metadata, Option.any_some,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  have len : imp.results.length = 1 := by
    have imports := (Linker.rows hosted.adaptedFromSource).imports
    rw [imports, List.getElem?_map, Array.getElem?_toList, orig] at impAt
    rw [← Option.some.inj impAt]
    simpa [FirTalos.importDecl] using ok.1
  cases kind with
  | none => have bad := ok.1; rw [results] at bad; cases bad
  | some k =>
    let op : ExternalOperation := {
      name := `Array.getInternalBorrowed, paramTypes := types.params, resultType := types.result,
      signature := srcImp.signature, isPanicCore := types.isPanicCore }
    have hostFn : hosts.env.funcs[l]? = some (externalFn op k) := by
      simp [op, FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt, fn]
    have base : heapBase ≤ linkedReportFinish art.linked := by rw [heap.finish]; decide
    exact arrayGetInternalBorrowed_operation (op := op) rfl ok.2 indexParam store base sameFn adapt
      (by simp [translated, d.closed]) (FirTalos.ExecSteps.functions_fit d.translated)
      func impAt len hostFn (array_largeReadFault (op := op) store ok.2)

theorem getInternalBorrowedImport_of_source {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : ∀ d attr, mod.program.findDecl? `Array.getInternalBorrowed = some d →
      d.value = .extern attr → Spec.isPanicCore `Array.getInternalBorrowed attr = false ∧
      ImpureType.ofExpr? d.type = some .tobject) :
    art.source.imports.all getInternalBorrowedImport = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro imp mem; unfold getInternalBorrowedImport
  cases key : imp.key with
  | runtime => rfl
  | external n =>
    by_cases hit : n = `Array.getInternalBorrowed
    · subst n
      obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key accepted compiled mem key
      obtain ⟨ordinary, ret⟩ := typed d attr found ext
      obtain ⟨id, metadata, _⟩ := externalImport_metadata imported
      have name : d.name = `Array.getInternalBorrowed := by rw [key] at id; exact (ImportKey.external.inj id).symm
      have kinds := externalImport_resultKinds imported
      unfold resultKinds at kinds
      rw [abiKind?_eq_impureType_ofExpr? d.type _ ret] at kinds
      have out : imp.signature.results = #[.tobject] := (Except.ok.inj kinds).symm
      simp [metadata, ext, name, ordinary, out]
    · simp [hit]

/-! ### 4D. `Array.uget` (owned, checked & trusted) -/

theorem arrayUgetOwned_operation
    {mod : Spec.Module} {tables : ClosureTables} {op : ExternalOperation} {kind : AbiKind}
    {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {z : FirTalos.Linking.Shape} {l i inc g start : Nat} {imp : Wasm.ImportDecl}
    {sm : Fir.Wasm.Module} {helper actual incActual : Fir.Wasm.Function}
    {tf ti : Wasm.Function}
    (name : op.name = `Array.uget) (ordinary : op.isPanicCore = false)
    (indexParam : ∀ d, mod.program.findDecl? `Array.uget = some d →
      d.params.toList[2]?.map paramType = some (.scalar .usize))
    (store : RetainingStore (liveTarget mod tables (arrayHost mod)) start g R ends)
    (row : helper = ugetOwned ∨ helper = trustedUgetOwned)
    (same : Same helper actual)
    (adapted : FirTalos.function sm actual = .ok tf)
    (incFound : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc)
    (incSame : Same once incActual)
    (incAdapted : FirTalos.function sm incActual = .ok ti)
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (found : n.funcs[i]? = some tf) (foundInc : n.funcs[inc]? = some ti)
    (imported : m.imports[l]? = some imp) (results : imp.results.length = 1)
    (host : env.funcs[l]? = some (externalFn op kind))
    (fault : ReadFault R ends (externalFn op kind)) :
    Operation m n env R view full ends z l [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  obtain ⟨lanes, x, out, world, obs, ev, decoded, ans, ok, rfl, rfl, rfl⟩ :=
    arrayRead_liveCall_response_of_return (store.pinned rel) name ordinary ran
  obtain ⟨q, h, am, eq, wf, live, mem, vals⟩ := ok
  have sv := store.memory rel
  obtain ⟨u, memory, mirror⟩ := sv.memory
  have ne : n.imports[i]? = none := by rw [closed]; rfl
  have body : n.funcs[i - n.imports.length]? = some tf := by rw [closed]; exact found
  have neInc : n.imports[inc]? = none := by rw [closed]; rfl
  have bodyInc : n.funcs[inc - n.imports.length]? = some ti := by rw [closed]; exact foundInc
  have hIdx : q.params.toList[2]?.map paramType = some (.scalar .usize) := by
    obtain ⟨_, d, decl, _, paramsEq, _⟩ := wf
    rw [← eq] at decl; rw [paramsEq]; exact indexParam d decl
  have ans' := ans; rw [eq] at ans'
  obtain ⟨erased, w, ci, proof, v, k, hdr, xs, decIdx, _, ⟨yv, valV, liveV, objV⟩,
    hdrAt, arrHdr, lt, small, readEq, bound, slotAns⟩ :=
    itemSlot_mirrored (loan := false) (by rw [eq.symm]; rfl) hIdx wf mem live mirror store.base
      memory vals ans'
  obtain ⟨rfl, rfl, rfl, u', insideS, insideU, shares, validU, shareRun⟩ :=
    share_runs_mirrored (env := {}) (st := b) mem mirror memory valV liveV objV slotAns
      incSame incAdapted neInc bodyInc
  cases ci with
  | word32 idxW =>
    simp only [decode, position, Option.bind_some, Option.some.injEq] at decIdx
    have hK : k = idxW.value := by rw [← decIdx]; exact Nat.mod_eq_of_lt idxW.isLt
    subst hK
    have stack := physical_args_of_decode decoded
    simp only [Array.toList_map] at stack
    simp only at xs; rw [xs] at stack; subst args
    have hLtU : UInt32.ofNat idxW.value < hdr.aux1 := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
      exact lt
    have run : Wasm.TerminatesWith {} n i b
        (physicalOfLane proof.toLaneValue :: .i32 (UInt32.ofNat idxW.value) ::
          .i32 (UInt32.ofNat w.value) :: physicalOfLane erased.toLaneValue :: tail)
        (fun final values =>
          (∃ mem', final = { b with mem := mem' } ∧ ResidentMemoryRel u' mem' ∧
            FirTalos.ResidentIncrement.SameTail b.mem mem') ∧
          values = .i32 (UInt32.ofNat v.value) :: tail) := by
      rcases row with rfl | rfl
      · exact FirTalos.ResidentArrayOwned.uget_runs (ugetOwned_adapted_of_same same adapted)
          incFound shareRun ne body hdrAt arrHdr hLtU readEq bound
      · exact trustedUgetOwned_runs (trustedUgetOwned_adapted_of_same same adapted)
          incFound shareRun ne body readEq bound
    obtain ⟨fuel, all⟩ := run
    refine ⟨fuel, fun steps ge => ?_⟩
    obtain ⟨values, final, exec, ⟨mem', rfl, memory', sameTail⟩, value⟩ := all steps ge
    refine ⟨values, { b with mem := mem' }, exec, by rw [results, value]; rfl, ?_⟩
    have quiet := insideS.quiet insideU mirror (MemRel.heap mem) mem.2.blocks memory memory' sameTail
    have sv' := sv.write memory mirror (MemRel.heap mem) mem.2.blocks insideS insideU shares
      memory' validU store.base
    refine store.retainResponse rel quiet sv' rfl rfl (live_observe_none ?_)
    simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest, ordinary,
      Bool.false_eq_true, ↓reduceIte, name, List.map_toArray, ans]
  | _ => simp [decode] at decIdx

def ugetOwnedImport (imp : Fir.Wasm.Import) : Bool :=
  match imp.key with
  | .external n =>
    if n == `Array.uget then
      imp.signature.results.size == 1 && imp.externalTypes?.any (fun t => !t.isPanicCore)
    else true
  | .runtime _ => true

theorem ugetOwned_helper_operation
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    {mod : Spec.Module} {tables : ClosureTables} {l : Nat} {helper : Fir.Wasm.Function}
    (row : helper = ugetOwned ∨ helper = trustedUgetOwned)
    (indexParam : ∀ d, mod.program.findDecl? `Array.uget = some d →
      d.params.toList[2]?.map paramType = some (.scalar .usize))
    (checked : art.source.imports.all ugetOwnedImport = true) :
    RetainingHelperOperation art hosted (liveTarget mod tables (arrayHost mod)) `Array.uget l helper := by
  intro rows decoded hosts d same resolved imp srcImp orig impAt key i inc actual incActual
    adapted incAdapted sameFn adapt func incFound incSame incAdapt incFunc g _ R ends store
    V view full z
  have mem : srcImp ∈ art.source.imports := same ▸ Array.mem_of_getElem? orig
  have ok := Array.all_eq_true_iff_forall_mem.mp checked srcImp mem
  obtain ⟨types, kind, host, metadata, results, _, hostAt, fn⟩ :=
    resolveHostsIn_external_at resolved orig key
  simp only [ugetOwnedImport, key, beq_self_eq_true, ↓reduceIte, metadata, Option.any_some,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  have len : imp.results.length = 1 := by
    have imports := (Linker.rows hosted.adaptedFromSource).imports
    rw [imports, List.getElem?_map, Array.getElem?_toList, orig] at impAt
    rw [← Option.some.inj impAt]
    simpa [FirTalos.importDecl] using ok.1
  cases kind with
  | none => have bad := ok.1; rw [results] at bad; cases bad
  | some k =>
    let op : ExternalOperation := {
      name := `Array.uget, paramTypes := types.params, resultType := types.result,
      signature := srcImp.signature, isPanicCore := types.isPanicCore }
    have hostFn : hosts.env.funcs[l]? = some (externalFn op k) := by
      simp [op, FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt, fn]
    exact arrayUgetOwned_operation (op := op) rfl ok.2 indexParam store row sameFn adapt
      incFound incSame incAdapt (by simp [translated, d.closed])
      (FirTalos.ExecSteps.functions_fit d.translated) func incFunc impAt len hostFn
      (array_readFault (op := op) store.toScalarStore ok.2)

theorem ugetOwnedImport_of_source {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : ∀ d attr, mod.program.findDecl? `Array.uget = some d →
      d.value = .extern attr → Spec.isPanicCore `Array.uget attr = false ∧
      ImpureType.ofExpr? d.type = some .tobject) :
    art.source.imports.all ugetOwnedImport = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro imp mem; unfold ugetOwnedImport
  cases key : imp.key with
  | runtime => rfl
  | external n =>
    by_cases hit : n = `Array.uget
    · subst n
      obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key accepted compiled mem key
      obtain ⟨ordinary, ret⟩ := typed d attr found ext
      obtain ⟨id, metadata, _⟩ := externalImport_metadata imported
      have name : d.name = `Array.uget := by rw [key] at id; exact (ImportKey.external.inj id).symm
      have kinds := externalImport_resultKinds imported
      unfold resultKinds at kinds
      rw [abiKind?_eq_impureType_ofExpr? d.type _ ret] at kinds
      have out : imp.signature.results = #[.tobject] := (Except.ok.inj kinds).symm
      simp [metadata, ext, name, ordinary, out]
    · simp [hit]

/-! ### 4E. `Array.getInternal` (owned, trusted) -/

theorem arrayGetInternalOwned_operation
    {mod : Spec.Module} {tables : ClosureTables} {op : ExternalOperation} {kind : AbiKind}
    {m n : Wasm.Module} {env : Wasm.HostEnv Host}
    {V : Type} {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {z : FirTalos.Linking.Shape} {l i inc g start : Nat} {imp : Wasm.ImportDecl}
    {sm : Fir.Wasm.Module} {actual incActual : Fir.Wasm.Function}
    {tf ti : Wasm.Function}
    (name : op.name = `Array.getInternal) (ordinary : op.isPanicCore = false)
    (indexParam : ∀ d, mod.program.findDecl? `Array.getInternal = some d →
      d.params.toList[2]?.map paramType = some .tobject)
    (store : RetainingStore (largeLiveTarget mod tables (arrayHost mod)) start g R ends)
    (same : Same trustedGetOwned actual)
    (adapted : FirTalos.function sm actual = .ok tf)
    (incFound : FirTalos.callIndex? sm (.declaration incrementOnceName) = some inc)
    (incSame : Same once incActual)
    (incAdapted : FirTalos.function sm incActual = .ok ti)
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n)
    (found : n.funcs[i]? = some tf) (foundInc : n.funcs[inc]? = some ti)
    (imported : m.imports[l]? = some imp) (results : imp.results.length = 1)
    (host : env.funcs[l]? = some (externalFn op kind))
    (fault : ReadFault R ends (externalFn op kind)) :
    Operation m n env R view full ends z l [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  obtain ⟨lanes, x, out, world, obs, ev, decoded, ans, ok, rfl, rfl, rfl⟩ :=
    arrayRead_largeLiveCall_response_of_return (store.pinned rel) name ordinary ran
  obtain ⟨q, h, am, eq, wf, live, large, mem, vals⟩ := ok
  have sv := store.memory rel
  obtain ⟨u, memory, mirror⟩ := sv.memory
  have ne : n.imports[i]? = none := by rw [closed]; rfl
  have body : n.funcs[i - n.imports.length]? = some tf := by rw [closed]; exact found
  have neInc : n.imports[inc]? = none := by rw [closed]; rfl
  have bodyInc : n.funcs[inc - n.imports.length]? = some ti := by rw [closed]; exact foundInc
  have hIdx : q.params.toList[2]?.map paramType = some .tobject := by
    obtain ⟨_, d, decl, _, paramsEq, _⟩ := wf
    rw [← eq] at decl; rw [paramsEq]; exact indexParam d decl
  have ans' := ans; rw [eq] at ans'
  obtain ⟨erased, w, ci, proof, v, k, hdr, xs, decIdx, ⟨y3, w3, val3, live3, ok3⟩,
    ⟨yv, valV, liveV, objV⟩, hdrAt, arrHdr, lt, small, readEq, bound, slotAns⟩ :=
    itemSlot_mirrored (loan := false) (by rw [eq.symm]; rfl) hIdx wf mem live mirror store.base
      memory vals ans'
  obtain ⟨rfl, rfl, rfl, u', insideS, insideU, shares, validU, shareRun⟩ :=
    share_runs_mirrored (env := {}) (st := b) mem mirror memory valV liveV objV slotAns
      incSame incAdapted neInc bodyInc
  obtain ⟨fits, rfl⟩ := index_immediate_of_large (MemRel.heap mem) live3 large val3 ok3 decIdx small
  have stack := physical_args_of_decode decoded
  simp only [Array.toList_map] at stack
  simp only at xs; rw [xs] at stack; subst args
  have run := trustedGetOwned_runs (env := {}) (st := b) (tail := tail)
    (erased := physicalOfLane erased.toLaneValue) (proof := physicalOfLane proof.toLaneValue)
    (trustedGetOwned_adapted_of_same same adapted)
    incFound shareRun ne body (Word32.encodeImmediate_shr_one k fits) readEq bound
  obtain ⟨fuel, all⟩ := run
  refine ⟨fuel, fun steps ge => ?_⟩
  obtain ⟨values, final, exec, ⟨mem', rfl, memory', sameTail⟩, value⟩ := all steps ge
  refine ⟨values, { b with mem := mem' }, exec, by rw [results, value]; rfl, ?_⟩
  have quiet := insideS.quiet insideU mirror (MemRel.heap mem) mem.2.blocks memory memory' sameTail
  have sv' := sv.write memory mirror (MemRel.heap mem) mem.2.blocks insideS insideU shares
    memory' validU store.base
  refine store.retainResponse rel quiet sv' rfl rfl (largeLive_observe_none ?_)
  simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest, ordinary,
    Bool.false_eq_true, ↓reduceIte, name, List.map_toArray, ans]

def getInternalOwnedImport (imp : Fir.Wasm.Import) : Bool :=
  match imp.key with
  | .external n =>
    if n == `Array.getInternal then
      imp.signature.results.size == 1 && imp.externalTypes?.any (fun t => !t.isPanicCore)
    else true
  | .runtime _ => true

theorem getInternalOwned_helper_operation
    {art : BinaryArtifact} {hosted : FirTalos.HostedArtifact}
    {mod : Spec.Module} {tables : ClosureTables} {l : Nat}
    (indexParam : ∀ d, mod.program.findDecl? `Array.getInternal = some d →
      d.params.toList[2]?.map paramType = some .tobject)
    (checked : art.source.imports.all getInternalOwnedImport = true) :
    RetainingHelperOperation art hosted (largeLiveTarget mod tables (arrayHost mod))
      `Array.getInternal l trustedGetOwned := by
  intro rows decoded hosts d same resolved imp srcImp orig impAt key i inc actual incActual
    adapted incAdapted sameFn adapt func incFound incSame incAdapt incFunc g _ R ends store
    V view full z
  have mem : srcImp ∈ art.source.imports := same ▸ Array.mem_of_getElem? orig
  have ok := Array.all_eq_true_iff_forall_mem.mp checked srcImp mem
  obtain ⟨types, kind, host, metadata, results, _, hostAt, fn⟩ :=
    resolveHostsIn_external_at resolved orig key
  simp only [getInternalOwnedImport, key, beq_self_eq_true, ↓reduceIte, metadata, Option.any_some,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  have len : imp.results.length = 1 := by
    have imports := (Linker.rows hosted.adaptedFromSource).imports
    rw [imports, List.getElem?_map, Array.getElem?_toList, orig] at impAt
    rw [← Option.some.inj impAt]
    simpa [FirTalos.importDecl] using ok.1
  cases kind with
  | none => have bad := ok.1; rw [results] at bad; cases bad
  | some k =>
    let op : ExternalOperation := {
      name := `Array.getInternal, paramTypes := types.params, resultType := types.result,
      signature := srcImp.signature, isPanicCore := types.isPanicCore }
    have hostFn : hosts.env.funcs[l]? = some (externalFn op k) := by
      simp [op, FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt, fn]
    exact arrayGetInternalOwned_operation (op := op) rfl ok.2 indexParam store sameFn adapt
      incFound incSame incAdapt (by simp [translated, d.closed])
      (FirTalos.ExecSteps.functions_fit d.translated) func incFunc impAt len hostFn
      (array_largeReadFault (op := op) store.toScalarStore ok.2)

theorem getInternalOwnedImport_of_source {mod : Spec.Module} {entry : Name}
    {entries : Array Name} {art : BinaryArtifact}
    (accepted : Accepted mod entry)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (typed : ∀ d attr, mod.program.findDecl? `Array.getInternal = some d →
      d.value = .extern attr → Spec.isPanicCore `Array.getInternal attr = false ∧
      ImpureType.ofExpr? d.type = some .tobject) :
    art.source.imports.all getInternalOwnedImport = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro imp mem; unfold getInternalOwnedImport
  cases key : imp.key with
  | runtime => rfl
  | external n =>
    by_cases hit : n = `Array.getInternal
    · subst n
      obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key accepted compiled mem key
      obtain ⟨ordinary, ret⟩ := typed d attr found ext
      obtain ⟨id, metadata, _⟩ := externalImport_metadata imported
      have name : d.name = `Array.getInternal := by rw [key] at id; exact (ImportKey.external.inj id).symm
      have kinds := externalImport_resultKinds imported
      unfold resultKinds at kinds
      rw [abiKind?_eq_impureType_ofExpr? d.type _ ret] at kinds
      have out : imp.signature.results = #[.tobject] := (Except.ok.inj kinds).symm
      simp [metadata, ext, name, ordinary, out]
    · simp [hit]

end MirroredReads

/-! ## Section 5: Helper invariants, `ResidentLinker` installation, and transitive shipping -/

section HelperShipping

open private declCalls calls_of_declCalls still_of_isStillList
  getTag_slots_id isShared_slots_id getObjTagNat_slots_id readProj_slots_id
  closureProj_slots_id closureMatch_slots_id allocator_slots_id constructors_slots_id
  literals_slots_id partialApps_slots_id setters_slots_id tagSetters_slots_id
  inc_slots_id releases_slots_id scalarBox_slots_id numericStrict_slots_id
  numericAvailable_slots_id bigNumeric_slots_id natArith_slots_id fixedWidth_slots_id
  hash_slots_id name_slots_id fallbacks_slots_id fallbacksAvailable_slots_id
  floatStrict_slots_id floatAvailable_slots_id natModStrict_slots_id
  natModAvailable_slots_id natShift_slots_id platform_slots_id usize_slots_id
  string_selected_slots byteArray_selected_slots not_contains_filter
  callSite_slots_id
  from FirTalos.Binary.LinkerStringRead

/-- The four zero-dependency pure-read trusted `Array` declarations. -/
def ArrayReadPureDecl (n : Name) : Prop :=
  n = `Array.size ∨ n = `Array.usize ∨ n = `Array.ugetBorrowed ∨ n = `Array.getInternalBorrowed

/-- The two retaining (RC-incrementing) trusted `Array` read declarations. -/
def ArrayReadOwnedDecl (n : Name) : Prop :=
  n = `Array.uget ∨ n = `Array.getInternal

/-- All six core `Array` read declarations covered by this family. -/
def ArrayReadDecl (n : Name) : Prop :=
  ArrayReadPureDecl n ∨ ArrayReadOwnedDecl n

/-- Helper predicate for the four zero-dependency pure-read trusted `Array` helpers
(plugs directly into `ExternalSlots.Installs`). -/
def ArrayPureHelper (n : Name) (f : Fir.Wasm.Function) : Prop :=
  (n = `Array.size ∧ f = trustedSizer) ∨
  (n = `Array.usize ∧ f = trustedUsizer) ∨
  (n = `Array.ugetBorrowed ∧ f = trustedUgetBorrowed) ∨
  (n = `Array.getInternalBorrowed ∧ f = trustedGetBorrowed)

/-- Helper predicate for the two retaining trusted `Array` read helpers. -/
def ArrayOwnedHelper (n : Name) (f : Fir.Wasm.Function) : Prop :=
  (n = `Array.uget ∧ f = trustedUgetOwned) ∨
  (n = `Array.getInternal ∧ f = trustedGetOwned)

open private isHelper_of_simple
  from FirTalos.Binary.LinkerNatArith

private theorem boundsFunctions_names_list :
    ResidentArray.boundsFunctions.toList.map (·.name) =
      [ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!,
       ResidentArray.externalName `Array.get!InternalBorrowed,
       ResidentArray.externalName `Array.get!Internal,
       ResidentArray.externalName `Array.set!] := rfl

private theorem arrayExtName_eq (s2 res : String)
    (hPos2 : 0 < s2.utf8ByteSize := by decide)
    (hFirst2 : s2.toList.head?.any (fun c => c.isAlpha || c == '_') = true := by decide)
    (hRest2 : s2.toList.all (fun c => c.isAlphanum || c == '_' || c == '!') = true := by decide)
    (hMap : ("Array" ++ "." ++ s2).toList.map (fun c => if c == '.' then '_' else c) = res.toList := by decide)
    (ascii : ("Array" ++ "." ++ s2).toList.all (fun c => decide (c.toNat < 128)) = true := by decide +kernel) :
    ResidentArray.externalName (Lean.Name.str (Lean.Name.str .anonymous "Array") s2) =
      Name.mkSimple ("fir_ext_" ++ res) := by
  unfold ResidentArray.externalName
  rw [Fir.LeanIR.CoreBodies.replace_dot_two_parts "Array" s2 (by decide) (by decide) (by decide)
    hPos2 hFirst2 hRest2 ascii, hMap, String.ofList_toList]
  rfl

private theorem boundsFunctionNames_eq :
    ResidentArray.boundsFunctions.toList.map (·.name) =
      [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
       `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
  rw [boundsFunctions_names_list]
  have h1 := arrayExtName_eq "get!InternalBorrowed" "Array_get!InternalBorrowed"
  have h2 := arrayExtName_eq "get!Internal" "Array_get!Internal"
  have h3 := arrayExtName_eq "set!" "Array_set!"
  simp only [h1, h2, h3]; rfl

private theorem helper_and_free_simple (s : String)
    (hPre : "fir_".toList.isPrefixOf s.toList = true)
    (hNotNum : !([`fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
      `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
      `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
      `fir_ext_Int_decEq, `fir_ext_Int_decLe] : List Name).contains (Name.mkSimple s) = true)
    (hRew : (Name.mkSimple s == ResidentAllocator.rewindName) = false)
    (hBnd : (Name.mkSimple s == ResidentPanicReport.appendBoundsName) = false)
    (hNotBounds : !([`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal,
      `fir_ext_Array_set!] : List Name).contains (Name.mkSimple s) = true) :
    isHelper (Name.mkSimple s) = true ∧ FirTalos.Linker.Free (Name.mkSimple s) := by
  refine ⟨isHelper_of_simple s hPre hNotNum,
    (fun heq => by rw [heq, beq_self_eq_true] at hRew; cases hRew),
    (fun heq => by rw [heq, beq_self_eq_true] at hBnd; cases hBnd),
    fun h hm heq => ?_⟩
  have hMem : h.name ∈ ResidentArray.boundsFunctions.toList.map (·.name) :=
    List.mem_map.mpr ⟨h, Array.mem_toList_iff.mpr hm, rfl⟩
  rw [boundsFunctionNames_eq, heq] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  have hIn : ([`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal,
      `fir_ext_Array_set!] : List Name).contains (Name.mkSimple s) = true := by
    rw [List.contains_iff_exists_mem_beq]
    refine ⟨Name.mkSimple s, ?_, beq_self_eq_true _⟩
    rcases hMem with h | h | h | h | h | h <;> simp [h]
  rw [hIn] at hNotBounds; cases hNotBounds

theorem trustedSize_calls_empty : Calls (fun _ => False) trustedSizer.body :=
  calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem trustedUsize_calls_empty : Calls (fun _ => False) trustedUsizer.body :=
  calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem trustedUgetBorrowed_calls_empty : Calls (fun _ => False) trustedUgetBorrowed.body :=
  calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem trustedGetBorrowed_calls_empty : Calls (fun _ => False) trustedGetBorrowed.body :=
  calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem trustedUgetOwned_callees :
    Calls (fun n => n = incrementOnceName) trustedUgetOwned.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : declCalls trustedUgetOwned.body = [incrementOnceName] := rfl
  rw [h]; intro n hn; simpa using hn

theorem trustedGetOwned_callees :
    Calls (fun n => n = incrementOnceName) trustedGetOwned.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  have h : declCalls trustedGetOwned.body = [incrementOnceName] := rfl
  rw [h]; intro n hn; simpa using hn

theorem incrementOnce_calls_empty : Calls (fun _ => False) once.body :=
  calls_of_declCalls _ (by decide +kernel) (fun _ h => by cases h)

theorem incrementOnce_invariants : ReadHelperInvariants once := by
  have hN : once.name = Name.mkSimple "fir_inc_once" := rfl
  have hf := helper_and_free_simple "fir_inc_once" (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  rw [← hN] at hf
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hf.2.1, Calls.imp (fun _ h => h.elim) _ incrementOnce_calls_empty, by decide +kernel⟩,
    hf.1, hf.2, by decide⟩

theorem trustedSize_invariants : ReadHelperInvariants trustedSizer := by
  have hN : trustedSizer.name = Name.mkSimple "fir_ext_Array_size" :=
    arrayExtName_eq "size" "Array_size"
  have hf := helper_and_free_simple "fir_ext_Array_size" (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  rw [← hN] at hf
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hf.2.1, Calls.imp (fun _ h => h.elim) _ trustedSize_calls_empty, by decide +kernel⟩,
    hf.1, hf.2, by decide⟩

theorem trustedUsize_invariants : ReadHelperInvariants trustedUsizer := by
  have hN : trustedUsizer.name = Name.mkSimple "fir_ext_Array_usize" :=
    arrayExtName_eq "usize" "Array_usize"
  have hf := helper_and_free_simple "fir_ext_Array_usize" (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  rw [← hN] at hf
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hf.2.1, Calls.imp (fun _ h => h.elim) _ trustedUsize_calls_empty, by decide +kernel⟩,
    hf.1, hf.2, by decide⟩

theorem trustedUgetBorrowed_invariants : ReadHelperInvariants trustedUgetBorrowed := by
  have hN : trustedUgetBorrowed.name = Name.mkSimple "fir_ext_Array_ugetBorrowed" :=
    arrayExtName_eq "ugetBorrowed" "Array_ugetBorrowed"
  have hf := helper_and_free_simple "fir_ext_Array_ugetBorrowed" (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  rw [← hN] at hf
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hf.2.1, Calls.imp (fun _ h => h.elim) _ trustedUgetBorrowed_calls_empty, by decide +kernel⟩,
    hf.1, hf.2, by decide⟩

theorem trustedGetBorrowed_invariants : ReadHelperInvariants trustedGetBorrowed := by
  have hN : trustedGetBorrowed.name = Name.mkSimple "fir_ext_Array_getInternalBorrowed" :=
    arrayExtName_eq "getInternalBorrowed" "Array_getInternalBorrowed"
  have hf := helper_and_free_simple "fir_ext_Array_getInternalBorrowed" (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  rw [← hN] at hf
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hf.2.1, Calls.imp (fun _ h => h.elim) _ trustedGetBorrowed_calls_empty, by decide +kernel⟩,
    hf.1, hf.2, by decide⟩

theorem trustedUgetOwned_invariants : ReadHelperInvariants trustedUgetOwned := by
  have hN : trustedUgetOwned.name = Name.mkSimple "fir_ext_Array_uget" :=
    arrayExtName_eq "uget" "Array_uget"
  have hf := helper_and_free_simple "fir_ext_Array_uget" (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  rw [← hN] at hf
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hf.2.1, Calls.imp (fun _ h => by subst h; exact incrementOnce_invariants.helper) _ trustedUgetOwned_callees,
      by decide +kernel⟩,
    hf.1, hf.2, by decide⟩

theorem trustedGetOwned_invariants : ReadHelperInvariants trustedGetOwned := by
  have hN : trustedGetOwned.name = Name.mkSimple "fir_ext_Array_getInternal" :=
    arrayExtName_eq "getInternal" "Array_getInternal"
  have hf := helper_and_free_simple "fir_ext_Array_getInternal" (by decide_names) (by decide_names) (by decide_names) (by decide_names) (by decide_names)
  rw [← hN] at hf
  refine ⟨still_of_isStillList _ (by decide +kernel),
    ⟨hf.2.1, Calls.imp (fun _ h => by subst h; exact incrementOnce_invariants.helper) _ trustedGetOwned_callees,
      by decide +kernel⟩,
    hf.1, hf.2, by decide⟩

section ArraySlots
open private rewriteInstruction trustedCalls from Fir.Wasm.Emit.ResidentArray
open Fir.Wasm.Emit.ResidentArray (internalizeSelected)
open Fir.Wasm.Emit.ResidentCallSite (rewriteFunction)

private theorem forIn_pair_first_ok {ε α : Type} {a b : α}
    {body : α → Unit → Except ε (ForInStep Unit)}
    (h : forIn (#[a, b] : Array α) () body = .ok ()) :
    ∃ r, body a () = .ok r := by
  have hL : forIn [a, b] () body = .ok () := by simpa [List.forIn_toArray] using h
  rw [List.forIn_cons] at hL
  obtain ⟨r, hr, _⟩ := Linker.bind_ok hL
  exact ⟨r, hr⟩

private theorem list_mapM_exists {ε α β : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ∀ {x}, x ∈ xs → ∃ y ∈ ys, f x = .ok y
  | [], _, _, _, hx => nomatch hx
  | a :: as, _, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, hRest⟩ := Linker.bind_ok h
    obtain ⟨bs, hbs, hPure⟩ := Linker.bind_ok hRest
    cases hPure
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨y, hy, hfy⟩ := list_mapM_exists hbs hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

private theorem array_selected_trusted_slots {n : Name}
    (hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n)
    (m : Fir.Wasm.Module) (ds : Array Name) :
    Post (fun y => Slots n (if ds.contains n then ResidentArray.externalName n else n)
      m.functions y.functions) (internalizeSelected m ds trustedCalls false) := by
  unfold internalizeSelected
  simp only [Bool.false_eq_true, ite_false]
  intro out ok
  cases hAlloc : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
      m.functions.any (·.name == ResidentAllocator.recycleName) &&
      m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
  | false =>
    simp only [hAlloc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw] at ok
    cases ok
  | true =>
    simp only [hAlloc, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok
    cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
    | false =>
      simp only [hMem, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at ok
      cases ok
    | true =>
      simp only [hMem, ↓reduceIte] at ok
      obtain ⟨_, _, hRest1⟩ := Linker.bind_ok ok
      obtain ⟨_, _, hRest2⟩ := Linker.bind_ok hRest1
      obtain ⟨_, _, hRest3⟩ := Linker.bind_ok hRest2
      obtain ⟨_, _, hRest4⟩ := Linker.bind_ok hRest3
      obtain ⟨fs, hCS, hRest5⟩ := Linker.bind_ok hRest4
      cases hRest5
      have hCS' : Slots n n m.functions fs :=
        callSite_slots_id (fun y hy => hArrCS y (Array.mem_toList_iff.mpr (Array.mem_filter.mp hy).1))
          (CompiledAbi.mapError_ok hCS)
      refine hCS'.trans (Slots.append _ (Slots.map fun f => ?_))
      refine Slot.map (φ := rewriteInstruction ds)
        (Rewriter.mapCalls _ _).block
        ?_ f
      rw [rewriteInstruction, Instruction.mapCalls]

private theorem array_selected_installs_mem {n : Name} {f : Fir.Wasm.Function} {ds : Array Name}
    (hMemFn : f ∈ functionsFor trustedCalls)
    (hFnName : f.name = ResidentArray.externalName n)
    (hInDs : n ∈ ds.toList)
    (m out : Fir.Wasm.Module)
    (ok : internalizeSelected m ds trustedCalls false = .ok out) :
    f ∈ out.functions ∧ ∃ g ∈ out.functions, g.name = incrementOnceName := by
  unfold internalizeSelected at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  cases hAlloc : (m.functions.any (·.name == ResidentAllocator.allocateName) &&
      m.functions.any (·.name == ResidentAllocator.recycleName) &&
      m.functions.any (·.name == ResidentAllocator.oomTrapName)) with
  | false =>
    simp only [hAlloc, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw] at ok
    cases ok
  | true =>
    simp only [hAlloc, ↓reduceIte, bind, Except.bind, pure, Except.pure] at ok
    cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
    | false =>
      simp only [hMem, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at ok
      cases ok
    | true =>
      simp only [hMem, ↓reduceIte] at ok
      obtain ⟨_, _, hRest1⟩ := Linker.bind_ok ok
      obtain ⟨_, hOwn, hRest2⟩ := Linker.bind_ok hRest1
      obtain ⟨_, _, hRest3⟩ := Linker.bind_ok hRest2
      obtain ⟨_, _, hRest4⟩ := Linker.bind_ok hRest3
      obtain ⟨fs, hCS, hRest5⟩ := Linker.bind_ok hRest4
      cases hRest5
      have hIncInM : ∃ g ∈ m.functions, g.name = incrementOnceName := by
        obtain ⟨_, hFirst⟩ := forIn_pair_first_ok hOwn
        cases hAny : m.functions.any (·.name == incrementOnceName) with
        | false =>
          simp only [hAny, Bool.false_eq_true, ↓reduceIte,
            throw, throwThe, MonadExceptOf.throw] at hFirst
          cases hFirst
        | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hAny
          exact ⟨m.functions[i], Array.getElem_mem hi, beq_iff_eq.mp hEq⟩
      have hIncInFs : ∃ g ∈ fs, g.name = incrementOnceName := by
        obtain ⟨g, hg, hEq⟩ := hIncInM
        have hOk := CompiledAbi.mapError_ok hCS
        unfold ResidentCallSite.rewriteModuleFunctions at hOk
        obtain ⟨_, _, hMap⟩ := Linker.bind_ok hOk
        rw [Array.mapM_eq_mapM_toList] at hMap
        obtain ⟨ys, hYs, hEqFs⟩ := Linker.bind_ok hMap
        cases hEqFs
        obtain ⟨g', hg', hStep⟩ := list_mapM_exists hYs (Array.mem_toList_iff.mpr hg)
        unfold rewriteFunction at hStep
        obtain ⟨w, hRes, hPure⟩ := Linker.bind_ok hStep
        have hG' : g'.name = w.name := by cases hPure; rfl
        have hNameEq := hG'.trans ((Linker.reserveLocals_keeps hRes).name.trans (Linker.refineLocals_keeps _ g).name)
        exact ⟨g', Array.mem_toList_iff.mp (by simpa using hg'), hNameEq.trans hEq⟩
      have hCont : (ds.map ResidentArray.externalName).contains f.name = true := by
        rw [Array.contains_iff_exists_mem_beq]
        refine ⟨f.name, ?_, beq_self_eq_true _⟩
        rw [hFnName]
        exact Array.mem_map.mpr ⟨n, Array.mem_toList_iff.mp hInDs, rfl⟩
      have hInSelected : f ∈ (functionsFor trustedCalls).filter fun g =>
          (let names := ds.map ResidentArray.externalName
           let names := if ds.contains `Array.emptyWithCapacity || ds.contains `Array.mkEmpty || ds.contains `Array.mk then
             #[ResidentArray.allocateEmptyName] ++ names else names
           let names := if ds.contains `Array.toList then
             #[ResidentArray.allocateListConsName] ++ names else names
           let names := if ds.contains `Array.swap then
             names.push ResidentArray.swapElementsName else names
           names).contains g.name := by
        refine Array.mem_filter.mpr ⟨hMemFn, ?_⟩
        dsimp only
        have hStep1 : ∀ a : Array Name, a.contains f.name = true →
            (if ds.contains `Array.emptyWithCapacity || ds.contains `Array.mkEmpty || ds.contains `Array.mk then
              #[ResidentArray.allocateEmptyName] ++ a else a).contains f.name = true := by
          intro a ha; split
          · rw [Array.contains_iff_exists_mem_beq] at ha ⊢
            obtain ⟨x, hx, heq⟩ := ha; exact ⟨x, Array.mem_append.mpr (.inr hx), heq⟩
          · exact ha
        have hStep2 : ∀ a : Array Name, a.contains f.name = true →
            (if ds.contains `Array.toList then #[ResidentArray.allocateListConsName] ++ a else a).contains f.name = true := by
          intro a ha; split
          · rw [Array.contains_iff_exists_mem_beq] at ha ⊢
            obtain ⟨x, hx, heq⟩ := ha; exact ⟨x, Array.mem_append.mpr (.inr hx), heq⟩
          · exact ha
        have hStep3 : ∀ a : Array Name, a.contains f.name = true →
            (if ds.contains `Array.swap then a.push ResidentArray.swapElementsName else a).contains f.name = true := by
          intro a ha; split
          · rw [Array.contains_iff_exists_mem_beq] at ha ⊢
            obtain ⟨x, hx, heq⟩ := ha; exact ⟨x, Array.mem_push.mpr (.inl hx), heq⟩
          · exact ha
        exact hStep3 _ (hStep2 _ (hStep1 _ hCont))
      refine ⟨Array.mem_append.mpr (.inr hInSelected), ?_⟩
      obtain ⟨g, hg, hEq⟩ := hIncInFs
      exact ⟨{ g with body := g.body.map (rewriteInstruction ds) },
        Array.mem_append.mpr (.inl (Array.mem_map.mpr ⟨g, hg, rfl⟩)), hEq⟩

private theorem callTarget_ne_of_beq_false {a b : CallTarget} (h : FirTalos.Binary.DecideNames.sameTarget a b = false) :
    a ≠ b :=
  FirTalos.Binary.DecideNames.ne_of_sameTarget h

/-- `.arraysTrustedAvailable` installs every pure-read `Array` helper (`Array.size`, `Array.usize`,
`Array.ugetBorrowed`, `Array.getInternalBorrowed`) cleanly into `ExternalSlots.Installs`. -/
theorem arraysTrustedAvailable_installs_pure {n : Name} (hDecl : ArrayReadPureDecl n) :
    Installs ArrayPureHelper n .arraysTrustedAvailable := by
  intro m out ok
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  unfold ResidentArray.internalizeAvailableTrusted at ok'
  set ds := ResidentArray.availableExternalDeclarations.filter
    (fun d => m.imports.any (·.declaration? == some d))
  have hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      (rcases hDecl with rfl | rfl | rfl | rfl <;>
        exact callTarget_ne_of_beq_false (by decide +kernel))
  have hSl := array_selected_trusted_slots (n := n) hArrCS m ds out ok'
  by_cases hIn : ds.contains n = true
  · right
    simp only [hIn, ↓reduceIte] at hSl
    have hInList : n ∈ ds.toList := Array.mem_toList_iff.mpr (Array.mem_of_contains_eq_true hIn)
    rcases hDecl with rfl | rfl | rfl | rfl
    · have hMem := (array_selected_installs_mem (f := trustedSizer)
        (by simp [functionsFor, trustedCalls, trustedSizer]) rfl hInList m out ok').1
      exact ⟨trustedSizer, .inl ⟨rfl, rfl⟩,
        ⟨⟨trustedSizer, hMem, .refl _⟩, trustedSize_invariants.settled,
          Calls.imp (fun _ h => h.elim) _ trustedSize_calls_empty,
          trustedSize_invariants.helper, trustedSize_invariants.real⟩,
        trustedSize_calls_empty, hSl⟩
    · have hMem := (array_selected_installs_mem (f := trustedUsizer)
        (by simp [functionsFor, trustedCalls, trustedUsizer]) rfl hInList m out ok').1
      exact ⟨trustedUsizer, .inr (.inl ⟨rfl, rfl⟩),
        ⟨⟨trustedUsizer, hMem, .refl _⟩, trustedUsize_invariants.settled,
          Calls.imp (fun _ h => h.elim) _ trustedUsize_calls_empty,
          trustedUsize_invariants.helper, trustedUsize_invariants.real⟩,
        trustedUsize_calls_empty, hSl⟩
    · have hMem := (array_selected_installs_mem (f := trustedUgetBorrowed)
        (by simp [functionsFor, trustedCalls, trustedUgetBorrowed]) rfl hInList m out ok').1
      exact ⟨trustedUgetBorrowed, .inr (.inr (.inl ⟨rfl, rfl⟩)),
        ⟨⟨trustedUgetBorrowed, hMem, .refl _⟩, trustedUgetBorrowed_invariants.settled,
          Calls.imp (fun _ h => h.elim) _ trustedUgetBorrowed_calls_empty,
          trustedUgetBorrowed_invariants.helper, trustedUgetBorrowed_invariants.real⟩,
        trustedUgetBorrowed_calls_empty, hSl⟩
    · have hMem := (array_selected_installs_mem (f := trustedGetBorrowed)
        (by simp [functionsFor, trustedCalls, trustedGetBorrowed]) rfl hInList m out ok').1
      exact ⟨trustedGetBorrowed, .inr (.inr (.inr ⟨rfl, rfl⟩)),
        ⟨⟨trustedGetBorrowed, hMem, .refl _⟩, trustedGetBorrowed_invariants.settled,
          Calls.imp (fun _ h => h.elim) _ trustedGetBorrowed_calls_empty,
          trustedGetBorrowed_invariants.helper, trustedGetBorrowed_invariants.real⟩,
        trustedGetBorrowed_calls_empty, hSl⟩
  · left
    simp only [hIn] at hSl
    exact hSl

/-- `.arraysTrustedAvailable` installs every owned-read `Array` helper (`Array.uget`,
`Array.getInternal`) with `Rooted out.functions f`, `Calls (· = incrementOnceName) f.body`,
and `Slots n f.name`. -/
theorem arraysTrustedAvailable_installs_owned {n : Name} (hDecl : ArrayReadOwnedDecl n)
    {m out : Fir.Wasm.Module} (ok : applyStep false .arraysTrustedAvailable m = .ok out) :
    Slots n n m.functions out.functions ∨
    ∃ f, ArrayOwnedHelper n f ∧ Rooted out.functions f ∧
      Calls (fun c => c = incrementOnceName) f.body ∧
      Slots n f.name m.functions out.functions := by
  unfold applyStep at ok; dsimp only at ok
  have ok' := CompiledAbi.mapError_ok ok
  unfold ResidentArray.internalizeAvailableTrusted at ok'
  set ds := ResidentArray.availableExternalDeclarations.filter
    (fun d => m.imports.any (·.declaration? == some d))
  have hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      (rcases hDecl with rfl | rfl <;>
        exact callTarget_ne_of_beq_false (by decide +kernel))
  have hSl := array_selected_trusted_slots (n := n) hArrCS m ds out ok'
  by_cases hIn : ds.contains n = true
  · right
    simp only [hIn, ↓reduceIte] at hSl
    have hInList : n ∈ ds.toList := Array.mem_toList_iff.mpr (Array.mem_of_contains_eq_true hIn)
    rcases hDecl with rfl | rfl
    · obtain ⟨hMem, hInc⟩ := array_selected_installs_mem (f := trustedUgetOwned)
        (by simp [functionsFor, trustedCalls, trustedUgetOwned]) rfl hInList m out ok'
      exact ⟨trustedUgetOwned, .inl ⟨rfl, rfl⟩,
        ⟨⟨trustedUgetOwned, hMem, .refl _⟩, trustedUgetOwned_invariants.settled,
          Calls.imp (fun _ h => by subst h; exact hInc) _ trustedUgetOwned_callees,
          trustedUgetOwned_invariants.helper, trustedUgetOwned_invariants.real⟩,
        trustedUgetOwned_callees, hSl⟩
    · obtain ⟨hMem, hInc⟩ := array_selected_installs_mem (f := trustedGetOwned)
        (by simp [functionsFor, trustedCalls, trustedGetOwned]) rfl hInList m out ok'
      exact ⟨trustedGetOwned, .inr ⟨rfl, rfl⟩,
        ⟨⟨trustedGetOwned, hMem, .refl _⟩, trustedGetOwned_invariants.settled,
          Calls.imp (fun _ h => by subst h; exact hInc) _ trustedGetOwned_callees,
          trustedGetOwned_invariants.helper, trustedGetOwned_invariants.real⟩,
        trustedGetOwned_callees, hSl⟩
  · left
    simp only [hIn] at hSl
    exact hSl

end ArraySlots

section ByteArrayOtherSlots
open private checkedCalls from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected trustedCalls)

private theorem byteArrayAvail_slots_id {n : Name}
    (hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList)
    (hNotBA : n ∉ ResidentByteArray.externalDeclarations.toList)
    (m out : Fir.Wasm.Module) (ok : ResidentByteArray.internalizeAvailable m false = .ok out) :
    Slots n n m.functions out.functions := by
  unfold ResidentByteArray.internalizeAvailable at ok
  dsimp only at ok
  split at ok
  · cases ok; exact .refl _ _
  · set ds := ResidentByteArray.externalDeclarations.filter (fun d => m.imports.any (·.declaration? == some d))
    have hStep : ∃ mid, Slots n n m.functions mid.functions ∧
        internalizeSelected mid ds checkedCalls false = .ok out := by
      split at ok
      · obtain ⟨mid, hPure, hSelOk⟩ := Linker.bind_ok ok; cases hPure; exact ⟨m, .refl _ _, hSelOk⟩
      · obtain ⟨mid, hMid, hSelOk⟩ := Linker.bind_ok ok
        exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid (CompiledAbi.mapError_ok hMid), hSelOk⟩
    obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
    have hSl := byteArray_selected_slots (n := n) mid ds checkedCalls out hSelOk
    rw [not_contains_filter hNotBA] at hSl
    exact hMidSlots.trans hSl

private theorem byteArrayTrustedAvail_slots_id {n : Name}
    (hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList)
    (hNotBA : n ∉ ResidentByteArray.externalDeclarations.toList)
    (m out : Fir.Wasm.Module) (ok : ResidentByteArray.internalizeAvailableTrusted m false = .ok out) :
    Slots n n m.functions out.functions := by
  unfold ResidentByteArray.internalizeAvailableTrusted at ok
  dsimp only at ok
  split at ok
  · cases ok; exact .refl _ _
  · set ds := ResidentByteArray.externalDeclarations.filter (fun d => m.imports.any (·.declaration? == some d))
    have hStep : ∃ mid, Slots n n m.functions mid.functions ∧
        internalizeSelected mid ds trustedCalls false = .ok out := by
      split at ok
      · obtain ⟨mid, hPure, hSelOk⟩ := Linker.bind_ok ok; cases hPure; exact ⟨m, .refl _ _, hSelOk⟩
      · obtain ⟨mid, hMid, hSelOk⟩ := Linker.bind_ok ok
        exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid (CompiledAbi.mapError_ok hMid), hSelOk⟩
    obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
    have hSl := byteArray_selected_slots (n := n) mid ds trustedCalls out hSelOk
    rw [not_contains_filter hNotBA] at hSl
    exact hMidSlots.trans hSl

end ByteArrayOtherSlots

/-- Every non-array, non-cache, non-tail `ResidentLinker.Step` preserves probe slots `Slots n n`
for all six `Array` read declarations (`Array.size`, `Array.usize`, `Array.ugetBorrowed`,
`Array.getInternalBorrowed`, `Array.uget`, `Array.getInternal`). -/
theorem arrayRead_other_step_slots_id {n : Name} (hDecl : ArrayReadDecl n)
    {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoArr1 : s ≠ .arraysStrict)
    (hNoArr2 : s ≠ .arraysTrustedStrict)
    (hNoArr3 : s ≠ .arraysAvailable)
    (hNoArr4 : s ≠ .arraysTrustedAvailable)
    {m out : Fir.Wasm.Module} (ok : applyStep false s m = .ok out) :
    Slots n n m.functions out.functions := by
  have hCases : n = `Array.size ∨ n = `Array.usize ∨ n = `Array.ugetBorrowed ∨
      n = `Array.getInternalBorrowed ∨ n = `Array.uget ∨ n = `Array.getInternal := by
    rcases hDecl with (h | h | h | h) | (h | h) <;> tauto
  have hNonFlat : ∀ str : String, n ≠ .str .anonymous str := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> (intro _ h; cases h)
  have hNotBox : n ∉ ResidentScalarBox.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotNum : n ∉ ResidentNumeric.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotArith : n ∉ ResidentNatArithmetic.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotFW : n ∉ ResidentFixedWidth.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotHash : n ∉ ResidentHash.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotName : n ≠ ResidentName.declaration := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotFall : n ∉ ResidentFallback.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotFloat : n ∉ ResidentFloat.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotMod : n ≠ ResidentNatMod.declaration := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotShiftR : n ≠ ResidentNatShift.declaration := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotLog2 : n ≠ ResidentNatShift.log2Declaration := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotPlat : n ≠ ResidentPlatform.declaration := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotUSize : n ∉ ResidentUSize.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotStr : n ∉ ResidentString.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotStrAv : n ∉ ResidentString.availableExternalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hNotBA : n ∉ ResidentByteArray.externalDeclarations.toList := by
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide_names
  have hRtCS : ∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentRuntime.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact callTarget_ne_of_beq_false (by decide +kernel)
  have hArithCS : ∀ x ∈ ResidentNatArithmetic.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentNatArithmetic.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
      (rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact callTarget_ne_of_beq_false (by decide +kernel))
  have hShiftCS : ∀ x ∈ ResidentNatShift.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentNatShift.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact callTarget_ne_of_beq_false (by decide +kernel)
  have hUSizeCS : ∀ x ∈ ResidentUSize.callSiteRewrites.toList, x.target ≠ .declaration n := by
    intro x hx
    simp only [ResidentUSize.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      (rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact callTarget_ne_of_beq_false (by decide +kernel))
  have hPost : Post (fun y => Slots n n m.functions y.functions) (applyStep false s m) := by
    cases s
    case cacheSets => exact absurd rfl hNoCache
    case directSelfTailCallsRequired => simp [isTailCallStep] at hNoTail
    case directSelfTailCallsAvailable => simp [isTailCallStep] at hNoTail
    case arraysStrict => exact absurd rfl hNoArr1
    case arraysTrustedStrict => exact absurd rfl hNoArr2
    case arraysAvailable => exact absurd rfl hNoArr3
    case arraysTrustedAvailable => exact absurd rfl hNoArr4
    case getTag => unfold applyStep; dsimp only; exact HelperExports.transform_post (getTag_slots_id hRtCS m)
    case isShared => unfold applyStep; dsimp only; exact HelperExports.transform_post (isShared_slots_id m)
    case getObjTagNatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (getObjTagNat_slots_id m)
    case readProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (readProj_slots_id m)
    case closureProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureProj_slots_id m)
    case closureMatches => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureMatch_slots_id m)
    case allocator => unfold applyStep; dsimp only; exact HelperExports.transform_post (allocator_slots_id m)
    case constructors => unfold applyStep; dsimp only; exact HelperExports.transform_post (constructors_slots_id m)
    case immediateNaturals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case stringLiterals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case partialApplications => unfold applyStep; dsimp only; exact HelperExports.transform_post (partialApps_slots_id m)
    case setters => unfold applyStep; dsimp only; exact HelperExports.transform_post (setters_slots_id m)
    case tagSetters => unfold applyStep; dsimp only; exact HelperExports.transform_post (tagSetters_slots_id m)
    case increments => unfold applyStep; dsimp only; exact HelperExports.transform_post (inc_slots_id m)
    case releases => unfold applyStep; dsimp only; exact HelperExports.transform_post (releases_slots_id m)
    case scalarBoxesAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (scalarBox_slots_id hNotBox m _)
    case numericStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericStrict_slots_id hNotNum m)
    case numericAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericAvailable_slots_id hNotNum m)
    case bigNumeric => unfold applyStep; dsimp only; exact HelperExports.transform_post (bigNumeric_slots_id hNonFlat m)
    case natArithmeticAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natArith_slots_id hNotArith hArithCS m)
    case fixedWidthAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id hNotFW m)
    case hashAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id hNotHash m)
    case nameAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id hNotName m)
    case fallbacks => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id hNotFall m)
    case fallbacksAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id hNotFall m)
    case floatStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id hNotFloat m)
    case floatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id hNotFloat m)
    case natModStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModStrict_slots_id hNotMod m)
    case natModAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natModAvailable_slots_id hNotMod m)
    case natShiftAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natShift_slots_id hNotShiftR hNotLog2 hShiftCS m)
    case platformAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id hNotPlat m)
    case usizeAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id hNotUSize hUSizeCS m)
    case stringOperations =>
      intro y hy
      unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentString.internalize at hy'
      have hSl := string_selected_slots hNotBox m ResidentString.externalDeclarations y hy'
      have hNo : n ∉ ResidentString.externalDeclarations := fun h => hNotStr (Array.mem_toList_iff.mpr h)
      simp only [Array.contains_iff_mem, hNo, ↓reduceIte] at hSl
      exact hSl
    case stringOperationsAvailable =>
      intro y hy
      unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentString.internalizeAvailable at hy'
      dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · have hSl := string_selected_slots hNotBox m _ y hy'
        rw [not_contains_filter hNotStrAv] at hSl
        simpa using hSl
    case byteArraysAvailable =>
      intro y hy
      unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      exact byteArrayAvail_slots_id hNotBox hNotBA m y hy'
    case byteArraysTrustedAvailable =>
      intro y hy
      unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      exact byteArrayTrustedAvail_slots_id hNotBox hNotBA m y hy'
  exact hPost out ok

/-- Direct `ExternalSlots.Installs` theorem for all four zero-dependency pure-read `Array`
declarations (`Array.size`, `Array.usize`, `Array.ugetBorrowed`, `Array.getInternalBorrowed`)
across EVERY step in `closedApplicationFamilySteps` (and any step other than `.cacheSets`,
tail-call steps, or the three non-trusted-available array steps). -/
theorem arrayReadPure_installs {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoArr1 : s ≠ .arraysStrict)
    (hNoArr2 : s ≠ .arraysTrustedStrict)
    (hNoArr3 : s ≠ .arraysAvailable)
    {n : Name} (hDecl : ArrayReadPureDecl n) :
    Installs ArrayPureHelper n s := by
  by_cases hArr4 : s = .arraysTrustedAvailable
  · subst hArr4; exact arraysTrustedAvailable_installs_pure hDecl
  · intro m out ok
    exact .inl (arrayRead_other_step_slots_id (.inl hDecl) hNoCache hNoTail hNoArr1 hNoArr2 hNoArr3 hArr4 ok)

/-- The complete bundle of trusted `Array` read helpers plus `ResidentReferenceCount.incrementOnceFunction`. -/
def arrayReadHelpers : List Fir.Wasm.Function := [
  trustedSizer,
  trustedUsizer,
  trustedUgetBorrowed,
  trustedGetBorrowed,
  trustedUgetOwned,
  trustedGetOwned,
  once]

/-- Every helper in `arrayReadHelpers` satisfies `ReadHelperInvariants` (so `LinkerStringRead.readHelpers_stay_steps`
and `HelperStays.steps` preserve them intact across every `ResidentLinker.Step`!). -/
theorem arrayReadHelpers_invariants : ∀ f ∈ arrayReadHelpers, ReadHelperInvariants f := by
  intro f hf
  simp only [arrayReadHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trustedSize_invariants
  · exact trustedUsize_invariants
  · exact trustedUgetBorrowed_invariants
  · exact trustedGetBorrowed_invariants
  · exact trustedUgetOwned_invariants
  · exact trustedGetOwned_invariants
  · exact incrementOnce_invariants

end HelperShipping

end FirTalos.Binary.LinkerArrayRead

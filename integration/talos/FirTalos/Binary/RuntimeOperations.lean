module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.ClosedSource
public import FirTalos.Binary.HostedView
public import FirTalos.Binary.HostedNumbers
public import FirTalos.Binary.HostedWrite
public import FirTalos.Binary.HostedIncrement
public import FirTalos.Binary.HostedDelete
public import FirTalos.Binary.HostedDecrement
public import FirTalos.Binary.LinkerAllocCtor
public import FirTalos.Binary.LinkerPartialApply
public import FirTalos.Binary.LinkerBox
public import FirTalos.Binary.LinkerLiteral
public import FirTalos.Binary.HelperStays
public import FirTalos.ConcreteResolver
import all Fir.Wasm.Emit.ResidentAllocator
import all Fir.Wasm.Emit.ResidentClosureAllocation
import all Fir.Wasm.Emit.ResidentConstructor
import all Fir.Wasm.Emit.ResidentFloat
import all Fir.Wasm.Emit.ResidentLiteral
import all Fir.Wasm.Emit.ResidentMutation
import all Fir.Wasm.Emit.ResidentReferenceCount
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentRuntime
import all Fir.Wasm.Validate
import all FirTalos.HostedBackend
import all Fir.Wasm.Emit.ResidentScalarBox

/-!
# Resident runtime operations dispatcher

Central dispatcher closing `HostedInstanceRuns.ResidentOperations` across all 17
proved core `RuntimeOp`s and wiring directly into
`ClosedSource.binaryArtifactRefines_regular_runtime`, structured in two layers so
both `ArtifactRefines` (`HostedStoreRel`, `HostedExhausted`, `ReadableMarked`)
and `RuntimeHeadroom` (`full := fun _ => False`, `ends := fun _ => False`) share
the same 13 read/write/RC/delete/dec dispatch:

- **Reads (`Reading`):** `.isShared`, `.objectProj`, `.usizeProj`, `.getTag` (both direct helper
  call and inline call-site fast path), `.unbox`, `.scalarProj` (both
  `ResidentRuntime` and `ResidentFloat` emitters)
- **Writes / RC (`Writing`):** `.objectSet`, `.usizeSet`, `.scalarSet`, `.setTag`, `.inc`,
  `.delete`, `.dec` (for `amount = 1`, reusing `HelperStays.compiled_ships`)
- **Allocators / Boxing / Literals (`AllocOpCallbacks` / `Allocating`):**
  `.allocCtor`, `.partialApply` (bridging `BinaryNames.prepare` via
  `Renaming.Tables`), `.box` (all 9 emitted helpers across all 7
  `BoxedScalarKind`s), `.literal` (immediate naturals, big naturals, and UTF-8
  strings)

Structure:
1. **Host-resolution bridge** (`resolveHostsIn (.lists CallGuard.strict)`): extracts
   exact `CallGuard.strict.wrap op hf` host entries and adapted import arities.
2. **Helper-adaptation bridge** (`HelperStays.Same` → `FirTalos.function` and
   `n.funcs[idx]?`): lifts helpers preserved up to refined local kinds, and
   discharges `allocateFunction g`, `releaseHeaderFunction`, `recycleFunction g`,
   and `decrementOnceFunction` from `Linker.HeapStart` and `HelperStays.Shipped`.
3. **Layer 1 — Polymorphic 17-way dispatcher** (`CoreOpSpec`, `AllocOpCallbacks`,
   `allocOpCallbacks_of_allocating`, `operation_of_coreOpSpec_poly`,
   `operations_of_core_poly`).
4. **Layer 2 — Concrete `HostedStoreRel` / `ArtifactRefines` specialization**
   (`operation_of_coreOpSpec`, `residentOperations_of_core`,
   `binaryArtifactRefines_regular_core`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.ExecSteps
open FirTalos.Resident.Reuse FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentAllocator (allocateName allocateFunction recycleName recycleFunction
  setFrontierName setFrontierFunction)
open Fir.Wasm.Emit.ResidentRelease (decrementOnceName decrementOnceFunction
  releaseHeaderName releaseHeaderFunction)

open private wordProjection from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (objectProjectionFunction usizeProjectionFunction
  scalarProjectionFunction)
open private deleteAlignedBody deleteLiveBody deleteReleasedBody decrementOnceCall
  checkedDecrementCalls
  from Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (deleteWrapper decrementWrapper)
open FirTalos.Concrete (boxedScalarKind? packedScalarKind representedKind)
open private list_mapM_getElem? from FirTalos.HostedBackend

/-! ## 1. Host-resolution bridge (`resolveHostsIn (.lists CallGuard.strict)`) -/

/-- Recover the symbolic source import and its arities from an adapted import row. -/
theorem import_of_adapted_at {hosted : HostedArtifact} {l : Nat} {imp : Wasm.ImportDecl}
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp) :
    ∃ srcImp, hosted.symbolic.imports[l]? = some srcImp ∧
      imp = FirTalos.importDecl srcImp ∧
      imp.params.length = srcImp.signature.params.size ∧
      imp.results.length = srcImp.signature.results.size := by
  have hRows := (Linker.rows hosted.adaptedFromSource).imports
  rw [hRows, List.getElem?_map, Array.getElem?_toList] at hImp
  cases hAt : hosted.symbolic.imports[l]? with
  | none => rw [hAt] at hImp; cases hImp
  | some srcImp =>
      rw [hAt] at hImp
      cases hImp
      exact ⟨srcImp, rfl, rfl, by simp [FirTalos.importDecl], by simp [FirTalos.importDecl]⟩

/-- From `resolveHostsIn (.lists CallGuard.strict)` on a runtime import slot `l`,
extract the exact strict-guarded reusing host function, adapted arities, and
source-module validity. -/
theorem host_runtime_at_strict {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {l : Nat} {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {op : RuntimeOp}
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime op) :
    ∃ hf : Wasm.HostFn FirTalos.Concrete.Host, reusingFn? op = some hf ∧
      hosts.env.funcs[l]? = some (CallGuard.strict.wrap op hf) ∧
      imp.params.length = op.signature.params.size ∧
      imp.results.length = op.signature.results.size ∧
      Fir.Wasm.validateModule hosted.symbolic = .ok () := by
  obtain ⟨srcImp', hSrc', _, hParams, hResults⟩ := import_of_adapted_at hImp
  cases Option.some.inj (hSrc.symm.trans hSrc')
  obtain ⟨host, hAt, hFnIn, hSig⟩ := resolveHostsIn_runtime_at resolved hSrc hKey
  have hValid : Fir.Wasm.validateModule hosted.symbolic = .ok () := by
    unfold resolveHostsIn at resolved
    cases hV : Fir.Wasm.validateModule hosted.symbolic with
    | error e => simp [hV, Bind.bind, Except.bind, throw] at resolved
    | ok u => cases u; rfl
  simp only [hostFnIn?, Option.map_eq_some_iff] at hFnIn
  obtain ⟨hf, hReuse, hWrap⟩ := hFnIn
  refine ⟨hf, hReuse, ?_, hParams.trans (congrArg (fun s => s.params.size) hSig),
    hResults.trans (congrArg (fun s => s.results.size) hSig), hValid⟩
  simp only [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hAt, Option.map_some, hWrap]

/-- `reusingFn?` specialization lemmas for the core runtime operations. -/
theorem reusingFn?_unbox_of_some {scalar : AbiKind} {hf : Wasm.HostFn FirTalos.Concrete.Host}
    (h : reusingFn? (.unbox scalar) = some hf) :
    ∃ t : ScalarType, scalar = (scalarKind t).abiKind ∧ hf = unboxFn (scalarKind t) := by
  cases scalar <;> simp [reusingFn?, hostFn?, reuseStep?, boxedScalarKind?] at h
  · exact ⟨.uint8, rfl, h.symm⟩
  · exact ⟨.uint16, rfl, h.symm⟩
  · exact ⟨.uint32, rfl, h.symm⟩
  · exact ⟨.uint64, rfl, h.symm⟩
  · exact ⟨.usize, rfl, h.symm⟩
  · exact ⟨.float32, rfl, h.symm⟩
  · exact ⟨.float, rfl, h.symm⟩

theorem reusingFn?_scalarProj_of_some {width off : Nat} {kind : AbiKind}
    {hf : Wasm.HostFn FirTalos.Concrete.Host}
    (h : reusingFn? (.scalarProj width off kind) = some hf) :
    ∃ ty : ScalarType, kind = (scalarKind ty).abiKind ∧
      hf = scalarProjFn width off (scalarKind ty).abiKind := by
  cases kind <;> simp [reusingFn?, hostFn?, reuseStep?, packedScalarKind] at h
  · exact ⟨.uint8, rfl, h.symm⟩
  · exact ⟨.uint16, rfl, h.symm⟩
  · exact ⟨.uint32, rfl, h.symm⟩
  · exact ⟨.uint64, rfl, h.symm⟩
  · exact ⟨.float32, rfl, h.symm⟩
  · exact ⟨.float, rfl, h.symm⟩

theorem reusingFn?_scalarSet_of_some {width off : Nat} {field : AbiKind}
    {hf : Wasm.HostFn FirTalos.Concrete.Host}
    (h : reusingFn? (.scalarSet width off field) = some hf) :
    hf = scalarSetFn width off field := by
  cases field <;> simp [reusingFn?, hostFn?, reuseStep?, packedScalarKind] at h <;> exact h.symm

theorem reusingFn?_box_of_some {kind : BoxedScalarKind} {result : AbiKind}
    {hf : Wasm.HostFn FirTalos.Concrete.Host}
    (h : reusingFn? (.box kind.abiKind result) = some hf) :
    hf = { boxFn kind result with invoke := boxReuse kind } := by
  cases kind <;>
    simp [reusingFn?, hostFn?, reuseStep?, boxedScalarKind?, BoxedScalarKind.abiKind] at h <;>
    exact h.symm

private theorem import_key_eq_of_beq {a e : Fir.Wasm.Import} (h : (a == e) = true) :
    a.key = e.key := by
  cases a with | mk k1 m1 i1 s1 t1 =>
  cases e with | mk k2 m2 i2 s2 t2 =>
    have hK : (k1 == k2) = true := by
      simp only [BEq.beq, Fir.Wasm.instBEqImport.beq, Bool.and_eq_true] at h
      exact h.1
    exact Renaming.keyBEq.eq_of_beq hK

private theorem validateImportPrefix_go_no_runtime :
    ∀ (actual : List Fir.Wasm.Import) (index : Nat),
      Fir.Wasm.validateImportPrefix.go actual index = .ok () →
      ∀ imp ∈ actual, ∀ op, imp.key ≠ .runtime op
  | [], _, _, _, hMem, _ => by cases hMem
  | a :: rest, index, h, imp, hMem, op => by
      unfold Fir.Wasm.validateImportPrefix.go at h
      cases hKeyA : a.key with
      | runtime r => simp [hKeyA, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      | external n =>
          rcases List.mem_cons.mp hMem with rfl | hRest
          · intro hEq; rw [hKeyA] at hEq; cases hEq
          · simp only [hKeyA] at h
            cases hTy : a.externalTypes? with
            | none => simp [hTy, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
            | some ts =>
                simp only [hTy] at h
                cases hSig : ts.signature with
                | error _ => simp [hSig, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
                | ok sig =>
                    simp only [hSig] at h
                    split at h
                    · exact validateImportPrefix_go_no_runtime rest (index + 1) h imp hRest op
                    · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

private theorem validateImportPrefix_runtime_key_mem :
    ∀ (expected actual : List Fir.Wasm.Import) (index : Nat),
      Fir.Wasm.validateImportPrefix expected actual index = .ok () →
      ∀ imp ∈ actual, ∀ op, imp.key = .runtime op → ∃ e ∈ expected, e.key = .runtime op
  | [], actual, index, h, imp, hMem, op, hKey =>
      False.elim (validateImportPrefix_go_no_runtime actual index h imp hMem op hKey)
  | _ :: _, [], _, _, _, hMem, _, _ => by cases hMem
  | e :: es, a :: as, index, h, imp, hMem, op, hKey => by
      unfold Fir.Wasm.validateImportPrefix at h
      split at h
      · next hEq =>
          rcases List.mem_cons.mp hMem with rfl | hRest
          · exact ⟨e, List.mem_cons_self .., (import_key_eq_of_beq hEq).symm.trans hKey⟩
          · obtain ⟨e', hIn, hK⟩ :=
              validateImportPrefix_runtime_key_mem es as (index + 1) h imp hRest op hKey
            exact ⟨e', List.mem_cons_of_mem _ hIn, hK⟩
      · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- Bridge closure target ids from `prepare art.source` back to `art.source`
using `Renaming.Tables` and `validateModule art.source = .ok ()`. -/
theorem partialApply_target_of_prepared {source : Fir.Wasm.Module}
    {l arity fixed targetId : Nat} {fn : Name} {fields : Array AbiKind} {result : AbiKind}
    {srcImp : Fir.Wasm.Import}
    (valid : Fir.Wasm.validateModule source = .ok ())
    (hTables : Renaming.Tables source (prepare source) (reference source))
    (hSrc : source.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.partialApply fn arity fixed fields result))
    (hPrep : ClosureDispatchTable.resolve? (prepare source).closureDispatch (reference source fn) =
      some targetId)
    (hFit : targetId < UInt32.size) :
    ClosureDispatchTable.resolve? source.closureDispatch fn = some targetId := by
  have hOpMem : RuntimeOp.partialApply fn arity fixed fields result ∈ source.runtimeOperations := by
    have hShape := Renaming.valid_shape valid
    obtain ⟨_, _, hPref, _⟩ := (Renaming.imports_iff source).mp hShape.2.1
    obtain ⟨e, hEIn, hEKey⟩ := validateImportPrefix_runtime_key_mem _ _ 0 hPref srcImp
      (by simpa using Array.mem_of_getElem? hSrc) _ hKey
    have hEArr : e ∈ source.runtimeOperations.mapIdx Fir.Wasm.runtimeImport := by
      simpa using hEIn
    obtain ⟨i, hLt, hEq⟩ := Array.mem_iff_getElem.mp hEArr
    have hLtOps : i < source.runtimeOperations.size := by simpa using hLt
    have hAtI : (source.runtimeOperations.mapIdx Fir.Wasm.runtimeImport)[i] =
        Fir.Wasm.runtimeImport i source.runtimeOperations[i] := by simp
    rw [hAtI] at hEq
    have hOpEq : source.runtimeOperations[i] = .partialApply fn arity fixed fields result := by
      have := congrArg Fir.Wasm.Import.key hEq
      rw [hEKey] at this
      simp only [Fir.Wasm.runtimeImport, ImportKey.runtime.injEq] at this
      exact this
    rw [← hOpEq]
    exact Array.getElem_mem hLtOps
  have hFnMem : fn ∈ source.closureDispatch := by
    have hNames := (Renaming.names_iff source).mp (Renaming.valid_shape valid).1
    exact Array.mem_def.mpr ((hNames.2.2.2 _ (by simpa using hOpMem)).1 fn rfl)
  have hTgtEq := hTables.targets fn hFnMem
  have hPrepId : closureTargetId (prepare source).closureDispatch (reference source fn) =
      .ok (UInt32.ofNat targetId) := by
    unfold closureTargetId
    simp [hPrep, uint32Field, hFit]
  rw [hPrepId] at hTgtEq
  symm at hTgtEq
  unfold closureTargetId at hTgtEq
  cases hRes : ClosureDispatchTable.resolve? source.closureDispatch fn with
  | none => rw [hRes] at hTgtEq; cases hTgtEq
  | some idx =>
      simp only [hRes, uint32Field] at hTgtEq
      split at hTgtEq
      · next hIdxFit =>
          simp only [Except.ok.injEq] at hTgtEq
          have hNat := congrArg UInt32.toNat hTgtEq
          rw [UInt32.toNat_ofNat_of_lt' hIdxFit, UInt32.toNat_ofNat_of_lt' hFit] at hNat
          rw [hNat]
      · cases hTgtEq

/-! ## 2. Helper-adaptation bridge (`HelperStays.Same` → `FirTalos.function`) -/

/-- Presence of a generated helper `f` in `linked.functions` at index `i`,
up to `HelperStays.Same` (possibly refined local `AbiKind`s). -/
def HelperAt (linked : Fir.Wasm.Module) (f : Fir.Wasm.Function) (i : Nat) : Prop :=
  ∃ k, linked.functions[i]? = some k ∧ Same f k

/-- Construct `HelperAt` from `k ∈ linked.functions`, `Same f k`, and
`callIndex? linked (.declaration f.name) = some i` on a valid closed module. -/
theorem HelperAt.of_mem_callIndex {linked : Fir.Wasm.Module} {f k : Fir.Wasm.Function} {i : Nat}
    (valid : Fir.Wasm.validateModule linked = .ok ())
    (closed : linked.imports = #[])
    (mem : k ∈ linked.functions)
    (same : Same f k)
    (hIdx : FirTalos.callIndex? linked (.declaration f.name) = some i) :
    HelperAt linked f i := by
  obtain ⟨j, hFind, hAtJ, _⟩ := Linker.find_name valid mem
  rw [same.name] at hFind
  have hCallJ : FirTalos.callIndex? linked (.declaration f.name) = some j := by
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?,
      closed, hFind]
  cases Option.some.inj (hIdx.symm.trans hCallJ)
  exact ⟨k, hAtJ, same⟩

/-- Look up the adapted Wasm function row for any `k ∈ linked.functions`. -/
theorem decoded_func_of_mem {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Fir.Wasm.Function}
    (d : Decoded linked bytes rows decoded) (mem : k ∈ linked.functions) :
    ∃ idx gk,
      FirTalos.callIndex? linked (.declaration k.name) = some idx ∧
      linked.functions[idx]? = some k ∧
      FirTalos.function linked k = .ok gk ∧
      (translated linked rows).funcs[idx]? = some gk := by
  obtain ⟨idx, hFind, hAt, _⟩ := Linker.find_name d.valid mem
  obtain ⟨gk, hRow, hAdapt⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hAt)
  refine ⟨idx, gk, ?_, hAt, hAdapt, hRow⟩
  simp [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?,
    d.closed, hFind]

/-- Look up the symbolic and adapted Wasm function at a declaration call index
in a decoded closed module. -/
theorem decoded_func_of_callIndex {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {name : Name} {idx : Nat}
    (d : Decoded linked bytes rows decoded)
    (hIdx : FirTalos.callIndex? linked (.declaration name) = some idx) :
    ∃ k gk,
      linked.functions[idx]? = some k ∧
      k ∈ linked.functions ∧
      k.name = name ∧
      FirTalos.function linked k = .ok gk ∧
      (translated linked rows).funcs[idx]? = some gk := by
  have hFind : (linked.functions.findIdx? (·.name == name)).map (0 + ·) = some idx := by
    simpa [FirTalos.callIndex?, FirTalos.findImportTarget?, FirTalos.findFunctionTarget?,
      d.closed, OrElse.orElse, Option.orElse] using hIdx
  obtain ⟨j, hFindJ, hEq⟩ := Option.map_eq_some_iff.mp hFind
  have hJEq : j = idx := by omega
  subst hJEq
  obtain ⟨hLt, hName, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFindJ
  have hAt : linked.functions[j]? = some linked.functions[j] := Array.getElem?_eq_getElem hLt
  obtain ⟨gk, hRow, hAdapt⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hAt)
  exact ⟨linked.functions[j], gk, hAt, Array.getElem_mem hLt, eq_of_beq hName, hAdapt, hRow⟩

/-- General `HelperStays.Same` → `FirTalos.function` bridge whenever both
functions receive the same terminal marker. -/
theorem function_of_same {sm : Fir.Wasm.Module} {f k : Fir.Wasm.Function} {gk : Wasm.Function}
    (same : Same f k)
    (adaptedK : FirTalos.function sm k = .ok gk)
    (termEq : FirTalos.functionTerminal sm f = FirTalos.functionTerminal sm k) :
    FirTalos.function sm f = .ok gk := by
  have hLocs : f.locals.toList.map (fun e => FirTalos.abiKind e.snd) =
      k.locals.toList.map (fun e => FirTalos.abiKind e.snd) := by
    have h := congrArg (List.map fun x : FVarId × Fir.Wasm.ValueType => FirTalos.valueType x.2)
      same.locals
    simpa [Linker.slots, Function.comp_def, FirTalos.abiKind] using h.symm
  have hBody : FirTalos.instructions sm f [] f.body = FirTalos.instructions sm k [] k.body := by
    rw [same.body, adapted_same same]
  unfold FirTalos.function at adaptedK ⊢
  rw [same.params, same.results, ← hLocs, ← hBody, ← termEq] at adaptedK
  exact adaptedK

/-- When `Linker.terminal f.body = []` (in particular, any helper ending in `.ret`),
`HelperStays.Same f k` transports `FirTalos.function` unconditionally. -/
theorem function_of_same_terminal_nil {sm : Fir.Wasm.Module} {f k : Fir.Wasm.Function}
    {gk : Wasm.Function}
    (valid : Fir.Wasm.validateModule sm = .ok ())
    (memK : k ∈ sm.functions)
    (same : Same f k)
    (adaptedK : FirTalos.function sm k = .ok gk)
    (hNil : Linker.terminal f.body = []) :
    FirTalos.function sm f = .ok gk := by
  refine function_of_same same adaptedK ?_
  have hK : FirTalos.functionTerminal sm k = [] := by
    rw [Linker.terminal_checked valid memK, same.body, hNil]
  rw [hK]
  cases hChk : Fir.Wasm.checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body with
  | error _ =>
      unfold FirTalos.functionTerminal
      dsimp only
      rw [hChk]
  | ok flow =>
      exact (Linker.functionTerminal_eq (m := sm) (f := f) ⟨flow, hChk⟩).trans hNil

/-- Shortcut for helpers whose body ends in `.ret` (`Linker.terminal f.body = []`). -/
theorem function_of_same_last_ret {sm : Fir.Wasm.Module} {f k : Fir.Wasm.Function}
    {gk : Wasm.Function}
    (valid : Fir.Wasm.validateModule sm = .ok ())
    (memK : k ∈ sm.functions)
    (same : Same f k)
    (adaptedK : FirTalos.function sm k = .ok gk)
    (hLast : f.body.getLast? = some .ret) :
    FirTalos.function sm f = .ok gk :=
  function_of_same_terminal_nil valid memK same adaptedK (by
    rw [Linker.terminal_eq, hLast]; simp [Linker.ends])

/-- When `f` itself passes `Fir.Wasm.checkInstructions` in `sm`, `HelperStays.Same f k`
transports `FirTalos.function` even when `Linker.terminal f.body = [.unreachable]`. -/
theorem function_of_same_checked {sm : Fir.Wasm.Module} {f k : Fir.Wasm.Function}
    {gk : Wasm.Function}
    (valid : Fir.Wasm.validateModule sm = .ok ())
    (memK : k ∈ sm.functions)
    (same : Same f k)
    (adaptedK : FirTalos.function sm k = .ok gk)
    (hChk : ∃ flow, Fir.Wasm.checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
      .ok flow) :
    FirTalos.function sm f = .ok gk := by
  refine function_of_same same adaptedK ?_
  rw [Linker.functionTerminal_eq hChk, Linker.terminal_checked valid memK, same.body]

/-- Obtain `(gk, FirTalos.function art.linked f = .ok gk, n.funcs[i]? = some gk)`
directly from `HelperAt art.linked f i` when `f.body.getLast? = some .ret`. -/
theorem helperAt_adapted_ret {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {f : Fir.Wasm.Function} {i : Nat}
    (d : Decoded linked bytes rows decoded)
    (hAt : HelperAt linked f i)
    (hLast : f.body.getLast? = some .ret) :
    ∃ gk, FirTalos.function linked f = .ok gk ∧ (translated linked rows).funcs[i]? = some gk := by
  obtain ⟨k, hGet, hSame⟩ := hAt
  obtain ⟨gk, hRow, hAdaptK⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hGet)
  exact ⟨gk, function_of_same_last_ret d.valid (Array.mem_of_getElem? hGet) hSame hAdaptK hLast, hRow⟩

/-- Obtain `(gk, FirTalos.function art.linked f = .ok gk, n.funcs[i]? = some gk)`
from `HelperAt art.linked f i` and a `checkInstructions` witness for `f`. -/
theorem helperAt_adapted_checked {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {f : Fir.Wasm.Function} {i : Nat}
    (d : Decoded linked bytes rows decoded)
    (hAt : HelperAt linked f i)
    (hChk : ∃ flow, Fir.Wasm.checkInstructions
      { module := linked, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
      .ok flow) :
    ∃ gk, FirTalos.function linked f = .ok gk ∧ (translated linked rows).funcs[i]? = some gk := by
  obtain ⟨k, hGet, hSame⟩ := hAt
  obtain ⟨gk, hRow, hAdaptK⟩ := list_mapM_getElem? d.translated (Array.getElem?_toList.trans hGet)
  exact ⟨gk, function_of_same_checked d.valid (Array.mem_of_getElem? hGet) hSame hAdaptK hChk, hRow⟩

/-! ### Static `checkInstructions` witnesses for the 5 `.ifElse`-terminated helpers -/

section CheckHelpers

open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

private theorem checkInstructions_append {ctx : CheckContext} {s : Option OperandStack}
    {xs ys : List Fir.Wasm.Instruction} {f1 f2 : Flow}
    (h1 : checkInstructions ctx s xs = .ok f1)
    (h2 : checkInstructions ctx f1.fallthrough ys = .ok f2) :
    checkInstructions ctx s (xs ++ ys) =
      .ok { fallthrough := f2.fallthrough, branches := f1.branches ++ f2.branches } := by
  induction xs generalizing s f1 with
  | nil =>
      rw [checkInstructions] at h1; cases h1
      simp [h2]
  | cons x xs ih =>
      rw [List.cons_append, Fir.Wasm.checkInstructions_cons]
      rw [Fir.Wasm.checkInstructions_cons] at h1
      obtain ⟨fa, ha, h1⟩ := Linker.bind_ok h1
      obtain ⟨fb, hb, h1⟩ := Linker.bind_ok h1
      cases h1
      simp only [ha, ih hb h2, Bind.bind, Except.bind, pure, Except.pure, List.append_assoc]

private theorem valueType_beq_refl (t : Fir.Wasm.ValueType) : (t == t) = true := by
  cases t <;> rfl

section CheckMutation
open private rawAddressPrefix requireLiveConstructor scalarBytes scalarStore u32 checkedOffset
  equalsConst objectParam valueParam addressLocal savedScratchLocal
  from Fir.Wasm.Emit.ResidentMutation
open Fir.Wasm.Emit.ResidentMutation (objectSetFunction usizeSetFunction scalarSetFunction)

private theorem checkInstructions_rawAddress {ctx : CheckContext}
    (hMem : ctx.module.memory.isSome = true)
    (hObj : ctx.localKind? objectParam = some .object)
    (hAddr : ctx.localKind? addressLocal = some .uint32)
    (hScr : ctx.localKind? savedScratchLocal = some .uint32) :
    checkInstructions ctx (some []) rawAddressPrefix = .ok { fallthrough := some [] } := by
  simp [rawAddressPrefix, Fir.Wasm.checkInstructions, checkInstruction,
    checkLoadPhysical, checkStorePhysical,
    hMem, hObj, hAddr, hScr, valueType_beq_refl,
    Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
    Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
    Fir.Wasm.popKinds, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType]

private theorem checkInstructions_requireLiveCtor {ctx : CheckContext}
    {success : List Fir.Wasm.Instruction}
    (hMem : ctx.module.memory.isSome = true)
    (hAddr : ctx.localKind? addressLocal = some .uint32)
    (hSucc : checkInstructions ctx (some []) success = .ok { fallthrough := none }) :
    checkInstructions ctx (some []) (requireLiveConstructor success) = .ok { fallthrough := none } := by
  simp [requireLiveConstructor, equalsConst, u32,
    Fir.Wasm.checkInstructions, checkInstruction,
    checkBinaryPhysical, checkLoadPhysical, hMem, hAddr, hSucc, valueType_beq_refl,
    Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
    Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
    Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
    Bind.bind, Except.bind, pure, Except.pure]

theorem checkInstructions_setTag {sm : Fir.Wasm.Module} {ordinal tag : Nat}
    {f : Fir.Wasm.Function}
    (hMem : sm.memory.isSome = true)
    (hFn : Fir.Wasm.Emit.ResidentMutation.tagSetterFunction ordinal (.setTag tag) = .ok f) :
    ∃ flow, checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
      .ok flow := by
  unfold Fir.Wasm.Emit.ResidentMutation.tagSetterFunction at hFn
  simp only [RuntimeOp.abiWellFormed, ↓reduceIte] at hFn
  split at hFn
  · cases hFn
  · simp only [pure, Except.pure, Except.ok.injEq] at hFn
    let ctx : CheckContext :=
      { module := sm, function := f, locals := (f.params ++ f.locals).toList }
    have hMemC : ctx.module.memory.isSome = true := hMem
    have hRes : ctx.function.results = #[] := by simp [ctx, ← hFn]
    have hObj : ctx.localKind? objectParam = some .object := by
      simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam]
    have hAddr : ctx.localKind? addressLocal = some .uint32 := by
      simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, addressLocal]
    have hScr : ctx.localKind? savedScratchLocal = some .uint32 := by
      simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, addressLocal,
        savedScratchLocal]
    have hPre := checkInstructions_rawAddress (ctx := ctx) hMemC hObj hAddr hScr
    refine ⟨{ fallthrough := none }, ?_⟩
    change checkInstructions ctx (some []) f.body = _
    rw [← hFn]
    exact checkInstructions_append hPre (checkInstructions_requireLiveCtor hMemC hAddr (by
      simp [Fir.Wasm.checkInstructions, checkInstruction, checkStorePhysical,
        hMemC, hAddr, hRes, valueType_beq_refl,
        Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
        Option.mapM, Fir.Wasm.popKinds, Fir.Wasm.AbiKind.refines,
        Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]))

theorem checkInstructions_objectSet {sm : Fir.Wasm.Module} {ordinal index : Nat}
    {field : AbiKind} {f : Fir.Wasm.Function}
    (hMem : sm.memory.isSome = true)
    (hFn : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.objectSet index field) = .ok f) :
    ∃ flow, checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
      .ok flow := by
  unfold Fir.Wasm.Emit.ResidentMutation.setterFunction at hFn
  cases hWf : (RuntimeOp.objectSet index field).abiWellFormed with
  | false => simp [hWf, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFn
  | true =>
      have hField : field = .object ∨ field = .tagged ∨ field = .tobject ∨ field = .erased := by
        cases field <;> simp [RuntimeOp.abiWellFormed, AbiKind.isObjectField] at hWf <;> simp
      simp only [hWf, RuntimeOp.constructorAccess, ↓reduceIte] at hFn
      unfold objectSetFunction checkedOffset Fir.Wasm.ConstructorField.slotOffset at hFn
      by_cases h1 : headerBytes + objectSlotBytes * index < UInt32.size
      · simp only [h1, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hFn
        by_cases h2 : index < UInt32.size
        · simp only [h2, ↓reduceIte, Except.ok.injEq] at hFn
          let ctx : CheckContext :=
            { module := sm, function := f, locals := (f.params ++ f.locals).toList }
          have hMemC : ctx.module.memory.isSome = true := hMem
          have hRes : ctx.function.results = #[] := by simp [ctx, ← hFn]
          have hObj : ctx.localKind? objectParam = some .object := by
            simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam]
          have hVal : ctx.localKind? valueParam = some field := by
            simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, valueParam]
          have hAddr : ctx.localKind? addressLocal = some .uint32 := by
            simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, valueParam,
              addressLocal]
          have hScr : ctx.localKind? savedScratchLocal = some .uint32 := by
            simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, valueParam,
              addressLocal, savedScratchLocal]
          have hPre := checkInstructions_rawAddress (ctx := ctx) hMemC hObj hAddr hScr
          refine ⟨{ fallthrough := none }, ?_⟩
          change checkInstructions ctx (some []) f.body = _
          rw [← hFn]
          exact checkInstructions_append hPre (checkInstructions_requireLiveCtor hMemC hAddr (by
            rcases hField with rfl | rfl | rfl | rfl <;>
              simp [Fir.Wasm.checkInstructions, checkInstruction,
                checkBinaryPhysical, checkLoadPhysical, checkStorePhysical,
                hMemC, hAddr, hVal, hRes, valueType_beq_refl,
                Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
                Fir.Wasm.stackMatches, Fir.Wasm.stackEquivalent, Fir.Wasm.AbiKind.leanCompatible,
                Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
                Bind.bind, Except.bind, pure, Except.pure]))
        · simp only [h2, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hFn; cases hFn
      · simp only [h1, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at hFn
        cases hFn

theorem checkInstructions_usizeSet {sm : Fir.Wasm.Module} {ordinal index : Nat}
    {f : Fir.Wasm.Function}
    (hMem : sm.memory.isSome = true)
    (hFn : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.usizeSet index) = .ok f) :
    ∃ flow, checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
      .ok flow := by
  unfold Fir.Wasm.Emit.ResidentMutation.setterFunction at hFn
  cases hWf : (RuntimeOp.usizeSet index).abiWellFormed with
  | false => simp [hWf, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFn
  | true =>
      simp only [hWf, RuntimeOp.constructorAccess, ↓reduceIte] at hFn
      unfold usizeSetFunction checkedOffset Fir.Wasm.ConstructorField.slotOffset at hFn
      by_cases h1 : headerBytes + objectSlotBytes * index < UInt32.size
      · simp only [h1, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hFn
        by_cases h2 : index < UInt32.size
        · simp only [h2, ↓reduceIte, Except.ok.injEq] at hFn
          let ctx : CheckContext :=
            { module := sm, function := f, locals := (f.params ++ f.locals).toList }
          have hMemC : ctx.module.memory.isSome = true := hMem
          have hRes : ctx.function.results = #[] := by simp [ctx, ← hFn]
          have hObj : ctx.localKind? objectParam = some .object := by
            simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam]
          have hVal : ctx.localKind? valueParam = some .usize := by
            simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, valueParam]
          have hAddr : ctx.localKind? addressLocal = some .uint32 := by
            simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, valueParam,
              addressLocal]
          have hScr : ctx.localKind? savedScratchLocal = some .uint32 := by
            simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, valueParam,
              addressLocal, savedScratchLocal]
          have hPre := checkInstructions_rawAddress (ctx := ctx) hMemC hObj hAddr hScr
          refine ⟨{ fallthrough := none }, ?_⟩
          change checkInstructions ctx (some []) f.body = _
          rw [← hFn]
          exact checkInstructions_append hPre (checkInstructions_requireLiveCtor hMemC hAddr (by
            simp [Fir.Wasm.checkInstructions, checkInstruction,
              checkBinaryPhysical, checkLoadPhysical, checkStorePhysical,
              hMemC, hAddr, hVal, hRes, valueType_beq_refl,
              Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
              Fir.Wasm.stackMatches, Fir.Wasm.stackEquivalent, Fir.Wasm.AbiKind.leanCompatible,
              Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
              Bind.bind, Except.bind, pure, Except.pure]))
        · simp only [h2, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hFn
          cases hFn
      · simp only [h1, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at hFn
        cases hFn

theorem checkInstructions_scalarSet {sm : Fir.Wasm.Module} {ordinal width off : Nat}
    {field : AbiKind} {f : Fir.Wasm.Function}
    (hMem : sm.memory.isSome = true)
    (hFn : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.scalarSet width off field) = .ok f) :
    ∃ flow, checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
      .ok flow := by
  unfold Fir.Wasm.Emit.ResidentMutation.setterFunction at hFn
  cases hWf : (RuntimeOp.scalarSet width off field).abiWellFormed with
  | false => simp [hWf, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFn
  | true =>
      simp only [hWf, RuntimeOp.constructorAccess, ↓reduceIte] at hFn
      unfold scalarSetFunction checkedOffset Fir.Wasm.ConstructorField.scalarOffset
        Fir.Wasm.ConstructorField.slotOffset at hFn
      cases hBytes : scalarBytes field with
      | none => simp only [hBytes, throw, throwThe, MonadExceptOf.throw] at hFn; cases hFn
      | some bytes =>
          have hField : field = .uint8 ∨ field = .uint16 ∨ field = .uint32 ∨
              field = .uint64 ∨ field = .float32 ∨ field = .float := by
            cases field <;> simp [scalarBytes] at hBytes <;> simp
          simp only [hBytes] at hFn
          by_cases h1 : headerBytes + objectSlotBytes * width + off < UInt32.size
          · simp only [h1, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hFn
            by_cases h2 : width < UInt32.size
            · simp only [h2, ↓reduceIte] at hFn
              by_cases h3 : off + bytes < UInt32.size
              · simp only [h3, ↓reduceIte] at hFn
                cases hStore : scalarStore field (u32 (headerBytes + objectSlotBytes * width + off)) with
                | error e => rw [hStore] at hFn; cases hFn
                | ok store =>
                    rw [hStore] at hFn
                    simp only [Except.ok.injEq] at hFn
                    let ctx : CheckContext :=
                      { module := sm, function := f, locals := (f.params ++ f.locals).toList }
                    have hMemC : ctx.module.memory.isSome = true := hMem
                    have hRes : ctx.function.results = #[] := by simp [ctx, ← hFn]
                    have hObj : ctx.localKind? objectParam = some .object := by
                      simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam]
                    have hVal : ctx.localKind? valueParam = some field := by
                      simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, valueParam]
                    have hAddr : ctx.localKind? addressLocal = some .uint32 := by
                      simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, valueParam,
                        addressLocal]
                    have hScr : ctx.localKind? savedScratchLocal = some .uint32 := by
                      simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, valueParam,
                        addressLocal, savedScratchLocal]
                    have hPre := checkInstructions_rawAddress (ctx := ctx) hMemC hObj hAddr hScr
                    have hStoreChk : checkInstructions ctx (some []) store =
                        .ok { fallthrough := some [] } := by
                      rcases hField with rfl | rfl | rfl | rfl | rfl | rfl <;>
                        (simp [scalarStore, pure, Except.pure] at hStore; subst store;
                         simp [Fir.Wasm.checkInstructions, checkInstruction,
                           checkStorePhysical,
                           hMemC, hAddr, hVal, valueType_beq_refl,
                           Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
                           Option.mapM, Fir.Wasm.popKinds, Fir.Wasm.AbiKind.refines,
                           Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure])
                    refine ⟨{ fallthrough := none }, ?_⟩
                    change checkInstructions ctx (some []) f.body = _
                    rw [← hFn]
                    exact checkInstructions_append hPre (checkInstructions_requireLiveCtor hMemC hAddr (by
                      simp [equalsConst, u32,
                        Fir.Wasm.checkInstructions, checkInstruction,
                        checkBinaryPhysical, checkLoadPhysical,
                        hMemC, hAddr, hRes, hStoreChk, valueType_beq_refl,
                        Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
                        Fir.Wasm.stackMatches, Fir.Wasm.stackEquivalent,
                        Fir.Wasm.AbiKind.leanCompatible,
                        Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
                        Bind.bind, Except.bind, pure, Except.pure]))
              · simp only [h3, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hFn; cases hFn
            · simp only [h2, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hFn; cases hFn
          · simp only [h1, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
              MonadExceptOf.throw] at hFn
            cases hFn

end CheckMutation

section CheckIncrement
open private alignedHeapBody liveHeapBody persistentBody incrementBody equalsConst u32
  from Fir.Wasm.Emit.ResidentReferenceCount
open Fir.Wasm.Emit.ResidentReferenceCount (checkedImmediateBody heapBody objectParam oldCountLocal)

theorem checkInstructions_increment {sm : Fir.Wasm.Module} {ordinal amount : Nat}
    {check : Bool} {f : Fir.Wasm.Function}
    (hMem : sm.memory.isSome = true)
    (hFn : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal amount check = .ok f) :
    ∃ flow, checkInstructions
      { module := sm, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
      .ok flow := by
  unfold Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction at hFn
  simp only [pure, Except.pure, Except.ok.injEq] at hFn
  let ctx : CheckContext :=
    { module := sm, function := f, locals := (f.params ++ f.locals).toList }
  have hMemC : ctx.module.memory.isSome = true := hMem
  have hRes : ctx.function.results = #[] := by simp [ctx, ← hFn]
  have hObj : ctx.localKind? objectParam = some .tobject := by
    simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam]
  have hOld : ctx.localKind? oldCountLocal = some .uint32 := by
    simp [ctx, ← hFn, CheckContext.localKind?, Fir.Wasm.findLocalKind?, objectParam, oldCountLocal]
  have hImm : checkInstructions ctx (some []) (checkedImmediateBody check) =
      .ok { fallthrough := none } := by
    cases check <;>
      simp [checkedImmediateBody, Fir.Wasm.checkInstructions, checkInstruction, hRes,
        Fir.Wasm.stackMatches, Bind.bind, Except.bind, pure, Except.pure]
  have hPers : checkInstructions ctx (some []) (persistentBody check) =
      .ok { fallthrough := none } := by
    simp [persistentBody, equalsConst, u32,
      Fir.Wasm.checkInstructions, checkInstruction,
      checkLoadPhysical,
      hMemC, hObj, hRes, hImm, valueType_beq_refl,
      Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
      Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
      Bind.bind, Except.bind, pure, Except.pure]
  have hInc : checkInstructions ctx (some []) (incrementBody amount) =
      .ok { fallthrough := none } := by
    unfold incrementBody
    by_cases hAmt : amount ≤ stickyRefCountThreshold <;>
      (simp only [hAmt, ↓reduceIte];
       simp [Fir.Wasm.checkInstructions, checkInstruction,
         checkBinaryPhysical, checkLoadPhysical, checkStorePhysical,
         hMemC, hObj, hOld, hRes, valueType_beq_refl,
         Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
         Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
         Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
         Bind.bind, Except.bind, pure, Except.pure])
  have hLive : checkInstructions ctx (some []) (liveHeapBody amount check) =
      .ok { fallthrough := none } := by
    simp [liveHeapBody, equalsConst, u32,
      Fir.Wasm.checkInstructions, checkInstruction,
      checkBinaryPhysical, checkLoadPhysical,
      hMemC, hObj, hPers, hInc, valueType_beq_refl,
      Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
      Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
      Bind.bind, Except.bind, pure, Except.pure]
  have hAligned : checkInstructions ctx (some []) (alignedHeapBody amount check) =
      .ok { fallthrough := none } := by
    simp [alignedHeapBody, equalsConst, u32,
      Fir.Wasm.checkInstructions, checkInstruction,
      checkBinaryPhysical, checkLoadPhysical,
      hMemC, hObj, hLive, valueType_beq_refl,
      Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
      Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
      Bind.bind, Except.bind, pure, Except.pure]
  have hHeap : checkInstructions ctx (some []) (heapBody amount check) =
      .ok { fallthrough := none } := by
    simp [heapBody, equalsConst, u32,
      Fir.Wasm.checkInstructions, checkInstruction,
      checkBinaryPhysical, hObj, hImm, hAligned, valueType_beq_refl,
      Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
      Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
      Bind.bind, Except.bind, pure, Except.pure]
  refine ⟨{ fallthrough := none }, ?_⟩
  change checkInstructions ctx (some []) f.body = _
  rw [← hFn]
  simp [Fir.Wasm.checkInstructions, checkInstruction,
    checkBinaryPhysical, hObj, hImm, hHeap, valueType_beq_refl,
    Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
    Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
    Option.mapM, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
    Bind.bind, Except.bind, pure, Except.pure]

end CheckIncrement

section CheckDelete
open Fir.Wasm.Emit.ResidentRelease (objectParam addressLocal)

theorem checkInstructions_delete {sm : Fir.Wasm.Module} {ordinal : Nat}
    (hMem : sm.memory.isSome = true)
    (hRelSig : sm.callSignature? (.declaration releaseHeaderName) =
      some { params := #[.uint32], results := #[] })
    (hRecSig : sm.callSignature? (.declaration recycleName) =
      some { params := #[.uint32], results := #[] }) :
    ∃ flow, checkInstructions
      { module := sm, function := deleteWrapper ordinal true,
        locals := ((deleteWrapper ordinal true).params ++ (deleteWrapper ordinal true).locals).toList }
      (some []) (deleteWrapper ordinal true).body = .ok flow := by
  let ctx : CheckContext :=
    { module := sm, function := deleteWrapper ordinal true,
      locals := ((deleteWrapper ordinal true).params ++ (deleteWrapper ordinal true).locals).toList }
  have hMemC : ctx.module.memory.isSome = true := hMem
  have hRes : ctx.function.results = #[] := rfl
  have hObj : ctx.localKind? objectParam = some .object := by
    simp [ctx, CheckContext.localKind?, Fir.Wasm.findLocalKind?, deleteWrapper, objectParam]
  have hAddr : ctx.localKind? addressLocal = some .uint32 := by
    simp [ctx, CheckContext.localKind?, Fir.Wasm.findLocalKind?, deleteWrapper, objectParam, addressLocal]
  have hRelC : ctx.callSignature? (.declaration releaseHeaderName) =
      some { params := #[.uint32], results := #[] } := by
    simpa [ctx, CheckContext.callSignature?] using hRelSig
  have hRecC : ctx.callSignature? (.declaration recycleName) =
      some { params := #[.uint32], results := #[] } := by
    simpa [ctx, CheckContext.callSignature?] using hRecSig
  have hDelRel : checkInstructions ctx (some []) (deleteReleasedBody true) =
      .ok { fallthrough := none } := by
    simp [deleteReleasedBody, Fir.Wasm.Emit.ResidentRelease.finishReleaseBody,
      Fir.Wasm.checkInstructions, checkInstruction, hAddr, hRelC, hRecC, hRes,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
      Option.mapM, Fir.Wasm.popKinds, Fir.Wasm.AbiKind.refines,
      Bind.bind, Except.bind, pure, Except.pure]
  have hDelLive : checkInstructions ctx (some []) (deleteLiveBody true) =
      .ok { fallthrough := none } := by
    simp [deleteLiveBody, Fir.Wasm.Emit.ResidentRelease.equalsConst,
      Fir.Wasm.Emit.ResidentRelease.u32, Fir.Wasm.checkInstructions, checkInstruction,
      checkBinaryPhysical, checkLoadPhysical, hMemC, hAddr, hDelRel, valueType_beq_refl,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
      Option.mapM, Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
      Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
      Bind.bind, Except.bind, pure, Except.pure]
  have hDelAl : checkInstructions ctx (some []) (deleteAlignedBody true) =
      .ok { fallthrough := none } := by
    simp [deleteAlignedBody, Fir.Wasm.Emit.ResidentRelease.equalsConst,
      Fir.Wasm.Emit.ResidentRelease.u32, Fir.Wasm.checkInstructions, checkInstruction,
      checkBinaryPhysical, checkLoadPhysical, hMemC, hObj, hAddr, hDelLive, valueType_beq_refl,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
      Option.mapM, Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
      Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
      Bind.bind, Except.bind, pure, Except.pure]
  refine ⟨{ fallthrough := none }, ?_⟩
  change checkInstructions ctx (some []) (deleteWrapper ordinal true).body = _
  simp [deleteWrapper, Fir.Wasm.Emit.ResidentRelease.equalsConst,
    Fir.Wasm.Emit.ResidentRelease.u32, Fir.Wasm.checkInstructions, checkInstruction,
    checkBinaryPhysical, hObj, hDelAl, hRes, valueType_beq_refl,
    Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
    Option.mapM, Fir.Wasm.mergeFallthrough, Fir.Wasm.popKinds,
    Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
    Bind.bind, Except.bind, pure, Except.pure]

end CheckDelete

end CheckHelpers

/-! ### Allocator and release-helper lookup from `HeapStart` and `HelperStays.Shipped` -/

/-- The resident allocator `allocateFunction g` is always present and adapted
in a decoded artifact with `HeapStart art.linked g`. -/
theorem allocator_in_decoded {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (d : Decoded linked bytes rows decoded) (hStart : Linker.HeapStart linked g) :
    ∃ allocIdx gAlloc,
      FirTalos.callIndex? linked (.declaration allocateName) = some allocIdx ∧
      FirTalos.function linked (allocateFunction g) = .ok gAlloc ∧
      (translated linked rows).funcs[allocIdx]? = some gAlloc := by
  obtain ⟨idx, gAlloc, hCall, _, hAdapt, hRow⟩ := decoded_func_of_mem d hStart.allocator
  exact ⟨idx, gAlloc, hCall, hAdapt, hRow⟩

/-- The frontier global `g'` tracked by `HelperStays.Shipped` equals `g` from
`Linker.HeapStart art.linked g` (via `setFrontierFunction`'s body). -/
theorem shipped_frontier_eq {linked : Fir.Wasm.Module} {g g' : Nat}
    {df : Fir.Wasm.Function}
    (valid : Fir.Wasm.validateModule linked = .ok ())
    (hStart : Linker.HeapStart linked g)
    (hExported : setFrontierName ∈ linked.exports)
    (hKept : Kept linked.functions
      [recycleFunction g', setFrontierFunction g', releaseHeaderFunction, df]) :
    g' = g := by
  have hMemG : setFrontierFunction g ∈ linked.functions := hStart.setFrontier hExported
  obtain ⟨k, hMemK, hSame⟩ := hKept (setFrontierFunction g') (by simp) ⟨_, hMemG, rfl⟩
  have hEq : k = setFrontierFunction g := by
    obtain ⟨j, hFindJ, hAtJ, _⟩ := Linker.find_name valid hMemG
    have hName : k.name = (setFrontierFunction g).name := hSame.name
    obtain ⟨i', hFindI, hAtI', _⟩ := Linker.find_name valid hMemK
    rw [hName] at hFindI
    cases Option.some.inj (hFindI.symm.trans hFindJ)
    exact Option.some.inj (hAtI'.symm.trans hAtJ)
  subst hEq
  have hBody := hSame.body
  simp only [setFrontierFunction, List.append_assoc, List.cons_append, List.nil_append,
    List.cons.injEq] at hBody
  cases hBody.1
  rfl

/-- Look up a kept helper from `HelperStays.Kept` given its `callIndex?`. -/
private theorem kept_helper_at {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {fs : List Fir.Wasm.Function} {f : Fir.Wasm.Function} {idx : Nat}
    (d : Decoded linked bytes rows decoded)
    (hKept : Kept linked.functions fs)
    (hMemFs : f ∈ fs)
    (hIdx : FirTalos.callIndex? linked (.declaration f.name) = some idx) :
    ∃ k gk,
      linked.functions[idx]? = some k ∧
      k ∈ linked.functions ∧
      Same f k ∧
      FirTalos.function linked k = .ok gk ∧
      (translated linked rows).funcs[idx]? = some gk := by
  obtain ⟨k, gk, hAt, hMemK, hNameK, hAdapt, hRow⟩ := decoded_func_of_callIndex d hIdx
  obtain ⟨k', hMemK', hSame'⟩ := hKept f hMemFs ⟨k, hMemK, hNameK⟩
  have hEq : k' = k := by
    obtain ⟨j, hFindJ, hAtJ, _⟩ := Linker.find_name d.valid hMemK'
    obtain ⟨i, hFindI, hAtI, _⟩ := Linker.find_name d.valid hMemK
    rw [hSame'.name] at hFindJ
    rw [hNameK] at hFindI
    cases Option.some.inj (hFindJ.symm.trans hFindI)
    exact Option.some.inj (hAtJ.symm.trans hAtI)
  subst k'
  exact ⟨k, gk, hAt, hMemK, hSame', hAdapt, hRow⟩

/-- Extract `callIndex?` for any `.declaration target` occurring in `k.body`
when `k ∈ linked.functions` in a decoded module. -/
private theorem callIndex_of_mem_targets {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {k : Fir.Wasm.Function} {target : Name}
    (d : Decoded linked bytes rows decoded)
    (hMem : k ∈ linked.functions)
    (hTarget : CallTarget.declaration target ∈ Linker.targets k.body) :
    ∃ idx, FirTalos.callIndex? linked (.declaration target) = some idx := by
  obtain ⟨_, _, _, _, hAdapt, _⟩ := decoded_func_of_mem d hMem
  unfold FirTalos.function at hAdapt
  obtain ⟨prog, hProg, _⟩ := Linker.bind_ok hAdapt
  exact Linker.targets_found k.body [] prog hProg (.declaration target) hTarget

private theorem releaseHeader_target_in_delete (ordinal : Nat) :
    CallTarget.declaration releaseHeaderName ∈ Linker.targets (deleteWrapper ordinal true).body ∧
    CallTarget.declaration recycleName ∈ Linker.targets (deleteWrapper ordinal true).body := by
  constructor <;>
    simp [deleteWrapper, deleteAlignedBody, deleteLiveBody, deleteReleasedBody,
      Fir.Wasm.Emit.ResidentRelease.finishReleaseBody,
      Fir.Wasm.Emit.ResidentRelease.equalsConst, Linker.targets, Linker.targetsOne]

private theorem decrementOnce_target_in_wrapper {ordinal : Nat} {check : Bool}
    {f : Fir.Wasm.Function} (hW : decrementWrapper ordinal 1 check = .ok f) :
    CallTarget.declaration decrementOnceName ∈ Linker.targets f.body := by
  unfold decrementWrapper at hW
  simp only [Fir.Wasm.Emit.ResidentRelease.checkedWord, show (1 : Nat) < UInt32.size from by decide,
    ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hW
  subst f
  cases check <;>
    simp [checkedDecrementCalls, decrementOnceCall, Linker.targets, Linker.targetsOne]

private theorem release_targets_in_decrementOnce {ds : Array (Array AbiKind)}
    {df : Fir.Wasm.Function} (hMade : decrementOnceFunction ds true = .ok df) :
    CallTarget.declaration releaseHeaderName ∈ Linker.targets df.body ∧
    CallTarget.declaration recycleName ∈ Linker.targets df.body := by
  unfold decrementOnceFunction at hMade
  split at hMade
  · cases hMade
  · obtain ⟨body, hBody, hEq⟩ := Linker.bind_ok hMade
    cases hEq
    unfold Fir.Wasm.Emit.ResidentRelease.decrementOnceBody
      Fir.Wasm.Emit.ResidentRelease.alignedReleaseBody
      Fir.Wasm.Emit.ResidentRelease.liveReleaseBody
      Fir.Wasm.Emit.ResidentRelease.ordinaryReleaseBody
      Fir.Wasm.Emit.ResidentRelease.lastReferenceReleaseBody
      Fir.Wasm.Emit.ResidentRelease.ownedReleaseBody at hBody
    simp only [Bind.bind, Except.bind, pure, Except.pure] at hBody
    cases hDesc : Fir.Wasm.Emit.ResidentRelease.descriptorReleaseBody true ds.toList 0 with
    | error _ => rw [hDesc] at hBody; cases hBody
    | ok descBody =>
        rw [hDesc] at hBody
        cases hBody
        constructor <;>
          simp [Fir.Wasm.Emit.ResidentRelease.opaqueReleaseBody,
            Fir.Wasm.Emit.ResidentRelease.constructorReleaseBody,
            Fir.Wasm.Emit.ResidentRelease.arrayReleaseBody,
            Fir.Wasm.Emit.ResidentRelease.slotReleaseBody,
            Fir.Wasm.Emit.ResidentRelease.finishReleaseBody,
            Fir.Wasm.Emit.ResidentRelease.checkedNoop,
            Fir.Wasm.Emit.ResidentRelease.probeCompleteHeader,
            Fir.Wasm.Emit.ResidentRelease.persistentReleaseBody,
            Fir.Wasm.Emit.ResidentRelease.decrementAboveOneBody,
            Fir.Wasm.Emit.ResidentRelease.equalsConst,
            Linker.targets, Linker.targetsOne]

private theorem recycleFunction_last_ret (g : Nat) :
    (recycleFunction g).body.getLast? = some .ret := by
  unfold recycleFunction
  dsimp only
  simp only [List.append_assoc]
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

/-- From `HelperStays.Shipped` and `HeapStart`, discharge `releaseHeader` and
`recycle` helpers (plus their `callSignature?`s) for `.delete`. -/
theorem delete_helpers_of_shipped {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {ds : Array (Array AbiKind)} {g ordinal : Nat} {wk : Fir.Wasm.Function}
    (d : Decoded linked bytes rows decoded)
    (hStart : Linker.HeapStart linked g)
    (hExported : setFrontierName ∈ linked.exports)
    (hShipped : Shipped ds linked.functions)
    (hMemW : wk ∈ linked.functions)
    (hSameW : Same (deleteWrapper ordinal true) wk) :
    ∃ release recycle rf cf,
      FirTalos.callIndex? linked (.declaration releaseHeaderName) = some release ∧
      FirTalos.callIndex? linked (.declaration recycleName) = some recycle ∧
      FirTalos.function linked releaseHeaderFunction = .ok rf ∧
      (translated linked rows).funcs[release]? = some rf ∧
      FirTalos.function linked (recycleFunction g) = .ok cf ∧
      (translated linked rows).funcs[recycle]? = some cf ∧
      linked.callSignature? (.declaration releaseHeaderName) =
        some { params := #[.uint32], results := #[] } ∧
      linked.callSignature? (.declaration recycleName) =
        some { params := #[.uint32], results := #[] } := by
  obtain ⟨g', df, _, hKept⟩ := hShipped
  have hGEq : g' = g := shipped_frontier_eq d.valid hStart hExported hKept
  subst g'
  have hTgts := releaseHeader_target_in_delete ordinal
  rw [← hSameW.body] at hTgts
  obtain ⟨release, hRelIdx⟩ := callIndex_of_mem_targets d hMemW hTgts.1
  obtain ⟨recycle, hRecIdx⟩ := callIndex_of_mem_targets d hMemW hTgts.2
  obtain ⟨rk, rf, _, hMemR, hSameR, hAdaptR, hRowR⟩ :=
    kept_helper_at (f := releaseHeaderFunction) d hKept (by simp) hRelIdx
  obtain ⟨ck, cf, _, hMemC, hSameC, hAdaptC, hRowC⟩ :=
    kept_helper_at (f := recycleFunction g) d hKept (by simp) hRecIdx
  have hRelAdapt : FirTalos.function linked releaseHeaderFunction = .ok rf :=
    function_of_same_last_ret d.valid hMemR hSameR hAdaptR rfl
  have hRecAdapt : FirTalos.function linked (recycleFunction g) = .ok cf :=
    function_of_same_last_ret d.valid hMemC hSameC hAdaptC (recycleFunction_last_ret g)
  have hRelSig : linked.callSignature? (.declaration releaseHeaderName) =
      some { params := #[.uint32], results := #[] } := by
    obtain ⟨_, _, _, hFind⟩ := Linker.find_name d.valid hMemR
    rw [hSameR.name] at hFind
    change linked.functions.find? (fun x => x.name == releaseHeaderName) = some rk at hFind
    simp [Fir.Wasm.Module.callSignature?, d.closed, hFind, Fir.Wasm.Function.signature,
      hSameR.params, hSameR.results, releaseHeaderFunction]
  have hRecSig : linked.callSignature? (.declaration recycleName) =
      some { params := #[.uint32], results := #[] } := by
    obtain ⟨_, _, _, hFind⟩ := Linker.find_name d.valid hMemC
    rw [hSameC.name] at hFind
    change linked.functions.find? (fun x => x.name == recycleName) = some ck at hFind
    simp [Fir.Wasm.Module.callSignature?, d.closed, hFind, Fir.Wasm.Function.signature,
      hSameC.params, hSameC.results, recycleFunction]
  exact ⟨release, recycle, rf, cf, hRelIdx, hRecIdx, hRelAdapt, hRowR, hRecAdapt, hRowC,
    hRelSig, hRecSig⟩

/-- From `HelperStays.Shipped` and `HeapStart`, discharge `HostedDecrement.Installed`
for `.dec 1 check known`. -/
theorem installed_of_shipped {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {ds : Array (Array AbiKind)} {g self : Nat}
    (d : Decoded linked bytes rows decoded)
    (hStart : Linker.HeapStart linked g)
    (hExported : setFrontierName ∈ linked.exports)
    (hShipped : Shipped ds linked.functions)
    (hOwn : FirTalos.callIndex? linked (.declaration decrementOnceName) = some self) :
    ∃ release recycle,
      ds.size ≤ UInt32.size ∧
      Installed (translated linked rows) self release recycle g
        (closureProgram self recycle ds.toList 0) := by
  obtain ⟨g', df, hMade, hKept⟩ := hShipped
  have hGEq : g' = g := shipped_frontier_eq d.valid hStart hExported hKept
  subst g'
  have hSmall : ds.size ≤ UInt32.size := by
    unfold decrementOnceFunction at hMade
    split at hMade
    · cases hMade
    · omega
  have hDfName : df.name = decrementOnceName := by
    unfold decrementOnceFunction at hMade
    split at hMade
    · cases hMade
    · obtain ⟨_, _, hEq⟩ := Linker.bind_ok hMade; cases hEq; rfl
  obtain ⟨dk, dg, _, hMemD, hSameD, hAdaptD, hRowD⟩ :=
    kept_helper_at (f := df) d hKept (by simp) (by rwa [hDfName])
  have hTgts := release_targets_in_decrementOnce hMade
  rw [← hSameD.body] at hTgts
  obtain ⟨release, hRelIdx⟩ := callIndex_of_mem_targets d hMemD hTgts.1
  obtain ⟨recycle, hRecIdx⟩ := callIndex_of_mem_targets d hMemD hTgts.2
  obtain ⟨rk, rf, _, hMemR, hSameR, hAdaptR, hRowR⟩ :=
    kept_helper_at (f := releaseHeaderFunction) d hKept (by simp) hRelIdx
  obtain ⟨ck, cf, _, hMemC, hSameC, hAdaptC, hRowC⟩ :=
    kept_helper_at (f := recycleFunction g) d hKept (by simp) hRecIdx
  have hRelAdapt : FirTalos.function linked releaseHeaderFunction = .ok rf :=
    function_of_same_last_ret d.valid hMemR hSameR hAdaptR rfl
  have hRecAdapt : FirTalos.function linked (recycleFunction g) = .ok cf :=
    function_of_same_last_ret d.valid hMemC hSameC hAdaptC (recycleFunction_last_ret g)
  have hClosed : (translated linked rows).imports = [] := by simp [translated, d.closed]
  exact ⟨release, recycle, hSmall,
    installed hClosed hMade hSameD hOwn hRelIdx hRecIdx hAdaptD hRowD hRelAdapt hRowR
      hRecAdapt hRowC⟩

/-! ## 3. Float scalar projection over `Reading` -/

/-- Lift `ResidentScalarProj.floatScalarProj_runs` over `Reading` + `heapBase ≤ start`,
so both `ResidentRuntime.scalarProjectionFunction` and `ResidentFloat.scalarProjectionFunction`
are supported for `.scalarProj width off .float`. -/
theorem operation_floatScalarProj_linked {V : Type} {m n : Wasm.Module}
    {env : HostEnv FirTalos.Concrete.Host}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {z : Shape} {start g k i width off : Nat} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f' : Fir.Wasm.Function} {gf : Wasm.Function}
    (reading : Reading R ends start g) (base : heapBase ≤ start)
    (closed : n.imports = []) (emitted : Emitted n)
    (function : Fir.Wasm.Emit.ResidentFloat.scalarProjectionFunction width off = .ok f')
    (adapted : FirTalos.function sm f' = .ok gf) (found : n.funcs[i]? = some gf)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.scalarProj width off .float)
      (scalarProjFn width off .float))) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail rel ran
    obtain ⟨⟨tables, h, am, mem, fine⟩, raw⟩ := strict_return ran
    obtain ⟨u, same, mirrors⟩ := (reading.store rel).memory
    have rel' := mirrors.heapRel mem.1 mem.2.blocks
    obtain ⟨w, v, c, ty, x, rfl, val, ctor, kindEq, ok⟩ := fine
    have hTy : ty = .float := by cases ty <;> first | rfl | cases kindEq
    subst hTy
    obtain ⟨cv, hReadS, hObj⟩ := mem.1.sproj val ctor ok
    obtain ⟨cv', hReadU, hObj'⟩ := rel'.sproj val ctor ok
    have hCvEq : cv = cv' := by cases hObj <;> cases hObj' <;> rfl
    subst hCvEq
    have hReadFloat : ∃ bits, cv = .float64 bits ∧
        readScalarUInt64Field a.host.runtime.heap w width off = .ok bits ∧
        readScalarUInt64Field u w width off = .ok bits := by
      cases hRS : readScalarUInt64Field a.host.runtime.heap w width off with
      | error _ => simp [readScalarField, hRS, Except.map] at hReadS
      | ok b1 =>
          cases hRU : readScalarUInt64Field u w width off with
          | error _ => simp [readScalarField, hRU, Except.map] at hReadU
          | ok b2 =>
              simp [readScalarField, hRS, Except.map] at hReadS
              simp [readScalarField, hRU, Except.map] at hReadU
              cases hReadS
              cases hReadU
              exact ⟨b1, rfl, rfl, rfl⟩
    obtain ⟨bits, rfl, hReadValS, hReadValU⟩ := hReadFloat
    have hAbove : heapBase ≤ w.value := by
      unfold readScalarUInt64Field at hReadValS
      cases hC : readConstructorHeader a.host.runtime.heap w with
      | error e => simp [hC, Bind.bind, Except.bind] at hReadValS
      | ok hdr =>
          unfold readConstructorHeader at hC
          split at hC
          · cases hL : a.host.runtime.heap.readLiveHeader w with
            | error e => simp [hL, liftMemory, Bind.bind, Except.bind] at hC
            | ok hdr' => exact Nat.le_trans base (mirrors.above hL)
          · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hC
    have hRawEq : vs = [.f64 bits] ∧ a' = clearFailure a := by
      simp only [scalarProjFn, scalarProjStep, objectArg, clearFailure,
        Word32.ofUInt32_ofNat_value, hReadValS] at raw
      injection raw with e1 e2
      exact ⟨e1.symm, e2.symm⟩
    obtain ⟨rfl, rfl⟩ := hRawEq
    have hRuns := FirTalos.ResidentScalarProj.floatScalarProj_runs (env := {})
      (module := n) (st := b) (idx := i) (tail := tail) function adapted
      (by rw [closed]; rfl) (by rw [closed]; exact found) same
      (by simpa [Word32.ofUInt32_ofNat_value] using hAbove)
      (by simpa [Word32.ofUInt32_ofNat_value] using hReadValU)
    obtain ⟨N, hRuns⟩ := hRuns
    refine .inl ⟨N, fun fuel hle => ?_⟩
    obtain ⟨out, st, hRun, rfl, hOut⟩ := hRuns fuel hle
    exact ⟨out, st, hRun, by simp [hOut, one], reading.clear rel⟩
  · intro a a' b args tail msg rel ran ended
    rcases strict_trap ran with rfl | ⟨⟨tables, h, am, mem, fine⟩, raw⟩
    · exact absurd ended (reading.refusal _)
    · obtain ⟨_, first, _⟩ := pure_scalarProj (ty := .float) mem.1 mem.1 fine
      cases first.symm.trans raw

/-! ## 4. Layer 1 — `CoreOpSpec`, `AllocOpCallbacks`, and polymorphic 17-way dispatcher -/

/-- Per-call-site installation specification for all **17** proved core
`RuntimeOp`s (`isShared`, `objectProj`, `usizeProj`, `getTag` call + inline, `unbox`,
`scalarProj` runtime + float, `objectSet`, `scalarSet`, `setTag`, `inc`,
`delete`, `dec` with `amount = 1`, `allocCtor`, `partialApply`, `box`,
`literal`).

Designed so `CoreHelperStays` + `HelperStays` op-to-code lemmas discharge it
directly without repeating `allocateFunction g`, `releaseHeaderFunction`,
`recycleFunction g`, or `decrementOnceFunction`. -/
inductive CoreOpSpec (art : BinaryArtifact) (z : Shape) :
    RuntimeOp → Wasm.Program → Prop
  | isShared {i : Nat} :
      HelperAt art.linked Fir.Wasm.Emit.ResidentRuntime.isSharedFunction i →
      CoreOpSpec art z .isShared [.call i]
  | objectProj {i index : Nat} {result : AbiKind} {f : Fir.Wasm.Function} :
      objectProjectionFunction index result = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.objectProj index result) [.call i]
  | usizeProj {i index : Nat} {f : Fir.Wasm.Function} :
      usizeProjectionFunction index = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.usizeProj index) [.call i]
  | getTagCall {i : Nat} :
      HelperAt art.linked Fir.Wasm.Emit.ResidentRuntime.getTagFunction i →
      CoreOpSpec art z .getTag [.call i]
  | getTagInline {i objIdx resIdx : Nat} :
      HelperAt art.linked Fir.Wasm.Emit.ResidentRuntime.getTagFunction i →
      z.own ≤ objIdx → objIdx < z.own + z.extra →
      z.own ≤ resIdx → resIdx < z.own + z.extra →
      CoreOpSpec art z .getTag (getTagInlineProgram objIdx resIdx i)
  | unbox {i : Nat} {kind : BoxedScalarKind} :
      HelperAt art.linked (FirTalos.ResidentUnbox.emittedFunction kind) i →
      CoreOpSpec art z (.unbox kind.abiKind) [.call i]
  | scalarProj {i width off : Nat} {kind : AbiKind} {f : Fir.Wasm.Function} :
      scalarProjectionFunction width off kind = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.scalarProj width off kind) [.call i]
  | floatScalarProj {i width off : Nat} {f : Fir.Wasm.Function} :
      Fir.Wasm.Emit.ResidentFloat.scalarProjectionFunction width off = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.scalarProj width off .float) [.call i]
  | objectSet {i ordinal index : Nat} {field : AbiKind} {f : Fir.Wasm.Function} :
      Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.objectSet index field) = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.objectSet index field) [.call i]
  | usizeSet {i ordinal index : Nat} {f : Fir.Wasm.Function} :
      Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.usizeSet index) = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.usizeSet index) [.call i]
  | scalarSet {i ordinal width off : Nat} {field : AbiKind} {f : Fir.Wasm.Function} :
      Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.scalarSet width off field) = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.scalarSet width off field) [.call i]
  | setTag {i ordinal tag : Nat} {f : Fir.Wasm.Function} :
      Fir.Wasm.Emit.ResidentMutation.tagSetterFunction ordinal (.setTag tag) = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.setTag tag) [.call i]
  | inc {i ordinal amount : Nat} {check : Bool} {f : Fir.Wasm.Function} :
      Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal amount check = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.inc amount check) [.call i]
  | delete {i ordinal : Nat} :
      HelperAt art.linked (deleteWrapper ordinal true) i →
      CoreOpSpec art z .delete [.call i]
  | dec {i ordinal : Nat} {check : Bool} {known : Option Nat} {f : Fir.Wasm.Function} :
      decrementWrapper ordinal 1 check = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.dec 1 check known) [.call i]
  | allocCtor {i ordinal : Nat} {info : Lean.Compiler.LCNF.CtorInfo}
      {fields : Array AbiKind} {result : AbiKind} {f : Fir.Wasm.Function} :
      Fir.Wasm.Emit.ResidentConstructor.constructorFunction ordinal (.allocCtor info fields result) = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.allocCtor info fields result) [.call i]
  | partialApply {i ordinal arity fixed targetId descriptorId : Nat}
      {fn : Name} {fields : Array AbiKind} {result : AbiKind}
      {descriptorIndices : Std.HashMap (Array AbiKind) Nat} {f : Fir.Wasm.Function} :
      ClosureDispatchTable.resolve? (prepare art.source).closureDispatch (reference art.source fn) =
        some targetId →
      targetId < UInt32.size →
      ClosureDescriptorTable.resolve? (prepare art.source).closureDescriptors fields =
        some descriptorId →
      descriptorIndices.get? fields = some descriptorId →
      Fir.Wasm.Emit.ResidentClosureAllocation.partialApplicationFunction
        descriptorIndices ordinal fields result = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.partialApply fn arity fixed fields result)
        [.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i]
  | box {i : Nat} {kind : BoxedScalarKind} {result : AbiKind} {f : Fir.Wasm.Function} :
      BoxFunctionSpec kind result f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.box kind.abiKind result) [.call i]
  | literal {i ordinal : Nat} {value : Lean.Compiler.LCNF.LitValue}
      {result : AbiKind} {f : Fir.Wasm.Function} :
      Fir.Wasm.Emit.ResidentLiteral.literalFunction ordinal (.literal value result) = .ok f →
      HelperAt art.linked f i →
      CoreOpSpec art z (.literal value result) [.call i]

/-- Transport through a change of source while keeping the decoded code and
its placements. Only partial applications read the prepared source tables,
and only their own target needs to agree after renaming. -/
theorem CoreOpSpec.changeSource
    {art : BinaryArtifact} {source : Fir.Wasm.Module} {z : Shape}
    {op : RuntimeOp} {q : Wasm.Program} (spec : CoreOpSpec art z op q)
    (dispatchEq : (prepare source).closureDispatch = (prepare art.source).closureDispatch)
    (descriptorEq : (prepare source).closureDescriptors = (prepare art.source).closureDescriptors)
    (refEq : ∀ fn arity fixed fields result, op = .partialApply fn arity fixed fields result →
      reference source fn = reference art.source fn) :
    CoreOpSpec { art with source := source } z op q := by
  cases spec with
  | isShared hAt => exact .isShared hAt
  | objectProj hFn hAt => exact .objectProj hFn hAt
  | usizeProj hFn hAt => exact .usizeProj hFn hAt
  | getTagCall hAt => exact .getTagCall hAt
  | getTagInline hAt hObjGe hObjLt hResGe hResLt =>
      exact .getTagInline hAt hObjGe hObjLt hResGe hResLt
  | unbox hAt => exact .unbox hAt
  | scalarProj hFn hAt => exact .scalarProj hFn hAt
  | floatScalarProj hFn hAt => exact .floatScalarProj hFn hAt
  | objectSet hFn hAt => exact .objectSet hFn hAt
  | usizeSet hFn hAt => exact .usizeSet hFn hAt
  | scalarSet hFn hAt => exact .scalarSet hFn hAt
  | setTag hFn hAt => exact .setTag hFn hAt
  | inc hFn hAt => exact .inc hFn hAt
  | delete hAt => exact .delete hAt
  | dec hFn hAt => exact .dec hFn hAt
  | allocCtor hFn hAt => exact .allocCtor hFn hAt
  | @partialApply i ordinal arity fixed targetId descriptorId fn fields result
      descriptorIndices f hTarget hTargetLt hDesc hIndices hFn hAt =>
      have target :
          ClosureDispatchTable.resolve? (prepare source).closureDispatch (reference source fn) =
            some targetId := by
        rw [dispatchEq, refEq fn arity fixed fields result rfl]
        exact hTarget
      have desc :
          ClosureDescriptorTable.resolve? (prepare source).closureDescriptors fields =
            some descriptorId := by
        rw [descriptorEq]
        exact hDesc
      exact .partialApply target hTargetLt desc hIndices hFn hAt
  | box hSpec hAt => exact .box hSpec hAt
  | literal hFn hAt => exact .literal hFn hAt

/-! ### `getLast? = some .ret` helpers for `.ret`-terminated generators -/

section LastRetHelpers

open private typedAddressResult from Fir.Wasm.Emit.ResidentConstructor
open private partialApplicationFunctionForKey from Fir.Wasm.Emit.ResidentClosureAllocation
open private retagAddress from Fir.Wasm.Emit.ResidentLiteral
open Fir.Wasm.Emit.ResidentLiteral (naturalFunction stringFunction)

private theorem getLast?_append_of_getLast?_eq {α : Type} {xs ys : List α} {a : α}
    (h : ys.getLast? = some a) : (xs ++ ys).getLast? = some a := by
  have hNe : ys ≠ [] := by intro hNil; simp [hNil] at h
  rw [List.getLast?_append_of_ne_nil xs hNe, h]

private theorem wordProjection_last_ret (name : Lean.Name) (kind : AbiKind) (off : UInt32) :
    (wordProjection name kind off).body.getLast? = some .ret := by
  simp [wordProjection]

private theorem objectProj_last_ret {index : Nat} {result : AbiKind} {f : Fir.Wasm.Function}
    (h : objectProjectionFunction index result = .ok f) : f.body.getLast? = some .ret := by
  unfold objectProjectionFunction at h
  cases hN : Fir.Wasm.Emit.ResidentRuntime.readProjectionName? (.objectProj index result) with
  | none => simp [hN, throw, throwThe, MonadExceptOf.throw] at h
  | some name =>
      simp only [hN] at h
      obtain ⟨_, _, hEq⟩ := Linker.bind_ok h
      cases hEq
      exact wordProjection_last_ret _ _ _

private theorem usizeProj_last_ret {index : Nat} {f : Fir.Wasm.Function}
    (h : usizeProjectionFunction index = .ok f) : f.body.getLast? = some .ret := by
  unfold usizeProjectionFunction at h
  cases hN : Fir.Wasm.Emit.ResidentRuntime.readProjectionName? (.usizeProj index) with
  | none => simp [hN, throw, throwThe, MonadExceptOf.throw] at h
  | some name =>
      simp only [hN] at h
      obtain ⟨_, _, hEq⟩ := Linker.bind_ok h
      cases hEq
      exact wordProjection_last_ret _ _ _

private theorem scalarProj_last_ret {width off : Nat} {kind : AbiKind} {f : Fir.Wasm.Function}
    (h : scalarProjectionFunction width off kind = .ok f) : f.body.getLast? = some .ret := by
  unfold scalarProjectionFunction at h
  cases hN : Fir.Wasm.Emit.ResidentRuntime.readProjectionName? (.scalarProj width off kind) with
  | none => simp [hN, throw, throwThe, MonadExceptOf.throw] at h
  | some name =>
      simp only [hN] at h
      obtain ⟨_, _, hRest⟩ := Linker.bind_ok h
      cases hRest
      simp

private theorem floatScalarProj_last_ret {width off : Nat} {f : Fir.Wasm.Function}
    (h : Fir.Wasm.Emit.ResidentFloat.scalarProjectionFunction width off = .ok f) :
    f.body.getLast? = some .ret := by
  unfold Fir.Wasm.Emit.ResidentFloat.scalarProjectionFunction at h
  by_cases hLt : headerBytes + objectSlotBytes * width + off < UInt32.size
  · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst f
    exact getLast?_append_of_getLast?_eq rfl
  · simp only [hLt, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h

private theorem unbox_last_ret (kind : BoxedScalarKind) :
    (FirTalos.ResidentUnbox.emittedFunction kind).body.getLast? = some .ret := by
  cases kind <;> rfl

private theorem decrementWrapper_last_ret {ordinal : Nat} {check : Bool} {f : Fir.Wasm.Function}
    (h : decrementWrapper ordinal 1 check = .ok f) : f.body.getLast? = some .ret := by
  unfold decrementWrapper at h
  obtain ⟨_, _, hEq⟩ := Linker.bind_ok h
  cases hEq
  simp

private theorem constructorFunction_last_ret {ordinal : Nat} {info : Lean.Compiler.LCNF.CtorInfo}
    {fields : Array AbiKind} {result : AbiKind} {f : Fir.Wasm.Function}
    (h : Fir.Wasm.Emit.ResidentConstructor.constructorFunction ordinal
      (.allocCtor info fields result) = .ok f) :
    f.body.getLast? = some .ret := by
  unfold Fir.Wasm.Emit.ResidentConstructor.constructorFunction at h
  by_cases hWf : (RuntimeOp.allocCtor info fields result).abiWellFormed = true
  · simp only [hWf, ↓reduceIte] at h
    by_cases hEmpty : (decide (info.size = 0) && decide (info.usize = 0) && decide (info.ssize = 0)) = true
    · simp only [hEmpty, ↓reduceIte] at h
      by_cases hTag : info.cidx ≤ maxImmediatePayload
      · simp only [hTag, ↓reduceIte] at h
        obtain ⟨_, _, hEq⟩ := Linker.bind_ok h
        cases hEq
        rfl
      · simp [hTag, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := Linker.bind_ok h
      obtain ⟨_, _, h⟩ := Linker.bind_ok h
      obtain ⟨_, _, h⟩ := Linker.bind_ok h
      obtain ⟨_, _, h⟩ := Linker.bind_ok h
      obtain ⟨_, _, h⟩ := Linker.bind_ok h
      cases h
      dsimp only
      exact getLast?_append_of_getLast?_eq rfl
  · simp [hWf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

private theorem partialApply_last_ret
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat} {ordinal : Nat}
    {fields : Array AbiKind} {result : AbiKind} {f : Fir.Wasm.Function}
    (h : Fir.Wasm.Emit.ResidentClosureAllocation.partialApplicationFunction
      descriptorIndices ordinal fields result = .ok f) :
    f.body.getLast? = some .ret := by
  unfold Fir.Wasm.Emit.ResidentClosureAllocation.partialApplicationFunction
    partialApplicationFunctionForKey at h
  by_cases hObj : result.isObjectLike = true
  · simp only [hObj, ↓reduceIte] at h
    cases hD : descriptorIndices.get? fields with
    | none => rw [hD] at h; cases h
    | some _ =>
        rw [hD] at h
        obtain ⟨_, _, h⟩ := Linker.bind_ok h
        obtain ⟨_, _, h⟩ := Linker.bind_ok h
        obtain ⟨_, _, h⟩ := Linker.bind_ok h
        obtain ⟨_, _, h⟩ := Linker.bind_ok h
        cases h
        dsimp only
        exact getLast?_append_of_getLast?_eq rfl
  · simp [hObj, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

private theorem box_last_ret {kind : BoxedScalarKind} {result : AbiKind} {f : Fir.Wasm.Function}
    (spec : BoxFunctionSpec kind result f) : f.body.getLast? = some .ret := by
  cases spec <;> rfl

private theorem literal_last_ret {ordinal : Nat} {value : Lean.Compiler.LCNF.LitValue}
    {result : AbiKind} {f : Fir.Wasm.Function}
    (h : Fir.Wasm.Emit.ResidentLiteral.literalFunction ordinal (.literal value result) = .ok f) :
    f.body.getLast? = some .ret := by
  unfold Fir.Wasm.Emit.ResidentLiteral.literalFunction at h
  by_cases hWf : (RuntimeOp.literal value result).abiWellFormed = true
  · simp only [hWf, ↓reduceIte] at h
    cases value with
    | nat v =>
        unfold naturalFunction at h
        by_cases hIs : Fir.Wasm.Emit.ResidentLiteral.isNaturalLiteral (.literal (.nat v) result) = true
        · simp only [hIs, ↓reduceIte] at h
          by_cases hSmall : v ≤ maxImmediatePayload
          · simp only [hSmall, ↓reduceIte] at h
            obtain ⟨_, _, hEq⟩ := Linker.bind_ok h
            cases hEq
            rfl
          · simp only [hSmall, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := Linker.bind_ok h
            obtain ⟨_, _, h⟩ := Linker.bind_ok h
            cases h
            dsimp only
            exact getLast?_append_of_getLast?_eq rfl
        · simp [hIs, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | str s =>
        unfold stringFunction at h
        by_cases hIs : (result == .object || result == .tobject) = true
        · simp only [hIs, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := Linker.bind_ok h
          obtain ⟨_, _, h⟩ := Linker.bind_ok h
          cases h
          dsimp only
          exact getLast?_append_of_getLast?_eq rfl
        · simp only [hIs, Bind.bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw] at h
          cases h
    | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [hWf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

end LastRetHelpers

/-- Parameterized callbacks for the 4 allocating core operations (`.allocCtor`,
`.partialApply`, `.box`, `.literal`), polymorphic over
`(V, env, env', R, view, full, ends, start, g)`:
- Host lookup premises are stated against the resolved strict environment `env`
  (`hosts.env`), while the four `Operation` conclusions target `env'`.
- Standard `ArtifactRefines` callers instantiate this with `env' := env` via
  `allocOpCallbacks_of_allocating` (using `Allocating n R view full ends start g`).
- Resource-headroom callers (`RuntimeHeadroom`, with `full := fun _ => False`,
  `ends := fun _ => False`, and `env' := boundedEnv hosts.env` at a 65536-page
  cap) supply their 4 no-OOM callbacks directly against `env'`, reusing all 11
  read/write/RC/delete/dec proofs from `operation_of_coreOpSpec_poly` via `lift`. -/
structure AllocOpCallbacks {V : Type}
    (art : BinaryArtifact) (m n : Wasm.Module)
    (env env' : HostEnv FirTalos.Concrete.Host)
    (R : Store FirTalos.Concrete.Host → Store Unit → Prop)
    (view : Store Unit → V) (full : Store Unit → Prop)
    (ends : Store FirTalos.Concrete.Host → Prop)
    (start g : Nat) : Prop where
  allocCtor :
    ∀ {z : Shape} {k i ordinal allocIdx : Nat}
      {info : Lean.Compiler.LCNF.CtorInfo} {fields : Array AbiKind} {result : AbiKind}
      {imp : ImportDecl} {f : Fir.Wasm.Function} {gf gAlloc : Wasm.Function},
      n.imports = [] → Emitted n → n.memIs64 = false →
      Fir.Wasm.Emit.ResidentConstructor.constructorFunction ordinal
        (.allocCtor info fields result) = .ok f →
      FirTalos.function art.linked f = .ok gf →
      FirTalos.callIndex? art.linked (.declaration allocateName) = some allocIdx →
      FirTalos.function art.linked (allocateFunction g) = .ok gAlloc →
      n.funcs[i]? = some gf →
      n.funcs[allocIdx]? = some gAlloc →
      m.imports[k]? = some imp →
      imp.results.length = 1 →
      env.funcs[k]? = some (CallGuard.strict.wrap (.allocCtor info fields result)
        { allocCtorFn info fields result with invoke := allocCtorReuse info fields }) →
      Operation m n env' R view full ends z k [.call i]
  partialApply :
    ∀ {z : Shape} {k i ordinal allocIdx arity fixed targetId descriptorId : Nat}
      {fn : Name} {fields : Array AbiKind} {result : AbiKind}
      {imp : ImportDecl} {descriptorIndices : Std.HashMap (Array AbiKind) Nat}
      {f : Fir.Wasm.Function} {gf gAlloc : Wasm.Function},
      (∀ {a b}, R a b → ClosureDispatchTable.resolve? a.host.closureDispatch fn = some targetId) →
      (∀ {a b}, R a b → ClosureDescriptorTable.resolve? a.host.closureDescriptors fields = some descriptorId) →
      descriptorIndices.get? fields = some descriptorId →
      n.imports = [] → Emitted n → n.memIs64 = false →
      Fir.Wasm.Emit.ResidentClosureAllocation.partialApplicationFunction
        descriptorIndices ordinal fields result = .ok f →
      FirTalos.function art.linked f = .ok gf →
      FirTalos.callIndex? art.linked (.declaration allocateName) = some allocIdx →
      FirTalos.function art.linked (allocateFunction g) = .ok gAlloc →
      n.funcs[i]? = some gf →
      n.funcs[allocIdx]? = some gAlloc →
      m.imports[k]? = some imp →
      imp.results.length = 1 →
      env.funcs[k]? = some (CallGuard.strict.wrap
        (.partialApply fn arity fixed fields result)
        { partialApplyFn fn arity fixed fields result with
          invoke := partialApplyReuse fn arity fixed fields }) →
      Operation m n env' R view full ends z k
        [.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i]
  box :
    ∀ {z : Shape} {k i allocIdx : Nat} {kind : BoxedScalarKind} {result : AbiKind}
      {imp : ImportDecl} {f : Fir.Wasm.Function} {gf gAlloc : Wasm.Function},
      BoxFunctionSpec kind result f →
      n.imports = [] → Emitted n → n.memIs64 = false →
      FirTalos.callIndex? art.linked (.declaration allocateName) = some allocIdx →
      FirTalos.function art.linked (allocateFunction g) = .ok gAlloc →
      n.funcs[allocIdx]? = some gAlloc →
      FirTalos.function art.linked f = .ok gf →
      n.funcs[i]? = some gf →
      m.imports[k]? = some imp →
      imp.results.length = 1 →
      env.funcs[k]? = some (CallGuard.strict.wrap (.box kind.abiKind result)
        { boxFn kind result with invoke := boxReuse kind }) →
      Operation m n env' R view full ends z k [.call i]
  literal :
    ∀ {z : Shape} {k i allocIdx ordinal : Nat}
      {value : Lean.Compiler.LCNF.LitValue} {result : AbiKind}
      {imp : ImportDecl} {hf : Wasm.HostFn FirTalos.Concrete.Host}
      {f : Fir.Wasm.Function} {gf gAlloc : Wasm.Function},
      Fir.Wasm.Emit.ResidentLiteral.literalFunction ordinal (.literal value result) = .ok f →
      reusingFn? (.literal value result) = some hf →
      n.imports = [] → Emitted n → n.memIs64 = false →
      FirTalos.callIndex? art.linked (.declaration allocateName) = some allocIdx →
      FirTalos.function art.linked (allocateFunction g) = .ok gAlloc →
      n.funcs[allocIdx]? = some gAlloc →
      FirTalos.function art.linked f = .ok gf →
      n.funcs[i]? = some gf →
      m.imports[k]? = some imp →
      imp.params.length = 0 →
      imp.results.length = 1 →
      env.funcs[k]? = some (CallGuard.strict.wrap (.literal value result) hf) →
      Operation m n env' R view full ends z k [.call i]

/-- Standard `AllocOpCallbacks` (`env' := env`) from any
`Allocating n R view full ends start g`. -/
theorem allocOpCallbacks_of_allocating {V : Type}
    {art : BinaryArtifact} {m n : Wasm.Module} {env : HostEnv FirTalos.Concrete.Host}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g : Nat}
    (alloc : Allocating n R view full ends start g) :
    AllocOpCallbacks art m n env env R view full ends start g where
  allocCtor hClosed hEmitted hMem32 hFn hAdapt hCallAlloc hAllocAd hFound hAllocFnd hImp hRes hHost :=
    operation_allocCtor_reuse alloc hClosed hEmitted hMem32 hFn hAdapt hCallAlloc hAllocAd
      hFound hAllocFnd hImp hRes hHost
  partialApply hTgt hDesc hDescEmit hClosed hEmitted hMem32 hFn hAdapt hCallAlloc hAllocAd
      hFound hAllocFnd hImp hRes hHost :=
    operation_partialApply_reuse alloc hTgt hDesc hDescEmit hClosed hEmitted hMem32 hFn hAdapt
      hCallAlloc hAllocAd hFound hAllocFnd hImp hRes hHost
  box hSpec hClosed hEmitted hMem32 hCallAlloc hAllocAd hAllocFnd hAdapt hFound hImp hRes hHost :=
    operation_box alloc hSpec hClosed hEmitted hMem32
      (fun _ => hCallAlloc) (fun _ => hAllocAd) (fun _ => hAllocFnd)
      hAdapt hFound hImp hRes hHost
  literal hFn hReuse hClosed hEmitted hMem32 hCallAlloc hAllocAd hAllocFnd hAdapt hFound hImp
      hParams hRes hHost :=
    operation_literal alloc hFn hReuse hClosed hEmitted hMem32
      (fun _ => hCallAlloc) (fun _ => hAllocAd) (fun _ => hAllocFnd)
      hAdapt hFound hImp hParams hRes hHost

/-! ### Individual per-op polymorphic dispatch lemmas (Layer 1 building blocks) -/

section PerOpDispatch

theorem operation_isShared_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i : Nat} {z : Shape} {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (reading : Reading R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime .isShared)
    (hAt : HelperAt art.linked Fir.Wasm.Emit.ResidentRuntime.isSharedFunction i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt rfl
  exact operation_isShared_linked reading (by simp [translated, d.closed]) (translated_emitted d)
    hAdapt hFound hImp (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_objectProj_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i index : Nat} {result : AbiKind} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (reading : Reading R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.objectProj index result))
    (hFn : objectProjectionFunction index result = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt (objectProj_last_ret hFn)
  exact operation_objectProj_linked reading (by simp [translated, d.closed]) (translated_emitted d)
    hFn hAdapt hFound hImp (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_usizeProj_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i index : Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (reading : Reading R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.usizeProj index))
    (hFn : usizeProjectionFunction index = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt (usizeProj_last_ret hFn)
  exact operation_usizeProj_linked reading (by simp [translated, d.closed]) (translated_emitted d)
    hFn hAdapt hFound hImp (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_getTagCall_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i : Nat} {z : Shape} {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (reading : Reading R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime .getTag)
    (hAt : HelperAt art.linked Fir.Wasm.Emit.ResidentRuntime.getTagFunction i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt rfl
  exact operation_getTag_linked reading (by simp [translated, d.closed]) (translated_emitted d)
    hAdapt hFound hImp (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_getTagInline_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i objIdx resIdx : Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (reading : Reading R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime .getTag)
    (hAt : HelperAt art.linked Fir.Wasm.Emit.ResidentRuntime.getTagFunction i)
    (hObjGe : z.own ≤ objIdx) (hObjLt : objIdx < z.own + z.extra)
    (hResGe : z.own ≤ resIdx) (hResLt : resIdx < z.own + z.extra) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l
      (getTagInlineProgram objIdx resIdx i) := by
  obtain ⟨hf, hReuse, hHost, hParamsLen, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt rfl
  exact operation_getTag_inline_linked reading (by simp [translated, d.closed]) (translated_emitted d)
    hAdapt hFound hImp
    (by simpa [RuntimeOp.signature] using hParamsLen)
    (by simpa [RuntimeOp.signature] using hResultsLen)
    hHost hObjGe hObjLt hResGe hResLt

theorem operation_unbox_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i : Nat} {kind : BoxedScalarKind} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hBase : heapBase ≤ start)
    (reading : Reading R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.unbox kind.abiKind))
    (hAt : HelperAt art.linked (FirTalos.ResidentUnbox.emittedFunction kind) i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  obtain ⟨t, hKindEq, rfl⟩ := reusingFn?_unbox_of_some hReuse
  have hSk : scalarKind t = kind := by
    cases t <;> cases kind <;> first | rfl | cases hKindEq
  rw [← hSk] at hAt
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt (unbox_last_ret _)
  rw [hKindEq] at hHost
  exact operation_unbox_linked reading hBase (by simp [translated, d.closed]) (translated_emitted d)
    hAdapt hFound hImp (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_scalarProj_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i width off : Nat} {kind : AbiKind} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (reading : Reading R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.scalarProj width off kind))
    (hFn : scalarProjectionFunction width off kind = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  obtain ⟨ty, hKindEq, rfl⟩ := reusingFn?_scalarProj_of_some hReuse
  rw [hKindEq] at hFn hHost
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt (scalarProj_last_ret hFn)
  exact operation_scalarProj_linked reading (by simp [translated, d.closed]) (translated_emitted d)
    hFn hAdapt hFound hImp (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_floatScalarProj_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i width off : Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hBase : heapBase ≤ start)
    (reading : Reading R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.scalarProj width off .float))
    (hFn : Fir.Wasm.Emit.ResidentFloat.scalarProjectionFunction width off = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, packedScalarKind, ↓reduceIte,
    Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt (floatScalarProj_last_ret hFn)
  exact operation_floatScalarProj_linked reading hBase (by simp [translated, d.closed])
    (translated_emitted d) hFn hAdapt hFound hImp
    (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_objectSet_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal index : Nat} {field : AbiKind} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (writing : Writing R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.objectSet index field))
    (hFn : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.objectSet index field) = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, _, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨gf, hAdapt, hFound⟩ :=
    helperAt_adapted_checked d hAt (checkInstructions_objectSet d.hasMemory hFn)
  exact operation_objectSet_linked writing (by simp [translated, d.closed]) (translated_emitted d)
    hFn hAdapt hFound hImp hHost

theorem operation_usizeSet_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal index : Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (writing : Writing R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.usizeSet index))
    (hFn : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.usizeSet index) = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, _, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨gf, hAdapt, hFound⟩ :=
    helperAt_adapted_checked d hAt (checkInstructions_usizeSet d.hasMemory hFn)
  exact operation_usizeSet_linked writing (by simp [translated, d.closed]) (translated_emitted d)
    hFn hAdapt hFound hImp hHost

theorem operation_scalarSet_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal width off : Nat} {field : AbiKind} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (writing : Writing R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.scalarSet width off field))
    (hFn : Fir.Wasm.Emit.ResidentMutation.setterFunction ordinal (.scalarSet width off field) = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, _, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  have hHf := reusingFn?_scalarSet_of_some hReuse
  subst hHf
  obtain ⟨gf, hAdapt, hFound⟩ :=
    helperAt_adapted_checked d hAt (checkInstructions_scalarSet d.hasMemory hFn)
  exact operation_scalarSet_linked writing (by simp [translated, d.closed]) (translated_emitted d)
    hFn hAdapt hFound hImp hHost

theorem operation_setTag_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal tag : Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (writing : Writing R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.setTag tag))
    (hFn : Fir.Wasm.Emit.ResidentMutation.tagSetterFunction ordinal (.setTag tag) = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, _, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  have hFits : tag < UInt32.size := by
    unfold Fir.Wasm.Emit.ResidentMutation.tagSetterFunction at hFn
    simp only [RuntimeOp.abiWellFormed, ↓reduceIte] at hFn
    split at hFn
    · cases hFn
    · omega
  obtain ⟨gf, hAdapt, hFound⟩ :=
    helperAt_adapted_checked d hAt (checkInstructions_setTag d.hasMemory hFn)
  exact operation_setTag_linked writing (by simp [translated, d.closed]) (translated_emitted d)
    hFits hFn hAdapt hFound hImp hHost

theorem operation_inc_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal amount : Nat} {check : Bool} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (writing : Writing R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.inc amount check))
    (hFn : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal amount check = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, _, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨gf, hAdapt, hFound⟩ :=
    helperAt_adapted_checked d hAt (checkInstructions_increment d.hasMemory hFn)
  exact operation_increment_linked writing (by simp [translated, d.closed]) (translated_emitted d)
    hFn hAdapt hFound hImp hHost

theorem operation_delete_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal : Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hStart : Linker.HeapStart art.linked g)
    (hExported : setFrontierName ∈ art.linked.exports)
    (hShipped : Shipped art.source.closureDescriptors art.linked.functions)
    (writing : Writing R ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime .delete)
    (hAt : HelperAt art.linked (deleteWrapper ordinal true) i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, _, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨wk, hGetW, hSameW⟩ := hAt
  obtain ⟨release, recycle, rf, cf, hRelIdx, hRecIdx, hRelAd, hRelFnd, hRecAd, hRecFnd,
    hRelSig, hRecSig⟩ :=
    delete_helpers_of_shipped d hStart hExported hShipped (Array.mem_of_getElem? hGetW) hSameW
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_checked d ⟨wk, hGetW, hSameW⟩
    (checkInstructions_delete d.hasMemory hRelSig hRecSig)
  exact operation_delete_linked writing (by simp [translated, d.closed]) (translated_emitted d)
    hAdapt hFound hRelIdx hRecIdx hRelAd hRelFnd hRecAd hRecFnd hImp hHost

theorem operation_dec_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal : Nat} {check : Bool} {known : Option Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hStart : Linker.HeapStart art.linked g)
    (hExported : setFrontierName ∈ art.linked.exports)
    (hShipped : Shipped art.source.closureDescriptors art.linked.functions)
    (writing : Writing R ends start g)
    (hDescriptorsEq : ∀ {a b}, R a b → a.host.closureDescriptors = closureDescriptors hosted.symbolic)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.dec 1 check known))
    (hWrap : decrementWrapper ordinal 1 check = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, _, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨wk, hGetW, hSameW⟩ := hAt
  have hTgt := decrementOnce_target_in_wrapper hWrap
  rw [← hSameW.body] at hTgt
  obtain ⟨self, hOwn⟩ := callIndex_of_mem_targets d (Array.mem_of_getElem? hGetW) hTgt
  obtain ⟨release, recycle, hSmall, hInst⟩ :=
    installed_of_shipped d hStart hExported hShipped hOwn
  obtain ⟨gf, hAdapt, hFound⟩ :=
    helperAt_adapted_ret d ⟨wk, hGetW, hSameW⟩ (decrementWrapper_last_ret hWrap)
  exact operation_decrement_linked writing
    (fun rel => (hDescriptorsEq rel).trans (by simp [closureDescriptors, hSame]))
    (by simp [translated, d.closed]) (translated_emitted d) hWrap hAdapt hFound hSmall hOwn
    hInst hImp hHost

theorem operation_allocCtor_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {env' : HostEnv FirTalos.Concrete.Host}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal : Nat} {info : Lean.Compiler.LCNF.CtorInfo}
    {fields : Array AbiKind} {result : AbiKind} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hStart : Linker.HeapStart art.linked g)
    (allocOps : AllocOpCallbacks art hosted.adapted.wasmModule (translated art.linked rows)
      hosts.env env' R view full ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.allocCtor info fields result))
    (hFn : Fir.Wasm.Emit.ResidentConstructor.constructorFunction ordinal
      (.allocCtor info fields result) = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReuse
  subst hReuse
  obtain ⟨allocIdx, gAlloc, hCallAlloc, hAllocAd, hAllocFnd⟩ := allocator_in_decoded d hStart
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt (constructorFunction_last_ret hFn)
  exact allocOps.allocCtor (by simp [translated, d.closed]) (translated_emitted d)
    (by simp [translated, Wasm.Module.memIs64, hStart.memory])
    hFn hAdapt hCallAlloc hAllocAd hFound hAllocFnd hImp
    (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_partialApply_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {env' : HostEnv FirTalos.Concrete.Host}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal arity fixed targetId descriptorId : Nat}
    {fn : Name} {fields : Array AbiKind} {result : AbiKind}
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (hTables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hStart : Linker.HeapStart art.linked g)
    (hDispatchEq : ∀ {a b}, R a b → a.host.closureDispatch = closureDispatch hosted.symbolic)
    (hDescriptorsEq : ∀ {a b}, R a b → a.host.closureDescriptors = closureDescriptors hosted.symbolic)
    (allocOps : AllocOpCallbacks art hosted.adapted.wasmModule (translated art.linked rows)
      hosts.env env' R view full ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.partialApply fn arity fixed fields result))
    (hPrepTgt : ClosureDispatchTable.resolve? (prepare art.source).closureDispatch
      (reference art.source fn) = some targetId)
    (hTgtFit : targetId < UInt32.size)
    (hPrepDesc : ClosureDescriptorTable.resolve? (prepare art.source).closureDescriptors fields =
      some descriptorId)
    (hDescEmit : descriptorIndices.get? fields = some descriptorId)
    (hFn : Fir.Wasm.Emit.ResidentClosureAllocation.partialApplicationFunction
      descriptorIndices ordinal fields result = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z l
      [.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, hValidSrc⟩ :=
    host_runtime_at_strict resolved hImp hSrc hKey
  cases hAll : fields.all representedKind with
  | false => simp [reusingFn?, hostFn?, reuseStep?, hAll] at hReuse
  | true =>
      simp only [reusingFn?, hostFn?, reuseStep?, hAll, representedKind, Bool.and_self,
        ↓reduceIte, Option.map_some, Option.some.injEq] at hReuse
      subst hReuse
      have hSrcTgt : ClosureDispatchTable.resolve? art.source.closureDispatch fn = some targetId :=
        partialApply_target_of_prepared (hSame ▸ hValidSrc) hTables (hSame ▸ hSrc) hKey
          hPrepTgt hTgtFit
      have hSrcDesc : ClosureDescriptorTable.resolve? art.source.closureDescriptors fields =
          some descriptorId := by
        simpa [hTables.descriptors] using hPrepDesc
      obtain ⟨allocIdx, gAlloc, hCallAlloc, hAllocAd, hAllocFnd⟩ := allocator_in_decoded d hStart
      obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt (partialApply_last_ret hFn)
      exact allocOps.partialApply
        (fun rel => by rw [hDispatchEq rel]; simpa [closureDispatch, hSame] using hSrcTgt)
        (fun rel => by rw [hDescriptorsEq rel]; simpa [closureDescriptors, hSame] using hSrcDesc)
        hDescEmit (by simp [translated, d.closed]) (translated_emitted d)
        (by simp [translated, Wasm.Module.memIs64, hStart.memory])
        hFn hAdapt hCallAlloc hAllocAd hFound hAllocFnd hImp
        (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_box_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {env' : HostEnv FirTalos.Concrete.Host}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i : Nat} {kind : BoxedScalarKind} {result : AbiKind} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hStart : Linker.HeapStart art.linked g)
    (allocOps : AllocOpCallbacks art hosted.adapted.wasmModule (translated art.linked rows)
      hosts.env env' R view full ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.box kind.abiKind result))
    (hSpec : BoxFunctionSpec kind result f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, _, hResultsLen, _⟩ := host_runtime_at_strict resolved hImp hSrc hKey
  have hHf := reusingFn?_box_of_some hReuse
  subst hHf
  obtain ⟨allocIdx, gAlloc, hCallAlloc, hAllocAd, hAllocFnd⟩ := allocator_in_decoded d hStart
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt (box_last_ret hSpec)
  exact allocOps.box hSpec (by simp [translated, d.closed]) (translated_emitted d)
    (by simp [translated, Wasm.Module.memIs64, hStart.memory])
    hCallAlloc hAllocAd hAllocFnd hAdapt hFound hImp
    (by simpa [RuntimeOp.signature] using hResultsLen) hHost

theorem operation_literal_core {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {env' : HostEnv FirTalos.Concrete.Host}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l i ordinal : Nat} {value : Lean.Compiler.LCNF.LitValue}
    {result : AbiKind} {z : Shape}
    {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import} {f : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hStart : Linker.HeapStart art.linked g)
    (allocOps : AllocOpCallbacks art hosted.adapted.wasmModule (translated art.linked rows)
      hosts.env env' R view full ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime (.literal value result))
    (hFn : Fir.Wasm.Emit.ResidentLiteral.literalFunction ordinal (.literal value result) = .ok f)
    (hAt : HelperAt art.linked f i) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z l [.call i] := by
  obtain ⟨hf, hReuse, hHost, hParamsLen, hResultsLen, _⟩ :=
    host_runtime_at_strict resolved hImp hSrc hKey
  obtain ⟨allocIdx, gAlloc, hCallAlloc, hAllocAd, hAllocFnd⟩ := allocator_in_decoded d hStart
  obtain ⟨gf, hAdapt, hFound⟩ := helperAt_adapted_ret d hAt (literal_last_ret hFn)
  exact allocOps.literal hFn hReuse (by simp [translated, d.closed]) (translated_emitted d)
    (by simp [translated, Wasm.Module.memIs64, hStart.memory])
    hCallAlloc hAllocAd hAllocFnd hAdapt hFound hImp
    (by simpa [RuntimeOp.signature] using hParamsLen)
    (by simpa [RuntimeOp.signature] using hResultsLen)
    hHost

end PerOpDispatch

/-- **Polymorphic 17-family core runtime operations dispatcher.**
Dispatches all 13 read/write/RC/delete/dec operations once for ANY
`(V, env', R, view, full, ends, start, g)` (transporting them from `hosts.env`
to `env'` via `lift`), and delegates the 4 allocating operations (`.allocCtor`,
`.partialApply`, `.box`, `.literal`) to `allocOps`. -/
theorem operation_of_coreOpSpec_poly {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {env' : HostEnv FirTalos.Concrete.Host}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g l : Nat} {z : Shape} {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    {op : RuntimeOp} {q : Wasm.Program}
    (d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (hTables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hStart : Linker.HeapStart art.linked g)
    (hExported : setFrontierName ∈ art.linked.exports)
    (hShipped : Shipped art.source.closureDescriptors art.linked.functions)
    (hBase : heapBase ≤ start)
    (reading : Reading R ends start g)
    (writing : Writing R ends start g)
    (hDispatchEq : ∀ {a b}, R a b → a.host.closureDispatch = closureDispatch hosted.symbolic)
    (hDescriptorsEq : ∀ {a b}, R a b → a.host.closureDescriptors = closureDescriptors hosted.symbolic)
    (lift : ∀ {z k imp q},
      hosted.adapted.wasmModule.imports[k]? = some imp →
      Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z k q →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z k q)
    (allocOps : AllocOpCallbacks art hosted.adapted.wasmModule (translated art.linked rows)
      hosts.env env' R view full ends start g)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime op)
    (spec : CoreOpSpec art z op q) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z l q := by
  cases spec with
  | isShared hAt =>
      exact lift hImp (operation_isShared_core d resolved reading hImp hSrc hKey hAt)
  | objectProj hFn hAt =>
      exact lift hImp (operation_objectProj_core d resolved reading hImp hSrc hKey hFn hAt)
  | usizeProj hFn hAt =>
      exact lift hImp (operation_usizeProj_core d resolved reading hImp hSrc hKey hFn hAt)
  | getTagCall hAt =>
      exact lift hImp (operation_getTagCall_core d resolved reading hImp hSrc hKey hAt)
  | getTagInline hAt hObjGe hObjLt hResGe hResLt =>
      exact lift hImp (operation_getTagInline_core d resolved reading hImp hSrc hKey hAt
        hObjGe hObjLt hResGe hResLt)
  | unbox hAt =>
      exact lift hImp (operation_unbox_core d resolved hBase reading hImp hSrc hKey hAt)
  | scalarProj hFn hAt =>
      exact lift hImp (operation_scalarProj_core d resolved reading hImp hSrc hKey hFn hAt)
  | floatScalarProj hFn hAt =>
      exact lift hImp (operation_floatScalarProj_core d resolved hBase reading hImp hSrc hKey hFn hAt)
  | objectSet hFn hAt =>
      exact lift hImp (operation_objectSet_core d resolved writing hImp hSrc hKey hFn hAt)
  | usizeSet hFn hAt =>
      exact lift hImp (operation_usizeSet_core d resolved writing hImp hSrc hKey hFn hAt)
  | scalarSet hFn hAt =>
      exact lift hImp (operation_scalarSet_core d resolved writing hImp hSrc hKey hFn hAt)
  | setTag hFn hAt =>
      exact lift hImp (operation_setTag_core d resolved writing hImp hSrc hKey hFn hAt)
  | inc hFn hAt =>
      exact lift hImp (operation_inc_core d resolved writing hImp hSrc hKey hFn hAt)
  | delete hAt =>
      exact lift hImp (operation_delete_core d resolved hStart hExported hShipped writing hImp hSrc hKey hAt)
  | dec hWrap hAt =>
      exact lift hImp (operation_dec_core d hSame resolved hStart hExported hShipped writing hDescriptorsEq
        hImp hSrc hKey hWrap hAt)
  | allocCtor hFn hAt =>
      exact operation_allocCtor_core d resolved hStart allocOps hImp hSrc hKey hFn hAt
  | partialApply hPrepTgt hTgtFit hPrepDesc hDescEmit hFn hAt =>
      exact operation_partialApply_core d hSame hTables resolved hStart hDispatchEq hDescriptorsEq
        allocOps hImp hSrc hKey hPrepTgt hTgtFit hPrepDesc hDescEmit hFn hAt
  | box hSpec hAt =>
      exact operation_box_core d resolved hStart allocOps hImp hSrc hKey hSpec hAt
  | literal hFn hAt =>
      exact operation_literal_core d resolved hStart allocOps hImp hSrc hKey hFn hAt

/-- **Polymorphic operations-table dispatcher** for any `Linker.linked_of_layout`
instantiation (including both `HostedStoreRel` with `env' := hosts.env` and
`RuntimeHeadroom`'s `full := fun _ => False, ends := fun _ => False,
env' := boundedEnv hosts.env` instantiation). -/
theorem operations_of_core_poly {V : Type}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {env' : HostEnv FirTalos.Concrete.Host}
    {R : Store FirTalos.Concrete.Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store FirTalos.Concrete.Host → Prop}
    {start g : Nat}
    (d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (hTables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (runtime : RuntimeOnly art.source)
    (hStart : Linker.HeapStart art.linked g)
    (hExported : setFrontierName ∈ art.linked.exports)
    (hShipped : Shipped art.source.closureDescriptors art.linked.functions)
    (hBase : heapBase ≤ start)
    (reading : Reading R ends start g)
    (writing : Writing R ends start g)
    (hDispatchEq : ∀ {a b}, R a b → a.host.closureDispatch = closureDispatch hosted.symbolic)
    (hDescriptorsEq : ∀ {a b}, R a b → a.host.closureDescriptors = closureDescriptors hosted.symbolic)
    (lift : ∀ {z k imp q},
      hosted.adapted.wasmModule.imports[k]? = some imp →
      Operation hosted.adapted.wasmModule (translated art.linked rows) hosts.env R view full ends z k q →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view full ends z k q)
    (allocOps : AllocOpCallbacks art hosted.adapted.wasmModule (translated art.linked rows)
      hosts.env env' R view full ends start g)
    (installed : ∀ j l srcImp op q,
      (Linker.table (prepare art.source) art.linked code ρ).code j l q →
      art.source.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table (prepare art.source) art.linked code ρ).shape j) op q) :
    ∀ j l imp q,
      (Linker.table (prepare art.source) art.linked code ρ).code j l q →
      hosted.adapted.wasmModule.imports[l]? = some imp →
      Operation hosted.adapted.wasmModule (translated art.linked rows) env'
        R view full ends
        ((Linker.table (prepare art.source) art.linked code ρ).shape j) l q := by
  intro j l imp q hCode hImp
  obtain ⟨srcImp, hSrc, _, _, _⟩ := import_of_adapted_at hImp
  have hSrcArt : art.source.imports[l]? = some srcImp := hSame ▸ hSrc
  obtain ⟨op, hKey⟩ := runtime srcImp (Array.mem_of_getElem? hSrcArt)
  exact operation_of_coreOpSpec_poly d hSame hTables resolved hStart hExported hShipped
    hBase reading writing hDispatchEq hDescriptorsEq lift allocOps hImp hSrc hKey
    (installed j l srcImp op q hCode hSrcArt hKey)

/-! ## 5. Layer 2 — Concrete `HostedStoreRel` & `ClosedSource.binaryArtifactRefines_regular_runtime` -/

/-- Concrete `HostedStoreRel` specialization of `operation_of_coreOpSpec_poly`. -/
theorem operation_of_coreOpSpec
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    {g l : Nat} {z : Shape} {imp : Wasm.ImportDecl} {srcImp : Fir.Wasm.Import}
    {op : RuntimeOp} {q : Wasm.Program}
    (d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (hTables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (hStart : Linker.HeapStart art.linked g)
    (hExported : setFrontierName ∈ art.linked.exports)
    (hShipped : Shipped art.source.closureDescriptors art.linked.functions)
    (hImp : hosted.adapted.wasmModule.imports[l]? = some imp)
    (hSrc : hosted.symbolic.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime op)
    (spec : CoreOpSpec art z op q) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
    Reading R HostedExhausted start g →
    Writing R HostedExhausted start g →
    Allocating n R (shows (observer n [] init)) (ReadableMarked n g) HostedExhausted start g →
    Operation m n hosts.env R (shows (observer n [] init)) (ReadableMarked n g) HostedExhausted z l q := by
  intro n m T start R reading writing alloc
  exact operation_of_coreOpSpec_poly d hSame hTables resolved hStart hExported hShipped
    (by show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide)
    reading writing (fun rel => rel.dispatchEq) (fun rel => rel.descriptorsEq)
    (fun _ op => op) (allocOpCallbacks_of_allocating alloc) hImp hSrc hKey spec

/-- Assemble `HostedInstanceRuns.ResidentOperations` from `CoreOpSpec` on a
`RuntimeOnly` artifact. -/
theorem residentOperations_of_core
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {code : Linker.Code} {ρ : Nat → Nat}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (hSame : hosted.symbolic = art.source)
    (hTables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (runtime : RuntimeOnly art.source)
    (hExported : setFrontierName ∈ art.linked.exports)
    (hShipped : Shipped art.source.closureDescriptors art.linked.functions)
    (installed : ∀ j l srcImp op q,
      (Linker.table (prepare art.source) art.linked code ρ).code j l q →
      art.source.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table (prepare art.source) art.linked code ρ).shape j) op q) :
    ResidentOperations art hosted code ρ rows hosts tgt init := by
  intro g hStart reading writing alloc
  exact operations_of_core_poly d hSame hTables resolved runtime hStart hExported hShipped
    (by show heapBase ≤ linkedReportFinish art.linked; rw [hStart.finish]; decide)
    reading writing (fun rel => rel.dispatchEq) (fun rel => rel.descriptorsEq)
    (fun _ op => op) (allocOpCallbacks_of_allocating alloc) installed

/-- End-to-end binary refinement for regular exports whose runtime
operations are installed according to `CoreOpSpec`. Wires `residentOperations_of_core`,
`HelperStays.compiled_ships`, and `compileBinaryArtifact_success_has_linked_exports`
directly into `ClosedSource.binaryArtifactRefines_regular_runtime`. -/
theorem binaryArtifactRefines_regular_core_all
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {code : Linker.Code} {ρ : Nat → Nat}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (regular : (mod.metaOf entry).initClass = .regular)
    (installed : ∀ j l srcImp op q,
      (Linker.table (prepare artifact.artifact.source) artifact.artifact.linked code ρ).code j l q →
      artifact.artifact.source.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec artifact.artifact
        ((Linker.table (prepare artifact.artifact.source) artifact.artifact.linked code ρ).shape j)
        op q) :
    let art := artifact.artifact
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol)
      (LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches)
      (RelatedStart (binaryHeapRel art))
      (SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry)
      (binaryModel.Behaves tgt) := by
  have hCompiled :=
    (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have hShipped := compiled_ships hCompiled
  have hExports :=
    Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ hCompiled
  have hSetFrontExported : setFrontierName ∈ artifact.artifact.linked.exports := by
    rw [hExports.2.2.1]
    simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
  refine binaryArtifactRefines_regular_runtime artifact h accepted empty runtime layout regular ?_
  intro hSame hTables hosts resolved rows decoded d input init _ _
  exact residentOperations_of_core d hSame hTables resolved runtime hSetFrontExported hShipped installed

-- Preserve the named argument `result` for existing callers.
set_option linter.unusedVariables false in
/-- Keep the nonempty-result interface for existing refinement clients. -/
theorem binaryArtifactRefines_regular_core
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {code : Linker.Code} {ρ : Nat → Nat}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (runtime : RuntimeOnly artifact.artifact.source)
    (layout : Linker.Layout (prepare artifact.artifact.source) artifact.artifact.linked code ρ)
    (regular : (mod.metaOf entry).initClass = .regular)
    (result : (artifact.abi : HostedAbi).results ≠ [])
    (installed : ∀ j l srcImp op q,
      (Linker.table (prepare artifact.artifact.source) artifact.artifact.linked code ρ).code j l q →
      artifact.artifact.source.imports[l]? = some srcImp →
      srcImp.key = .runtime op →
      CoreOpSpec artifact.artifact
        ((Linker.table (prepare artifact.artifact.source) artifact.artifact.linked code ρ).shape j)
        op q) :
    let art := artifact.artifact
    ArtifactRefines artifact Eq (ResultRel mod src (binaryHeapRel art))
      (binaryValidCut tgt art artifact.exportSymbol)
      (LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches)
      (RelatedStart (binaryHeapRel art))
      (SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry)
      (binaryModel.Behaves tgt) :=
  binaryArtifactRefines_regular_core_all artifact h accepted empty runtime layout regular installed

end FirTalos.Linking

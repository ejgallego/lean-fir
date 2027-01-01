module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.LinkerCall
public import FirTalos.Binary.LinkerSameMemory
public import FirTalos.ResidentMark

/-!
# Resident lazy-cache publication (`cacheSet`) for the linking theorem

This file proves that the helpers emitted by `ResidentCache.cacheSetFunction`
match the hosted `cacheSetStep` / `persistGlobalValue` semantics for every
well-formed `AbiKind`:

1. **Non-object-like kinds** (`kind.isObjectLike = false`, covering `.reuseToken`
   and all 7 scalar kinds `.uint8`, `.uint16`, `.uint32`, `.uint64`, `.usize`,
   `.float32`, `.float`): `cacheSetFunction` leaves linear memory and globals
   untouched and returns the physical value unchanged (`cacheSet_scalar_runs`,
   `operation_cacheSet_scalar`), with ZERO `Header.ExactWords` required.
2. **Object-like kinds** (`.object`, `.tagged`, `.tobject`), **without**
   persistent-floor retention (`persistentFloorIndex = none`): `cacheSetFunction`
   calls `fir_mark_persistent` (via `FirTalos.ResidentMark.mark_runs`) and
   returns the physical object word unchanged (`cacheSet_object_runs`,
   `cacheSet_object_implements`, `operation_cacheSet_object`).
3. **Object-like kinds**, **with** persistent-floor retention
   (`persistentFloorIndex = some floorIdx`, the `retainedObjectCache` path of
   `ResidentCache.internalizeCacheSets`): `cacheSetFunction` checks that
   `fir_heap_frontier` is not `ResidentAllocator.oomFrontierMark` (`0xFFFFFFFF`),
   then calls `fir_mark_persistent`, copies the current allocator frontier from
   `fir_heap_frontier` into global `floorIdx`, and returns the physical object
   word unchanged (`cacheSet_object_floor_runs`,
   `cacheSet_object_floor_implements`, `operation_cacheSet_object_floor`).
   Because `oomFrontierMark = 0xFFFFFFFF` is unaligned (`0xFFFFFFFF % 8 = 7 ≠ 0`),
   any genuine heap-aligned 32-bit frontier (`ValidAlignedFrontier`, derived
   automatically from `MemoryState.FrontierInvariant.cursorAligned`) rules out
   the `oomFrontierMark` branch without any ad-hoc side condition.
4. **`.erased`**: `cacheSetFunction_erased_unsupported` proves that
   `cacheSetFunction` rejects `.cacheSet decl .erased` with
   `.error .unsupportedOperation` (matching `RuntimeOp.abiWellFormed`).

No global `Header.ExactWords` assumption is ever made; object persistence consumes
only the finite `SpecHeap.Marks` derivation for the actual call operand.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.ExecSteps FirTalos.ResidentMark
open Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentAllocator

open Fir.Wasm.Emit.ResidentCache (cacheSetFunction markPersistentFunction markPersistentName
  objectParam)

private theorem adapted_body_eq {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {prog : Wasm.Program} (adapted : FirTalos.function sm f = .ok g)
    (body : FirTalos.instructions sm f [] f.body = .ok prog) :
    g.body = prog ++ FirTalos.functionTerminal sm f := by
  unfold FirTalos.function at adapted
  simp only [body, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at adapted
  subst g
  rfl

/-! ## 1. Allocator frontier helper (`fir_heap_frontier`) and aligned frontier invariant -/

/-- A linked-store allocator frontier global holding a genuine heap-aligned
32-bit address (`w.toNat % target.heapAlignment = 0`, matching
`MemoryState.FrontierInvariant.cursorAligned` and `StoreView.frontier`).
Because `ResidentAllocator.oomFrontierMark = 0xFFFFFFFF` is unaligned
(`0xFFFFFFFF % 8 = 7 ≠ 0`), any valid aligned frontier is automatically
distinct from `oomFrontierMark`. -/
def ValidAlignedFrontier (w : UInt32) : Prop :=
  w.toNat % target.heapAlignment = 0

theorem validAlignedFrontier_ne_oomFrontierMark {w : UInt32}
    (hValid : ValidAlignedFrontier w) :
    w ≠ oomFrontierMark := by
  intro hEq
  rw [hEq] at hValid
  simp [ValidAlignedFrontier, oomFrontierMark, target] at hValid

theorem validAlignedFrontier_of_cursorAligned {cursor : Nat}
    (hAligned : cursor % target.heapAlignment = 0) :
    ValidAlignedFrontier (UInt32.ofNat cursor) := by
  unfold ValidAlignedFrontier
  rw [UInt32.toNat_ofNat']
  change (cursor % 4294967296) % 8 = 0
  change cursor % 8 = 0 at hAligned
  omega

theorem validAlignedFrontier_of_frontierInvariant {s : MemoryState}
    (hInv : s.FrontierInvariant) :
    ValidAlignedFrontier (UInt32.ofNat s.heapCursor) :=
  validAlignedFrontier_of_cursorAligned hInv.cursorAligned

private theorem frontierFunction_body_adapted {sm : Fir.Wasm.Module}
    (frontierGlobalIdx : Nat) :
    FirTalos.instructions sm (frontierFunction frontierGlobalIdx) []
      (frontierFunction frontierGlobalIdx).body =
      .ok [.globalGet frontierGlobalIdx, .ret] := by
  simp [frontierFunction, FirTalos.instructions, FirTalos.instruction,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Running `ResidentAllocator.frontierFunction frontierGlobalIdx` returns the
current value stored in global `frontierGlobalIdx` without modifying the store. -/
theorem frontier_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {frontierGlobalIdx frontierFnIdx : Nat} {g : Wasm.Function}
    {b : Store Unit} {v : Value} {tail : List Value}
    (adapted : FirTalos.function sm (frontierFunction frontierGlobalIdx) = .ok g)
    (notImport : n.imports[frontierFnIdx]? = none)
    (found : n.funcs[frontierFnIdx - n.imports.length]? = some g)
    (frontierAt : b.globals.globals[frontierGlobalIdx]? = some v) :
    TerminatesWith {} n frontierFnIdx b tail
      (fun final values => final = b ∧ values = v :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body = [.globalGet frontierGlobalIdx, .ret] ++
      FirTalos.functionTerminal sm (frontierFunction frontierGlobalIdx) :=
    adapted_body_eq adapted (frontierFunction_body_adapted frontierGlobalIdx)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 0 := by rw [paramsEq]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hResults : g.results.length = 1 := by rw [resultsEq]; rfl
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_zero, List.reverse_nil, List.cons_append, List.nil_append,
    Wasm.wp_globalGet_cons, frontierAt, Wasm.wp_ret_cons,
    FirTalos.Correctness.FunctionBodyPost, hResults, List.take_succ_cons,
    List.drop_zero]
  exact ⟨trivial, trivial⟩

/-! ## 2. Emitted shape and adapter equations for `cacheSetFunction` -/

/-- `ResidentCache.cacheSetFunction` rejects `.cacheSet decl .erased`
(matching `RuntimeOp.abiWellFormed`). -/
theorem cacheSetFunction_erased_unsupported (ordinal : Nat) (decl : Lean.Name)
    (floorIdx? : Option Nat := none) :
    cacheSetFunction ordinal (.cacheSet decl .erased) floorIdx? =
      .error .unsupportedOperation := by
  simp [cacheSetFunction, RuntimeOp.abiWellFormed, throw, throwThe, MonadExceptOf.throw]

private theorem cacheSetFunction_fields {ordinal : Nat} {decl : Lean.Name}
    {kind : AbiKind} {floorIdx? : Option Nat} {f : Fir.Wasm.Function}
    (emitted : cacheSetFunction ordinal (.cacheSet decl kind) floorIdx? = .ok f) :
    kind ≠ .erased ∧
    f.params = #[(objectParam, kind)] ∧
    f.results = #[kind] ∧
    f.locals = #[] ∧
    f.body =
      (let persist : List Fir.Wasm.Instruction :=
        if kind.isObjectLike then
          [.localGet objectParam, .call (.declaration markPersistentName)]
        else []
       match floorIdx? with
       | none => persist
       | some index => [
           .call (.declaration frontierName),
           .i32Const .uint32 oomFrontierMark,
           .i32Eq,
           .ifElse
             [.localGet objectParam, .i32Const .uint32 1, .i32And,
               .localGet objectParam, .i32Eqz, .i32Or, .ifElse [] [.unreachable]]
             (persist ++ [.call (.declaration frontierName),
               .globalSet index .uint32])]) ++
      [.localGet objectParam, .ret] := by
  unfold cacheSetFunction at emitted
  cases hWf : (RuntimeOp.cacheSet decl kind).abiWellFormed with
  | false =>
      simp [hWf, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at emitted
  | true =>
      have hNotErased : kind ≠ .erased := by
        cases kind <;> simp [RuntimeOp.abiWellFormed] at hWf ⊢
      simp only [hWf, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at emitted
      subst f
      exact ⟨hNotErased, rfl, rfl, rfl, by cases floorIdx? <;> rfl⟩

private theorem cacheSet_findObjectParam (kind : AbiKind) :
    FirTalos.findFVar? [(objectParam, kind)] objectParam = some 0 := by
  cases kind <;> simp [FirTalos.findFVar?]

private theorem cacheSetFunction_body_scalar_adapted {sm : Fir.Wasm.Module}
    {ordinal : Nat} {decl : Lean.Name} {kind : AbiKind} {f : Fir.Wasm.Function}
    (nonObj : kind.isObjectLike = false)
    (emitted : cacheSetFunction ordinal (.cacheSet decl kind) none = .ok f) :
    FirTalos.instructions sm f [] f.body = .ok [.localGet 0, .ret] := by
  obtain ⟨_, hP, _, hL, hB⟩ := cacheSetFunction_fields emitted
  rw [hB]
  simp [nonObj, hP, hL, cacheSet_findObjectParam, FirTalos.instructions, FirTalos.instruction,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem cacheSetFunction_body_object_adapted {sm : Fir.Wasm.Module}
    {ordinal markIdx : Nat} {decl : Lean.Name} {kind : AbiKind} {f : Fir.Wasm.Function}
    (objLike : kind.isObjectLike = true)
    (emitted : cacheSetFunction ordinal (.cacheSet decl kind) none = .ok f)
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some markIdx) :
    FirTalos.instructions sm f [] f.body = .ok [.localGet 0, .call markIdx, .localGet 0, .ret] := by
  obtain ⟨_, hP, _, hL, hB⟩ := cacheSetFunction_fields emitted
  rw [hB]
  simp [objLike, hP, hL, cacheSet_findObjectParam, callMark,
    FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]

private theorem cacheSetFunction_body_object_floor_adapted {sm : Fir.Wasm.Module}
    {ordinal markIdx frontierFnIdx floorIdx : Nat} {decl : Lean.Name} {kind : AbiKind}
    {f : Fir.Wasm.Function}
    (objLike : kind.isObjectLike = true)
    (emitted : cacheSetFunction ordinal (.cacheSet decl kind) (some floorIdx) = .ok f)
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some markIdx)
    (callFrontier : FirTalos.callIndex? sm (.declaration frontierName) = some frontierFnIdx) :
    FirTalos.instructions sm f [] f.body =
      .ok [.call frontierFnIdx, .const oomFrontierMark, .eq,
        .iff 0 0
          [.localGet 0, .const 1, .and, .localGet 0, .eqz, .or, .iff 0 0 [] [.unreachable]]
          [.localGet 0, .call markIdx, .call frontierFnIdx, .globalSet floorIdx],
        .localGet 0, .ret] := by
  obtain ⟨_, hP, _, hL, hB⟩ := cacheSetFunction_fields emitted
  rw [hB]
  simp [objLike, hP, hL, cacheSet_findObjectParam, callMark, callFrontier,
    FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]

/-! ## 3. Standalone `*_runs` theorems (matching `ResidentIncrement.increment_runs`) -/

/-- Running `ResidentCache.cacheSetFunction` for any non-object-like `AbiKind`
(`.reuseToken` or any of the 7 scalar kinds) leaves the store completely unchanged
and returns the physical value as-is. ZERO `Header.ExactWords` required. -/
theorem cacheSet_scalar_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal i : Nat} {decl : Lean.Name} {kind : AbiKind}
    {f : Fir.Wasm.Function} {g : Wasm.Function}
    {b : Store Unit} {phys : Value} {tail : List Value}
    (nonObj : kind.isObjectLike = false)
    (emitted : cacheSetFunction ordinal (.cacheSet decl kind) none = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g) :
    TerminatesWith {} n i b (phys :: tail)
      (fun final values => final = b ∧ values = phys :: tail) := by
  obtain ⟨_, hP, hR, hL, _⟩ := cacheSetFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body = [.localGet 0, .ret] ++ FirTalos.functionTerminal sm f :=
    adapted_body_eq adapted (cacheSetFunction_body_scalar_adapted nonObj emitted)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [] := by rw [localsEq, hL]; rfl
  have hResults : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero,
    Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, hResults,
    List.drop_succ_cons, List.drop_zero]
  exact ⟨trivial, trivial⟩

/-- Running `ResidentCache.cacheSetFunction` for an object-like `AbiKind`
(`.object`, `.tagged`, `.tobject`) with `persistentFloorIndex = none` calls
`fir_mark_persistent` (per `Marks`) and returns the physical object word unchanged. -/
theorem cacheSet_object_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal i markIdx : Nat} {decl : Lean.Name} {kind : AbiKind}
    {f fMark : Fir.Wasm.Function} {g gMark : Wasm.Function}
    {tables : ClosureTables} {s t : MemoryState} {b : Store Unit}
    {bits : UInt32} {tail : List Value}
    (objLike : kind.isObjectLike = true)
    (emitted : cacheSetFunction ordinal (.cacheSet decl kind) none = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some markIdx)
    (markEmitted : markPersistentFunction tables.descriptors = .ok fMark)
    (markAdapted : FirTalos.function sm fMark = .ok gMark)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (markNotImport : n.imports[markIdx]? = none)
    (markFound : n.funcs[markIdx - n.imports.length]? = some gMark)
    (memRel : ResidentMemoryRel s b.mem)
    (marks : Marks tables s (Word32.ofUInt32 bits) t) :
    TerminatesWith {} n i b (.i32 bits :: tail)
      (fun final values => values = .i32 bits :: tail ∧
        ∃ mem, final = { b with mem := mem } ∧ Held b t mem) := by
  obtain ⟨_, hP, hR, hL, _⟩ := cacheSetFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body = [.localGet 0, .call markIdx, .localGet 0, .ret] ++
      FirTalos.functionTerminal sm f :=
    adapted_body_eq adapted (cacheSetFunction_body_object_adapted objLike emitted callMark)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [] := by rw [localsEq, hL]; rfl
  have hResults : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  have hMarkRuns := mark_runs (env := {}) (module := n) (st := b)
    markEmitted markAdapted callMark markNotImport markFound marks b.mem [] ⟨memRel, .refl _⟩
  have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
    simp [Word32.ofUInt32]
  rw [hWordEq] at hMarkRuns
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw hMarkRuns ?_
  rintro st' vs ⟨rfl, mem', rfl, hRel'⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
    Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero, Wasm.wp_ret_cons,
    FirTalos.Correctness.FunctionBodyPost, hResults, Wasm.Function.numParams, hParams,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  exact ⟨rfl, mem', rfl, hRel'⟩

/-- Running `ResidentCache.cacheSetFunction` for an object-like `AbiKind`
with `persistentFloorIndex = some floorIdx` (the production `retainedObjectCache`
path of `internalizeCacheSets`) in a store whose allocator frontier holds a
genuine aligned 32-bit address (`ValidAlignedFrontier frontierWord`, ruling out
`oomFrontierMark`) calls `fir_mark_persistent`, copies the current allocator
frontier from global `frontierGlobalIdx` into global `floorIdx`, and returns the
physical object word unchanged. -/
theorem cacheSet_object_floor_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal i markIdx frontierFnIdx frontierGlobalIdx floorIdx : Nat}
    {decl : Lean.Name} {kind : AbiKind}
    {f fMark : Fir.Wasm.Function} {g gMark gFrontier : Wasm.Function}
    {tables : ClosureTables} {s t : MemoryState} {b : Store Unit}
    {bits frontierWord : UInt32} {oldFloor : Value} {tail : List Value}
    (objLike : kind.isObjectLike = true)
    (emitted : cacheSetFunction ordinal (.cacheSet decl kind) (some floorIdx) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some markIdx)
    (callFrontier : FirTalos.callIndex? sm (.declaration frontierName) = some frontierFnIdx)
    (markEmitted : markPersistentFunction tables.descriptors = .ok fMark)
    (markAdapted : FirTalos.function sm fMark = .ok gMark)
    (frontierAdapted : FirTalos.function sm (frontierFunction frontierGlobalIdx) = .ok gFrontier)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (markNotImport : n.imports[markIdx]? = none)
    (markFound : n.funcs[markIdx - n.imports.length]? = some gMark)
    (frontierNotImport : n.imports[frontierFnIdx]? = none)
    (frontierFound : n.funcs[frontierFnIdx - n.imports.length]? = some gFrontier)
    (frontierAt : b.globals.globals[frontierGlobalIdx]? = some (.i32 frontierWord))
    (frontierValid : ValidAlignedFrontier frontierWord)
    (floorAt : b.globals.globals[floorIdx]? = some oldFloor)
    (memRel : ResidentMemoryRel s b.mem)
    (marks : Marks tables s (Word32.ofUInt32 bits) t) :
    TerminatesWith {} n i b (.i32 bits :: tail)
      (fun final values => values = .i32 bits :: tail ∧
        ∃ mem,
          final = { b with
            mem := mem,
            globals := { globals := b.globals.globals.set floorIdx (.i32 frontierWord) } } ∧
          Held b t mem) := by
  obtain ⟨_, hP, hR, hL, _⟩ := cacheSetFunction_fields emitted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hBody : g.body =
      [.call frontierFnIdx, .const oomFrontierMark, .eq,
        .iff 0 0
          [.localGet 0, .const 1, .and, .localGet 0, .eqz, .or, .iff 0 0 [] [.unreachable]]
          [.localGet 0, .call markIdx, .call frontierFnIdx, .globalSet floorIdx],
        .localGet 0, .ret] ++ FirTalos.functionTerminal sm f :=
    adapted_body_eq adapted
      (cacheSetFunction_body_object_floor_adapted objLike emitted callMark callFrontier)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have hParams : g.params.length = 1 := by rw [paramsEq, hP]; rfl
  have hLocals : g.locals.map Wasm.ValueType.zero = [] := by rw [localsEq, hL]; rfl
  have hResults : g.results.length = 1 := by rw [resultsEq, hR]; rfl
  have hNeOom : frontierWord ≠ oomFrontierMark :=
    validAlignedFrontier_ne_oomFrontierMark frontierValid
  have hFrontierRuns1 := frontier_runs (n := n) (b := b) (tail := [])
    frontierAdapted frontierNotImport frontierFound frontierAt
  have hMarkRuns := mark_runs (env := {}) (module := n) (st := b)
    markEmitted markAdapted callMark markNotImport markFound marks b.mem [] ⟨memRel, .refl _⟩
  have hWordEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by
    simp [Word32.ofUInt32]
  rw [hWordEq] at hMarkRuns
  rw [hBody]
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  refine Wasm.wp_call_tw hFrontierRuns1 ?_
  rintro st0 vs0 ⟨hSt0, rfl⟩
  rw [hSt0]
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hNeOom, ite_false]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
    Nat.zero_lt_one, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw hMarkRuns ?_
  rintro st' vs ⟨rfl, mem', rfl, hRel'⟩
  have hFrontierRuns2 := frontier_runs (n := n) (b := { b with mem := mem' }) (tail := [])
    frontierAdapted frontierNotImport frontierFound frontierAt
  refine Wasm.wp_call_tw hFrontierRuns2 ?_
  rintro st'' vs' ⟨hSt'', rfl⟩
  rw [hSt'']
  simp only [Wasm.wp_globalSet_cons, floorAt, Wasm.wp_nil, List.take_zero, List.drop_zero,
    List.nil_append, List.length_singleton, Nat.zero_lt_one, ↓reduceIte,
    List.getElem?_cons_zero, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    hResults, Wasm.Function.numParams, hParams, List.take_succ_cons, List.drop_succ_cons]
  exact ⟨rfl, mem', rfl, hRel'⟩

/-! ## 4. Source-level `Spec.persistAt` corollaries -/

/-- Source-level corollary of `cacheSet_object_runs` via `HeapRel.persist_marks`:
when `Spec.persistAt` succeeds on a related value, `cacheSetFunction` (with
`persistentFloorIndex = none`) runs to a memory representing the marked heap. -/
theorem cacheSet_object_implements {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal i markIdx : Nat} {decl : Lean.Name} {kind : AbiKind}
    {f fMark : Fir.Wasm.Function} {g gMark : Wasm.Function}
    {tables : ClosureTables} {s : MemoryState} {m : AddrMap}
    {h h' : Fir.LeanIR.Spec.Heap .bits32} {v : Fir.LeanIR.Spec.Value .bits32}
    {b : Store Unit} {bits : UInt32} {tail : List Value}
    (objLike : kind.isObjectLike = true)
    (emitted : cacheSetFunction ordinal (.cacheSet decl kind) none = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some markIdx)
    (markEmitted : markPersistentFunction tables.descriptors = .ok fMark)
    (markAdapted : FirTalos.function sm fMark = .ok gMark)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (markNotImport : n.imports[markIdx]? = none)
    (markFound : n.funcs[markIdx - n.imports.length]? = some gMark)
    (rel : HeapRel tables h s m)
    (canonical : CanonicalHeaders h s m)
    (val : SpecObjectRel m (Word32.ofUInt32 bits) v)
    (memRel : ResidentMemoryRel s b.mem)
    (step : Fir.LeanIR.Spec.persistAt h.size h v = .ok h') :
    ∃ t, markPersistent s (Word32.ofUInt32 bits) tables.descriptors = .ok t ∧
      HeapRel tables h' t m ∧ CanonicalHeaders h' t m ∧ t.heapCursor = s.heapCursor ∧
      TerminatesWith {} n i b (.i32 bits :: tail)
        (fun final values => values = .i32 bits :: tail ∧
          ∃ mem, final = { b with mem := mem } ∧ Held b t mem) := by
  obtain ⟨t, ok, marks, cursor, next, canonical'⟩ := rel.persist_marks canonical val step
  exact ⟨t, ok, next, canonical', cursor,
    cacheSet_object_runs objLike emitted adapted callMark markEmitted markAdapted
      notImport found markNotImport markFound memRel marks⟩

/-- Source-level corollary of `cacheSet_object_floor_runs` via `HeapRel.persist_marks`
for retained object caches (`persistentFloorIndex = some floorIdx`). When the
allocator frontier global mirrors `s.heapCursor` (as in `StoreView.frontier`),
`ValidAlignedFrontier` is derived directly from `rel.frontier` with no extra
frontier-alignment hypothesis. -/
theorem cacheSet_object_floor_implements {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {ordinal i markIdx frontierFnIdx frontierGlobalIdx floorIdx : Nat}
    {decl : Lean.Name} {kind : AbiKind}
    {f fMark : Fir.Wasm.Function} {g gMark gFrontier : Wasm.Function}
    {tables : ClosureTables} {s : MemoryState} {m : AddrMap}
    {h h' : Fir.LeanIR.Spec.Heap .bits32} {v : Fir.LeanIR.Spec.Value .bits32}
    {b : Store Unit} {bits : UInt32} {oldFloor : Value} {tail : List Value}
    (objLike : kind.isObjectLike = true)
    (emitted : cacheSetFunction ordinal (.cacheSet decl kind) (some floorIdx) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some markIdx)
    (callFrontier : FirTalos.callIndex? sm (.declaration frontierName) = some frontierFnIdx)
    (markEmitted : markPersistentFunction tables.descriptors = .ok fMark)
    (markAdapted : FirTalos.function sm fMark = .ok gMark)
    (frontierAdapted : FirTalos.function sm (frontierFunction frontierGlobalIdx) = .ok gFrontier)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (markNotImport : n.imports[markIdx]? = none)
    (markFound : n.funcs[markIdx - n.imports.length]? = some gMark)
    (frontierNotImport : n.imports[frontierFnIdx]? = none)
    (frontierFound : n.funcs[frontierFnIdx - n.imports.length]? = some gFrontier)
    (frontierAt : b.globals.globals[frontierGlobalIdx]? = some (.i32 (UInt32.ofNat s.heapCursor)))
    (floorAt : b.globals.globals[floorIdx]? = some oldFloor)
    (rel : HeapRel tables h s m)
    (canonical : CanonicalHeaders h s m)
    (val : SpecObjectRel m (Word32.ofUInt32 bits) v)
    (memRel : ResidentMemoryRel s b.mem)
    (step : Fir.LeanIR.Spec.persistAt h.size h v = .ok h') :
    ∃ t, markPersistent s (Word32.ofUInt32 bits) tables.descriptors = .ok t ∧
      HeapRel tables h' t m ∧ CanonicalHeaders h' t m ∧ t.heapCursor = s.heapCursor ∧
      TerminatesWith {} n i b (.i32 bits :: tail)
        (fun final values => values = .i32 bits :: tail ∧
          ∃ mem,
            final = { b with
              mem := mem,
              globals :=
                { globals := b.globals.globals.set floorIdx (.i32 (UInt32.ofNat s.heapCursor)) } } ∧
            Held b t mem) := by
  obtain ⟨t, ok, marks, cursor, next, canonical'⟩ := rel.persist_marks canonical val step
  exact ⟨t, ok, next, canonical', cursor,
    cacheSet_object_floor_runs objLike emitted adapted callMark callFrontier
      markEmitted markAdapted frontierAdapted notImport found markNotImport markFound
      frontierNotImport frontierFound frontierAt
      (validAlignedFrontier_of_frontierInvariant rel.frontier) floorAt memRel marks⟩

/-! ## 5. `Linking.Operation` wrappers -/

private theorem decodePhysicalLane_objectLike {kind : AbiKind} {phys : Value} {lane : LaneValue}
    (objLike : kind.isObjectLike = true)
    (decoded : decodePhysicalLane kind phys = .ok lane) :
    ∃ bits, phys = .i32 bits ∧ lane = .word32 (Word32.ofUInt32 bits) := by
  have hVt : kind.valueType = .i32 := by
    cases kind <;> simp [AbiKind.isObjectLike] at objLike <;> rfl
  unfold decodePhysicalLane at decoded
  rw [hVt] at decoded
  cases phys with
  | i32 bits =>
      simp only [Except.ok.injEq] at decoded
      exact ⟨bits, rfl, decoded.symm⟩
  | _ => cases decoded

private theorem writeGlobal_objectLike_heap {rt rt' : ConcreteRuntimeState}
    {decl : Lean.Name} {kind : AbiKind} {bits : UInt32}
    {descriptors : ClosureDescriptorTable}
    (objLike : kind.isObjectLike = true)
    (hWrite : rt.writeGlobal decl kind (.word32 (Word32.ofUInt32 bits)) descriptors = .ok rt') :
    markPersistent rt.heap (Word32.ofUInt32 bits) descriptors = .ok rt'.heap := by
  have hPersistEq : persistGlobalValue rt.heap kind (.word32 (Word32.ofUInt32 bits)) descriptors =
      markPersistent rt.heap (Word32.ofUInt32 bits) descriptors := by
    cases kind <;> simp [AbiKind.isObjectLike] at objLike <;> rfl
  unfold ConcreteRuntimeState.writeGlobal at hWrite
  rw [hPersistEq] at hWrite
  simp only [Bind.bind, Except.bind] at hWrite
  cases hMark : markPersistent rt.heap (Word32.ofUInt32 bits) descriptors with
  | error e => rw [hMark] at hWrite; cases hWrite
  | ok heap =>
      rw [hMark] at hWrite
      cases hGlob : rt.globals.write decl kind (.word32 (Word32.ofUInt32 bits)) with
      | error e => rw [hGlob] at hWrite; cases hWrite
      | ok globals =>
          rw [hGlob] at hWrite
          simp only [pure, Except.pure, Except.ok.injEq] at hWrite
          subst rt'
          rfl

/-- `Linking.Operation` wrapper for `.cacheSet decl kind` on any non-object-like
`AbiKind` (`.reuseToken` and all 7 scalar kinds), with ZERO `Header.ExactWords`. -/
theorem operation_cacheSet_scalar {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i ordinal : Nat} {decl : Lean.Name} {kind : AbiKind} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    (keep : ∀ {a b lane runtime}, R a b →
      a.host.runtime.writeGlobal decl kind lane a.host.closureDescriptors = .ok runtime →
      R (replaceRuntime a runtime) b)
    (fault : ReadFault R ends (cacheSetFn decl kind))
    (closed : n.imports = []) (emitted : Emitted n)
    (nonObj : kind.isObjectLike = false)
    (function : cacheSetFunction ordinal (.cacheSet decl kind) none = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (cacheSetFn decl kind)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change cacheSetStep decl kind a args = _ at ran
  unfold cacheSetStep at ran
  dsimp only at ran
  split at ran
  · next phys =>
      simp only [clearFailure] at ran
      cases hDec : decodePhysicalLane kind phys with
      | error e => rw [hDec] at ran; cases ran
      | ok lane =>
          rw [hDec] at ran
          dsimp only at ran
          cases hWr : a.host.runtime.writeGlobal decl kind lane a.host.closureDescriptors with
          | error e => rw [hWr] at ran; cases ran
          | ok runtime =>
              rw [hWr] at ran
              cases ran
              have hRuns := cacheSet_scalar_runs (n := n) (f := f) (g := g) (i := i)
                (b := b) (phys := phys) (tail := tail)
                nonObj function adapted (by rw [closed]; rfl) (by rw [closed]; exact found)
              obtain ⟨N, hRuns⟩ := hRuns
              refine ⟨N, fun fuel hle => ?_⟩
              obtain ⟨out, st, hRun, rfl, rfl⟩ := hRuns fuel hle
              refine ⟨_, _, hRun, ?_, ?_⟩
              · simp [one]
              · simpa [replaceRuntime, clearFailure] using keep rel hWr
  · cases ran

/-- `Linking.Operation` wrapper for `.cacheSet decl kind` on any object-like
`AbiKind` (`.object`, `.tagged`, `.tobject`) with `persistentFloorIndex = none`. -/
theorem operation_cacheSet_object {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i ordinal markIdx : Nat} {decl : Lean.Name} {kind : AbiKind}
    {imp : ImportDecl} {sm : Fir.Wasm.Module} {f fMark : Fir.Wasm.Function}
    {g gMark : Wasm.Function} {tables : ClosureTables}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (marksOf : ∀ {a b bits heap}, R a b →
      markPersistent a.host.runtime.heap (Word32.ofUInt32 bits) a.host.closureDescriptors = .ok heap →
      Marks tables a.host.runtime.heap (Word32.ofUInt32 bits) heap)
    (keep : ∀ {a b lane runtime mem}, R a b →
      a.host.runtime.writeGlobal decl kind lane a.host.closureDescriptors = .ok runtime →
      ResidentMemoryRel runtime.heap mem →
      R (replaceRuntime a runtime) { b with mem := mem })
    (fault : ReadFault R ends (cacheSetFn decl kind))
    (closed : n.imports = []) (emitted : Emitted n)
    (objLike : kind.isObjectLike = true)
    (function : cacheSetFunction ordinal (.cacheSet decl kind) none = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some markIdx)
    (markEmitted : markPersistentFunction tables.descriptors = .ok fMark)
    (markAdapted : FirTalos.function sm fMark = .ok gMark)
    (found : n.funcs[i]? = some g)
    (markFound : n.funcs[markIdx]? = some gMark)
    (imported : m.imports[k]? = some imp)
    (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (cacheSetFn decl kind)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change cacheSetStep decl kind a args = _ at ran
  unfold cacheSetStep at ran
  dsimp only at ran
  split at ran
  · next phys =>
      simp only [clearFailure] at ran
      cases hDec : decodePhysicalLane kind phys with
      | error e => rw [hDec] at ran; cases ran
      | ok lane =>
          rw [hDec] at ran
          dsimp only at ran
          obtain ⟨bits, rfl, rfl⟩ := decodePhysicalLane_objectLike objLike hDec
          cases hWr : a.host.runtime.writeGlobal decl kind
              (.word32 (Word32.ofUInt32 bits)) a.host.closureDescriptors with
          | error e => rw [hWr] at ran; cases ran
          | ok runtime =>
              rw [hWr] at ran
              cases ran
              have hMark := writeGlobal_objectLike_heap objLike hWr
              have hRuns := cacheSet_object_runs (n := n) (f := f) (g := g)
                (fMark := fMark) (gMark := gMark) (i := i) (markIdx := markIdx)
                (b := b) (bits := bits) (tail := tail)
                objLike function adapted callMark markEmitted markAdapted
                (by rw [closed]; rfl) (by rw [closed]; exact found)
                (by rw [closed]; rfl) (by rw [closed]; exact markFound)
                (memory rel) (marksOf rel hMark)
              obtain ⟨N, hRuns⟩ := hRuns
              refine ⟨N, fun fuel hle => ?_⟩
              obtain ⟨out, st, hRun, rfl, mem', rfl, hRel'⟩ := hRuns fuel hle
              refine ⟨_, _, hRun, ?_, ?_⟩
              · simp [one]
              · simpa [replaceRuntime, clearFailure] using keep rel hWr hRel'.toResidentMemoryRel
  · cases ran

/-- `Linking.Operation` wrapper for `.cacheSet decl kind` on any object-like
`AbiKind` with `persistentFloorIndex = some floorIdx` (the production
`retainedObjectCache` path of `internalizeCacheSets`), carrying a genuine
aligned 32-bit allocator frontier (`ValidAlignedFrontier frontierWord`, which
rules out `oomFrontierMark` automatically). -/
theorem operation_cacheSet_object_floor {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i ordinal markIdx frontierFnIdx frontierGlobalIdx floorIdx : Nat}
    {decl : Lean.Name} {kind : AbiKind} {imp : ImportDecl}
    {sm : Fir.Wasm.Module} {f fMark : Fir.Wasm.Function}
    {g gMark gFrontier : Wasm.Function} {tables : ClosureTables}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (globals : ∀ {a b}, R a b →
      ∃ (frontierWord : UInt32) (oldFloor : Value),
        b.globals.globals[frontierGlobalIdx]? = some (.i32 frontierWord) ∧
        ValidAlignedFrontier frontierWord ∧
        b.globals.globals[floorIdx]? = some oldFloor)
    (marksOf : ∀ {a b bits heap}, R a b →
      markPersistent a.host.runtime.heap (Word32.ofUInt32 bits) a.host.closureDescriptors = .ok heap →
      Marks tables a.host.runtime.heap (Word32.ofUInt32 bits) heap)
    (keep : ∀ {a b lane runtime mem} {frontierWord : UInt32}, R a b →
      b.globals.globals[frontierGlobalIdx]? = some (.i32 frontierWord) →
      a.host.runtime.writeGlobal decl kind lane a.host.closureDescriptors = .ok runtime →
      ResidentMemoryRel runtime.heap mem →
      R (replaceRuntime a runtime) { b with
        mem := mem,
        globals := { globals := b.globals.globals.set floorIdx (.i32 frontierWord) } })
    (fault : ReadFault R ends (cacheSetFn decl kind))
    (closed : n.imports = []) (emitted : Emitted n)
    (objLike : kind.isObjectLike = true)
    (function : cacheSetFunction ordinal (.cacheSet decl kind) (some floorIdx) = .ok f)
    (adapted : FirTalos.function sm f = .ok g)
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some markIdx)
    (callFrontier : FirTalos.callIndex? sm (.declaration frontierName) = some frontierFnIdx)
    (markEmitted : markPersistentFunction tables.descriptors = .ok fMark)
    (markAdapted : FirTalos.function sm fMark = .ok gMark)
    (frontierAdapted : FirTalos.function sm (frontierFunction frontierGlobalIdx) = .ok gFrontier)
    (found : n.funcs[i]? = some g)
    (markFound : n.funcs[markIdx]? = some gMark)
    (frontierFound : n.funcs[frontierFnIdx]? = some gFrontier)
    (imported : m.imports[k]? = some imp)
    (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (cacheSetFn decl kind)) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  refine .inl ?_
  change cacheSetStep decl kind a args = _ at ran
  unfold cacheSetStep at ran
  dsimp only at ran
  split at ran
  · next phys =>
      simp only [clearFailure] at ran
      cases hDec : decodePhysicalLane kind phys with
      | error e => rw [hDec] at ran; cases ran
      | ok lane =>
          rw [hDec] at ran
          dsimp only at ran
          obtain ⟨bits, rfl, rfl⟩ := decodePhysicalLane_objectLike objLike hDec
          cases hWr : a.host.runtime.writeGlobal decl kind
              (.word32 (Word32.ofUInt32 bits)) a.host.closureDescriptors with
          | error e => rw [hWr] at ran; cases ran
          | ok runtime =>
              rw [hWr] at ran
              cases ran
              have hMark := writeGlobal_objectLike_heap objLike hWr
              obtain ⟨frontierWord, oldFloor, hFrontierAt, hFrontierValid, hFloorAt⟩ := globals rel
              have hRuns := cacheSet_object_floor_runs (n := n) (f := f) (g := g)
                (fMark := fMark) (gMark := gMark) (gFrontier := gFrontier)
                (i := i) (markIdx := markIdx) (frontierFnIdx := frontierFnIdx)
                (frontierGlobalIdx := frontierGlobalIdx) (floorIdx := floorIdx)
                (b := b) (bits := bits) (frontierWord := frontierWord) (oldFloor := oldFloor)
                (tail := tail)
                objLike function adapted callMark callFrontier markEmitted markAdapted
                frontierAdapted
                (by rw [closed]; rfl) (by rw [closed]; exact found)
                (by rw [closed]; rfl) (by rw [closed]; exact markFound)
                (by rw [closed]; rfl) (by rw [closed]; exact frontierFound)
                hFrontierAt hFrontierValid hFloorAt (memory rel) (marksOf rel hMark)
              obtain ⟨N, hRuns⟩ := hRuns
              refine ⟨N, fun fuel hle => ?_⟩
              obtain ⟨out, st, hRun, rfl, mem', rfl, hRel'⟩ := hRuns fuel hle
              refine ⟨_, _, hRun, ?_, ?_⟩
              · simp [one]
              · simpa [replaceRuntime, clearFailure] using keep rel hFrontierAt hWr hRel'.toResidentMemoryRel
  · cases ran

end FirTalos.Linking

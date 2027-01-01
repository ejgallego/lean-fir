module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedIncrement
public import FirTalos.HostedContinuation
public import FirTalos.HostedSegments
import all FirTalos.HostedContinuation

/-!
# Nonpersistent reference-count decrements and hosted RC step advancement

Connects `Spec.release` / `Spec.dec` on any non-scalar value (tagged/heap
objects and `.erased`) to `decrementFn` on the concrete hosted machine, and
advances `CodeImage` across both nonpersistent `.inc` and `.dec` instructions
in two exact target machine steps (`localGet`, `call`).
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open private split_program from FirTalos.HostedContinuation
open FirTalos.HostedSteps (atOffset)

/-! ## Heap-charge preservation under in-place header updates -/

private theorem foldl_add_map {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun n c => n + f c) init = (xs.map f).foldl (· + ·) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih (init + f x)

/-- Replacing a cell without changing its `objectBytes` preserves `heapBytes`. -/
theorem heapBytes_setIfInBounds_of_same_objectBytes
    {h : Spec.Heap .bits32} {l : Nat} {c next : Spec.HeapCell .bits32}
    (atCell : h[l]? = some c)
    (sameBytes : objectBytes next.object = objectBytes c.object) :
    heapBytes (h.setIfInBounds l next) = heapBytes h := by
  have hMapEq :
      (h.setIfInBounds l next).map (fun cell => objectBytes cell.object) =
      h.map (fun cell => objectBytes cell.object) := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map]
      by_cases eq : i = l
      · subst eq
        have lt : i < h.size := by simpa using hi2
        have lt1 : i < (h.setIfInBounds i next).size := by simpa using hi1
        have hSet : (h.setIfInBounds i next)[i]? = some next :=
          array_getElem?_setIfInBounds_same h next lt
        rw [Array.getElem?_eq_getElem lt1] at hSet
        rw [Array.getElem?_eq_getElem lt] at atCell
        have h1 : (h.setIfInBounds i next)[i]'lt1 = next := Option.some.inj hSet
        have h2 : h[i]'lt = c := Option.some.inj atCell
        rw [h1, h2, sameBytes]
      · have hOther : (h.setIfInBounds l next)[i]? = h[i]? :=
          array_getElem?_setIfInBounds_other h next eq
        rw [Array.getElem?_eq_getElem (by simpa using hi1),
          Array.getElem?_eq_getElem (by simpa using hi2)] at hOther
        exact congrArg (fun cell => objectBytes cell.object) (Option.some.inj hOther)
  unfold heapBytes
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rw [foldl_add_map (h.setIfInBounds l next).toList (fun cell => objectBytes cell.object) 0]
  rw [foldl_add_map h.toList (fun cell => objectBytes cell.object) 0]
  have hListEq :
      (h.setIfInBounds l next).toList.map (fun cell => objectBytes cell.object) =
      h.toList.map (fun cell => objectBytes cell.object) := by
    simpa [Array.toList_map] using congrArg Array.toList hMapEq
  rw [hListEq]

theorem heapBytes_retains
    {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32} {n : Nat} {check : Bool}
    (step : Spec.retains h v n check = .ok h') :
    heapBytes h' = heapBytes h := by
  unfold Spec.retains Spec.ensure at step
  split at step
  · cases v with
    | scalar _ => simp [bind, Except.bind] at step
    | erased =>
        cases check <;> simp [bind, Except.bind, pure, Except.pure] at step
        subst h'; rfl
    | object ref =>
        cases ref with
        | tagged _ _ =>
            cases check <;> simp [bind, Except.bind, pure, Except.pure] at step
            subst h'; rfl
        | heap l =>
            simp only [bind, Except.bind] at step
            cases live : Spec.live h l with
            | error _ => simp [live] at step
            | ok cell =>
                simp only [live, pure, Except.pure, Except.ok.injEq] at step
                subst h'
                obtain ⟨atCell, _⟩ := spec_live_iff.mp live
                have sameObj : (cell.retain n).object = cell.object := by
                  unfold Spec.HeapCell.retain
                  split <;> try rfl
                  split <;> rfl
                exact heapBytes_setIfInBounds_of_same_objectBytes atCell
                  (congrArg objectBytes sameObj)
  · simp [bind, Except.bind] at step

private theorem heapBytes_releaseAt_fold
    {depth : Nat} {vs : List (Spec.Value .bits32)} {h h' : Spec.Heap .bits32}
    (ih : ∀ v h₁ h₂, Spec.releaseAt depth h₁ v = .ok h₂ → heapBytes h₂ = heapBytes h₁)
    (step : vs.foldlM (Spec.releaseAt depth) h = .ok h') :
    heapBytes h' = heapBytes h := by
  induction vs generalizing h with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at step
      subst h'; rfl
  | cons v vs ihList =>
      simp only [List.foldlM_cons, bind, Except.bind] at step
      cases first : Spec.releaseAt depth h v with
      | error _ => simp [first] at step
      | ok mid =>
          simp only [first] at step
          exact (ihList step).trans (ih v h mid first)

theorem heapBytes_releaseAt
    {depth : Nat} {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (step : Spec.releaseAt depth h v = .ok h') :
    heapBytes h' = heapBytes h := by
  induction depth generalizing h h' v with
  | zero =>
      cases v with
      | scalar _ => simp [Spec.releaseAt] at step
      | erased => simp [Spec.releaseAt] at step; subst h'; rfl
      | object ref =>
          cases ref with
          | tagged _ _ => simp [Spec.releaseAt] at step; subst h'; rfl
          | heap _ => simp [Spec.releaseAt] at step
  | succ depth ih =>
      cases v with
      | scalar _ => simp [Spec.releaseAt] at step
      | erased => simp [Spec.releaseAt] at step; subst h'; rfl
      | object ref =>
          cases ref with
          | tagged _ _ => simp [Spec.releaseAt] at step; subst h'; rfl
          | heap l =>
              simp only [Spec.releaseAt, bind, Except.bind] at step
              cases live : Spec.live h l with
              | error _ => simp [live] at step
              | ok cell =>
                  obtain ⟨atCell, _⟩ := spec_live_iff.mp live
                  simp only [live] at step
                  by_cases keep : cell.persistent || cell.frozen
                  · simp only [keep, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
                    subst h'; rfl
                  · simp only [keep, Bool.false_eq_true, ↓reduceIte, Spec.ensure] at step
                    by_cases pos : 0 < cell.rc
                    · simp only [pos, decide_true, ↓reduceIte] at step
                      by_cases many : 1 < cell.rc
                      · simp only [many, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
                        subst h'
                        exact heapBytes_setIfInBounds_of_same_objectBytes atCell rfl
                      · simp only [many, ↓reduceIte, ← Array.foldlM_toList] at step
                        have deadBytes := heapBytes_setIfInBounds_of_same_objectBytes
                          (next := { cell with live := false, rc := 0 }) atCell rfl
                        exact (heapBytes_releaseAt_fold (fun w h₁ h₂ s => ih s) step).trans deadBytes
                    · simp [pos] at step

theorem heapBytes_release
    {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    {check : Bool} {known : Option Nat}
    (step : Spec.release h v check known = .ok h') :
    heapBytes h' = heapBytes h := by
  obtain ⟨_, rel⟩ := spec_release_decompose step
  exact heapBytes_releaseAt rel

/-! ## Non-scalar consequences of successful source RC operations -/

theorem nonScalar_of_retains
    {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32} {n : Nat} {check : Bool}
    (step : Spec.retains h v n check = .ok h') :
    ∀ scalar, v ≠ .scalar scalar := by
  intro scalar eq
  subst eq
  unfold Spec.retains Spec.ensure at step
  split at step <;> simp [bind, Except.bind] at step

theorem nonScalar_of_release
    {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32} {check : Bool} {known : Option Nat}
    (step : Spec.release h v check known = .ok h') :
    ∀ scalar, v ≠ .scalar scalar := by
  intro scalar eq
  subst eq
  obtain ⟨_, rel⟩ := spec_release_decompose step
  cases h.size <;> simp [Spec.releaseAt] at rel

/-! ## Compiler inversion for nonpersistent `.inc` and `.dec` -/

theorem compileCode_inc_nonPersistent_inv
    {ctx : Fir.Wasm.Context} {x : FVarId} {amount : Nat} {check : Bool}
    {tail : LCNF.Code .impure} {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.inc x amount check false tail) = .ok code) :
    ∃ rest, compileCode ctx tail = .ok rest ∧
      code = [.localGet x, .call (.runtime (.inc amount check))] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases restResult : compileCodeCore ctx tail with
  | none => simp [restResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
  | some r =>
      cases r with
      | error e =>
          simp [restResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          cases core
      | ok rest =>
          cases localResult : findLocalKind? ctx.localKinds x with
          | none =>
              simp [restResult, localResult, getLocal, liftCompileResult,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
              cases core
          | some kind =>
              simp only [restResult, localResult, getLocal, liftCompileResult,
                Bool.false_eq_true, ↓reduceIte,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                Pure.pure, ExceptT.pure] at core
              have eq : [.localGet x, .call (.runtime (.inc amount check))] ++ rest = code :=
                Except.ok.inj (Option.some.inj core)
              exact ⟨rest, finishCompileResult_eq_ok_iff.mpr restResult, eq.symm⟩

theorem compileCode_dec_nonPersistent_inv
    {ctx : Fir.Wasm.Context} {x : FVarId} {amount : Nat} {check : Bool}
    {objectFields? : Option Nat} {tail : LCNF.Code .impure} {code : List Fir.Wasm.Instruction}
    (ok : compileCode ctx (.dec x amount check false objectFields? tail) = .ok code) :
    ∃ rest, compileCode ctx tail = .ok rest ∧
      code = [.localGet x, .call (.runtime (.dec amount check objectFields?))] ++ rest := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases restResult : compileCodeCore ctx tail with
  | none => simp [restResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
  | some r =>
      cases r with
      | error e =>
          simp [restResult, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
          cases core
      | ok rest =>
          cases localResult : findLocalKind? ctx.localKinds x with
          | none =>
              simp [restResult, localResult, getLocal, liftCompileResult,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at core
              cases core
          | some kind =>
              simp only [restResult, localResult, getLocal, liftCompileResult,
                Bool.false_eq_true, ↓reduceIte,
                Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk,
                Pure.pure, ExceptT.pure] at core
              have eq : [.localGet x, .call (.runtime (.dec amount check objectFields?))] ++ rest = code :=
                Except.ok.inj (Option.some.inj core)
              exact ⟨rest, finishCompileResult_eq_ok_iff.mpr restResult, eq.symm⟩

/-! ## Host invocation for recursive decrement -/

/-- Releasing any related object-or-erased value (tagged, heap, or `.erased`
at word zero when `check = true`) executes `decrementFn 1 check known` and
preserves `HeapRel` at the same address map and heap frontier. -/
theorem decrementStep_of_objectRel
    {tables : ClosureTables} {h : Spec.Heap .bits32} {m : AddrMap}
    {initial : Wasm.Store Host} {v : Spec.Value .bits32} {a : Word32}
    {check : Bool} {known : Option Nat} {h' : Spec.Heap .bits32}
    (heap : HeapRel tables h initial.host.runtime.heap m)
    (descriptors : initial.host.closureDescriptors = tables.descriptors)
    (object : SpecObjectRel m a v)
    (released : Spec.release h v check known = .ok h') :
    ∃ mem,
      (decrementFn 1 check known).invoke initial
          [.i32 (UInt32.ofNat a.value)] =
        .Return [] (replaceHeap initial mem) ∧
      mem.heapCursor = initial.host.runtime.heap.heapCursor ∧
      HeapRel tables h' mem m := by
  obtain ⟨mem, operation, cursor, related⟩ := heap.dec object released
  refine ⟨mem, ?_, cursor, related⟩
  simp [decrementFn, decrementStep, decrementReference, clearFailure,
    Word32.ofUInt32_ofNat_value, descriptors, operation, replaceHeap,
    bind, Except.bind, pure, Except.pure]

private theorem source_inc_step'
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {amount : Nat} {check : Bool} {tail : Spec.Code}
    (ctrl : st.control = .code sc (.inc x amount check false tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    ∃ value, sc.get x = .ok value ∧
      Spec.retains st.rt.heap value amount check = .ok next.rt.heap ∧
      next = { st with rt.heap := next.rt.heap, control := .code sc tail } := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp [Spec.advance, ctrl, Spec.runCode] at run
  cases get : sc.get x with
  | error err => simp [get, Bind.bind, Except.bind] at run
  | ok value =>
    cases retained : Spec.retains st.rt.heap value amount check with
    | error err => simp [get, retained, Bind.bind, Except.bind, Functor.map, Except.map] at run
    | ok heap =>
      simp [get, retained, Bind.bind, Except.bind, Functor.map, Except.map] at run
      subst next
      exact ⟨value, rfl, retained, rfl⟩

private theorem source_dec_step
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {amount : Nat} {check : Bool} {known : Option Nat} {tail : Spec.Code}
    (ctrl : st.control = .code sc (.dec x amount check false known tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next) :
    amount = 1 ∧
      ∃ value, sc.get x = .ok value ∧
        Spec.release st.rt.heap value check known = .ok next.rt.heap ∧
        next = { st with rt.heap := next.rt.heap, control := .code sc tail } := by
  have run : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode, Spec.ensure, Bool.false_eq_true, ↓reduceIte] at run
  by_cases one : amount = 1
  · subst one
    simp only [beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind] at run
    cases get : sc.get x with
    | error err => simp [get] at run
    | ok value =>
      cases released : Spec.release st.rt.heap value check known with
      | error err => simp [get, released] at run
      | ok heap =>
        simp only [get, released, Pure.pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at run
        subst next
        exact ⟨rfl, value, rfl, released, rfl⟩
  · have neq : (amount == 1) = false := beq_eq_false_iff_ne.mpr one
    simp [neq, Bind.bind, Except.bind] at run

/-! ## Structured hosted machine advancement for `.inc` and `.dec` -/

private theorem adapted_unary_void_call
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    {x : FVarId} {op : RuntimeOp} {program : Wasm.Program}
    (emitted : instructions source fn labels [.localGet x, .call (.runtime op)] = .ok program) :
    ∃ index id,
      findFVar? (fn.params.toList ++ fn.locals.toList) x = some index ∧
      callIndex? source (.runtime op) = some id ∧
      program = [.localGet index, .call id] := by
  simp only [instructions, instruction, bind, Except.bind, pure, Except.pure] at emitted
  cases found : findFVar? (fn.params.toList ++ fn.locals.toList) x with
  | none => simp [found, throw] at emitted
  | some index =>
    cases called : callIndex? source (.runtime op) with
    | none => simp [found, called, throw] at emitted
    | some id =>
      simp only [found, called, Except.ok.injEq] at emitted
      exact ⟨index, id, rfl, rfl, emitted.symm⟩

theorem exec_unary_void_call
    {E R : Type} {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store Host → Array E}
    {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {fn : Fir.Wasm.Function} {labels : LabelContext}
    {op : RuntimeOp} {hf : Wasm.HostFn Host} {x : FVarId} {a : Word32}
    {initial : Wasm.Store Host} {last : Wasm.Store Host} {ls : Wasm.Locals}
    {first rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (emitted : instructions source fn labels [.localGet x, .call (.runtime op)] = .ok first)
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some hf)
    (params : op.signature.params.size = 1)
    (results : op.signature.results.size = 0)
    (load : ∀ index, findFVar? (fn.params.toList ++ fn.locals.toList) x = some index →
      ls.get index = some (.i32 (UInt32.ofNat a.value)))
    (invoke : hf.invoke initial [.i32 (UInt32.ofNat a.value)] =
      .Return [] last)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true) :
    let machine := targetStepWithTerminal isAtomic trace terminal classify
      target.wasmModule hosts.env
    let before : StructuredWasmState Host := ⟨initial, .running ls (first ++ rest), frames⟩
    let after : StructuredWasmState Host := ⟨last, .running ls rest, frames⟩
    atTime machine before 2 = .inr after := by
  obtain ⟨index, id, found, called, rfl⟩ := adapted_unary_void_call emitted
  have localVal := load index found
  have getStep : Wasm.execOne 1 target.wasmModule initial ls (.localGet index) hosts.env =
      .Fallthrough initial { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values } := by
    simp only [Wasm.execOne.eq_def, localVal]
  obtain ⟨_, callStep⟩ := return_step (args := [.i32 (UInt32.ofNat a.value)]) (results := [])
    isAtomic trace terminal classify adapted resolved called selected params results invoke
    ls ls.values rest frames
  intro machine before after
  have step1 : machine 0 before =
      .inr ⟨initial, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
        (.call id :: rest), frames⟩ := by
    simp only [machine, before, List.cons_append, List.nil_append,
      targetStepWithTerminal, getAtomic index, ↓reduceIte, getStep]
  have step2 : machine 1
      ⟨initial, .running { ls with values := .i32 (UInt32.ofNat a.value) :: ls.values }
        (.call id :: rest), frames⟩ = .inr after := by
    simpa [machine, after] using callStep 1
  rw [atTime_succ, atTime_succ]
  simp only [atTime, step1]
  exact step2

end FirTalos.HostedSteps

module

public import FirTalos.Binary.HostedIncrement
public import FirTalos.ResidentIncrement
public import Fir.Compiler.ReuseBoundary

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Wasm Fir.Compiler.Primitives FirTalos.Concrete FirTalos.HostedSteps FirTalos.Resident.Reuse
open FirTalos.ResidentIncrement (SameTail)

private theorem memory_ext_of_pages_bytes {m₁ m₂ : Wasm.Mem}
    (pages : m₁.pages = m₂.pages)
    (bytes : ∀ x, m₁.bytes x = m₂.bytes x) : m₁ = m₂ := by
  cases m₁
  cases m₂
  simp only [Wasm.Mem.mk.injEq] at *
  exact ⟨pages, funext bytes⟩

/-- Resident images of the same heap are equal when they also share the same
out-of-bounds tail. -/
private theorem residentMemoryRel_sameTail_eq {heap : MemoryState}
    {base m₁ m₂ : Wasm.Mem}
    (rel₁ : ResidentMemoryRel heap m₁) (rel₂ : ResidentMemoryRel heap m₂)
    (tail₁ : SameTail base m₁) (tail₂ : SameTail base m₂) : m₁ = m₂ := by
  apply memory_ext_of_pages_bytes
  · have pagesScaled := rel₁.size_eq.symm.trans rel₂.size_eq
    simp only [wasmPageBytes] at pagesScaled
    omega
  · intro x
    by_cases inside : x < heap.memory.size
    · calc
        m₁.bytes x = heap.memory[x] := rel₁.byte_eq x inside
        _ = m₂.bytes x := (rel₂.byte_eq x inside).symm
    · have beyond : heap.memory.size ≤ x := by omega
      have baseBound₁ : base.pages * wasmPageBytes ≤ x := by
        rw [← tail₁.pages, ← rel₁.size_eq]
        exact beyond
      have baseBound₂ : base.pages * wasmPageBytes ≤ x := by
        rw [← tail₂.pages, ← rel₂.size_eq]
        exact beyond
      calc
        m₁.bytes x = base.bytes x := tail₁.bytes x baseBound₁
        _ = m₂.bytes x := (tail₂.bytes x baseBound₂).symm

theorem closureCapture_increment {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop} {start g : Nat} {a : Store Host} {b : Store Unit}
    {tables : ClosureTables} {h h' : Spec.Heap .bits32} {am : AddrMap}
    {w : Word32} {v : Spec.Value .bits32} {t : MemoryState}
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx ordinal : Nat}
    {f e : Fir.Wasm.Function} {wf : Wasm.Function}
    (writing : Writing R ends start g) (rel : R a b)
    (live : MemRel true tables h a.host.runtime.heap am)
    (obj : SpecObjectRel am w v) (normally : (w == Word32.zero) = false)
    (step : Spec.retains h v = .ok h')
    (inc : retainClosureCapture a.host.runtime.heap w = .ok t)
    (closed : n.imports = [])
    (emitted : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal 1 true = .ok f)
    (same : FirTalos.Binary.HelperStays.Same f e)
    (adapted : FirTalos.function sm e = .ok wf)
    (found : n.funcs[idx]? = some wf) :
    ∃ mem, R (replaceHeap a t) { b with mem := mem } ∧
      ∀ gs : List Wasm.Value,
        TerminatesWith {} n idx { b with globals := { globals := gs } } [objectArg w]
          (fun st out => st = { b with globals := { globals := gs }, mem := mem } ∧ out = []) := by
  obtain ⟨u, memoryRel, mirrors⟩ := (writing.store rel).memory
  have fine : Fine tables h am a [objectArg w] (.inc 1 true) :=
    ⟨w, v, h', rfl, obj, step⟩
  obtain ⟨vs, sA, u', invokeA, invokeU, insideA, insideU, shares, valid⟩ :=
    mutates_increment (start := start) (amount := 1) (check := true)
      live.1 (mirrors.heapRel live.1 live.2.blocks) live.2.blocks mirrors fine
  have sourceRun : incrementReference a.host.runtime.heap w 1 true = .ok t := by
    simpa [retainClosureCapture, normally] using inc
  have sourceState : sA = t := by
    have invocation := invokeA
    simp [incrementFn, incrementStep, objectArg, Word32.ofUInt32_ofNat_value,
      clearFailure, sourceRun] at invocation
    have stores := invocation.2
    have heaps := congrArg (fun store : Store Host => store.host.runtime.heap) stores
    exact heaps.symm
  subst sA
  have targetRun : incrementReference u w 1 true = .ok u' := by
    simp [incrementFn, incrementStep, objectArg, Word32.ofUInt32_ofNat_value,
      replaceHeap] at invokeU
    split at invokeU
    · next result ran =>
      have stores : replaceHeap (replaceHeap a u) result = replaceHeap (replaceHeap a u) u' := by
        injection invokeU
      have heaps := congrArg (fun store : Store Host => store.host.runtime.heap) stores
      have resultEq : result = u' := by simpa [replaceHeap] using heaps
      rw [resultEq] at ran
      exact ran
    · cases invokeU
  have targetCanonical : ∀ hdr, u.readLiveHeader w = .ok hdr → hdr.ExactWords u.memory w := by
    intro hdr read
    exact mirrors.exactWords live.2 (retains_live obj step) live.1 read
  have notImport : n.imports[idx]? = none := by
    rw [closed]
    simp
  have found' : n.funcs[idx - n.imports.length]? = some wf := by
    simpa [closed] using found
  let initial : Store Unit := { b with globals := { globals := [] } }
  obtain ⟨N, runs⟩ :=
    ResidentIncrement.increment_copy_runs (module := n) (env := {}) (idx := idx) (st := initial)
      (ordinal := ordinal) (amount := 1) (check := true) (s := u) (t := u') (a := w)
      (tail := []) emitted same.params same.results same.locals same.body adapted
      notImport found' (by simpa [initial] using memoryRel) targetCanonical targetRun
  obtain ⟨_, _, _, _, mem, _, memoryAfter, sameTail⟩ :=
    runs N (Nat.le_refl N)
  have noAlloc := insideA.quiet insideU mirrors live.1 live.2.blocks
    memoryRel memoryAfter (by simpa [initial] using sameTail)
  have viewAfter := (writing.store rel).write memoryRel mirrors live.1 live.2.blocks
    insideA insideU shares memoryAfter valid writing.base
  have relationAfter := writing.replace rel noAlloc viewAfter
  refine ⟨mem, relationAfter, ?_⟩
  intro gs
  let initialGs : Store Unit := { b with globals := { globals := gs } }
  obtain ⟨Ngs, runsGs⟩ :=
    ResidentIncrement.increment_copy_runs (module := n) (env := {}) (idx := idx) (st := initialGs)
      (ordinal := ordinal) (amount := 1) (check := true) (s := u) (t := u') (a := w)
      (tail := []) emitted same.params same.results same.locals same.body adapted
      notImport found' (by simpa [initialGs] using memoryRel) targetCanonical targetRun
  refine ⟨Ngs, fun fuel le => ?_⟩
  obtain ⟨out, final, ran, outEq, mem', finalEq, memoryAfter', sameTail'⟩ := runsGs fuel le
  have memEq : mem' = mem := residentMemoryRel_sameTail_eq memoryAfter' memoryAfter
    (by simpa [initialGs] using sameTail') (by simpa [initial] using sameTail)
  refine ⟨out, final, ran, ?_⟩
  constructor
  · simpa [initialGs, memEq] using finalEq
  · exact outEq

end FirTalos.Linking

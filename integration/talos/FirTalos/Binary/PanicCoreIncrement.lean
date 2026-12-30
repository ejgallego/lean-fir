import FirTalos.Binary.HostedIncrement
import FirTalos.Binary.HostedStoreRel

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreIncrement

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Primitives
open Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking FirTalos.ResidentIncrement
open FirTalos.Binary.BinaryModel

private theorem incrementFn_return
    {a : Wasm.Store Host} {bits : UInt32} {values : List Wasm.Value}
    {next : Wasm.Store Host}
    (invoke : (incrementFn 1 true).invoke a [.i32 bits] = .Return values next) :
    ∃ mid, incrementReference (clearFailure a).host.runtime.heap
        (Word32.ofUInt32 bits) 1 true = .ok mid ∧
      values = [] ∧ next = replaceHeap (clearFailure a) mid := by
  dsimp only [incrementFn] at invoke
  change (match incrementReference (clearFailure a).host.runtime.heap (Word32.ofUInt32 bits) 1 true with
    | .ok mid => Wasm.HostResult.Return [] (replaceHeap a mid)
    | .error failure => trap (clearFailure a) (.runtime failure.toTrap)) =
      Wasm.HostResult.Return values next at invoke
  cases hInc : incrementReference (clearFailure a).host.runtime.heap
      (Word32.ofUInt32 bits) 1 true with
  | error failure => simp [hInc, trap] at invoke
  | ok mid =>
      simp only [hInc] at invoke
      cases invoke
      exact ⟨mid, rfl, rfl, rfl⟩

private theorem terminatesWith_fixed_final
    {H : Type} {env : Wasm.HostEnv H} {n : Wasm.Module} {idx : Nat}
    {initial : Wasm.Store H} {args : List Wasm.Value} {Q : Wasm.Store H → Prop}
    (run : Wasm.TerminatesWith env n idx initial args
      (fun final values => values = [] ∧ Q final)) :
    ∃ final, Wasm.TerminatesWith env n idx initial args
      (fun final' values => final' = final ∧ values = []) ∧ Q final := by
  obtain ⟨fuel, all⟩ := run
  obtain ⟨values, final, atFuel, post⟩ := all fuel (Nat.le_refl _)
  refine ⟨final, ⟨fuel, fun larger ge => ?_⟩, post.2⟩
  obtain ⟨values', final', atLarger, post'⟩ := all larger ge
  have notOut : Wasm.run fuel n idx initial args env ≠ .OutOfFuel := by
    rw [atFuel]
    simp
  have same := Wasm.run_fuel_mono ge notOut
  rw [atLarger, atFuel] at same
  have finalEq : final' = final := by
    injection same with _ finalEq
  exact ⟨values', final', atLarger, finalEq, post'.1⟩

/-- A successful resident increment helper call preserves the report-aware
hosted relation. The helper is the actual generated increment function after
linking; the source heap relation supplies its justified `.inc 1 true` call.
The returned run is in the exact fixed-final-store shape expected by
`PanicCoreRun.panicFunction_runs_of_shape`. -/
theorem panicCore_increment_run
    {n : Wasm.Module} {sm : Fir.Wasm.Module}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed}
    {a : Wasm.Store Host} {b : Wasm.Store Unit} {default : UInt32}
    {ordinal idx : Nat} {f e : Fir.Wasm.Function} {tf : Wasm.Function}
    {guard : CallGuard} {tables : ClosureTables} {h : Spec.Heap .bits32}
    {am : AddrMap} {v : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe) a b)
    (source : MemRel (Hosting.lists guard) tables h a.host.runtime.heap am)
    (object : SpecObjectRel am (Word32.ofUInt32 default) v)
    (retain : Spec.retains h v = .ok h')
    (reportStart : heapBase ≤ (reportDescriptor n).start)
    (reportFinish : (reportDescriptor n).finish ≤ start)
    (startFits : start ≤ UInt32.size)
    (emitted : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal 1 true = .ok f)
    (same : FirTalos.Binary.HelperStays.Same f e)
    (adapted : FirTalos.function sm e = .ok tf)
    (closed : n.imports = [])
    (found : n.funcs[idx]? = some tf) :
    ∃ mid b1,
      incrementReference a.host.runtime.heap (Word32.ofUInt32 default) 1 true = .ok mid ∧
      Wasm.TerminatesWith {} n idx b [.i32 default]
        (fun final values => final = b1 ∧ values = []) ∧
      HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
        (replaceHeap a mid) b1 ∧ b1.globals = b.globals := by
  obtain ⟨targetHeap, resident, mirrors⟩ := rel.store.memory
  have targetRel : HeapRel tables h targetHeap am := mirrors.heapRel source.heap source.2.blocks
  have fine : Fine tables h am a [.i32 default] (.inc 1 true) := by
    refine ⟨Word32.ofUInt32 default, v, h', ?_, object, retain⟩
    simp [objectArg]
  obtain ⟨values, sourceMid, targetMid, sourceInvoke, targetInvoke,
      sourceInside, targetInside, shares, targetFrontier⟩ :=
    FirTalos.Linking.mutates_increment (start := start) (amount := 1) (check := true)
      source.heap targetRel source.2.blocks mirrors fine
  obtain ⟨mid, sourceIncrement', _, sourceOut⟩ := incrementFn_return sourceInvoke
  have sourceIncrement : incrementReference a.host.runtime.heap
      (Word32.ofUInt32 default) 1 true = .ok mid := by
    simpa [clearFailure] using sourceIncrement'
  have sourceMidEq : mid = sourceMid := by
    have := congrArg (fun store : Wasm.Store Host => store.host.runtime.heap) sourceOut
    exact (by simpa [replaceHeap] using this.symm)
  subst sourceMid
  obtain ⟨targetMid', targetIncrement', _, targetOut⟩ := incrementFn_return targetInvoke
  have targetIncrement : incrementReference targetHeap (Word32.ofUInt32 default) 1 true =
      .ok targetMid' := by
    simpa [replaceHeap, clearFailure] using targetIncrement'
  have targetMidEq : targetMid' = targetMid := by
    have := congrArg (fun store : Wasm.Store Host => store.host.runtime.heap) targetOut
    exact (by simpa [replaceHeap] using this.symm)
  subst targetMid'
  have exactWords : ∀ hdr, targetHeap.readLiveHeader (Word32.ofUInt32 default) = .ok hdr →
      hdr.ExactWords targetHeap.memory (Word32.ofUInt32 default) := by
    intro hdr read
    exact mirrors.exactWords source.2 (FirTalos.Linking.retains_live object retain)
      source.heap read
  have helperRun := FirTalos.ResidentIncrement.increment_copy_runs (env := {})
    (tail := []) (idx := idx) emitted same.params same.results same.locals same.body
    adapted (by rw [closed]; rfl) (by rw [closed]; simpa using found)
    resident exactWords targetIncrement
  have postRelation : ∀ (final : Wasm.Store Unit) (values : List Wasm.Value),
      values = [] ∧ (∃ mem, final = { b with mem := mem } ∧
        ResidentMemoryRel targetMid mem ∧ SameTail b.mem mem) →
      HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
        (replaceHeap a mid) final := by
    intro final out ⟨outNil, mem, finalEq, memory', tail⟩
    subst final
    have pos : 0 < a.host.runtime.heap.heapCursor := by
      have base := rel.startBase
      have cursor := rel.startLe
      have heapBasePos : 0 < heapBase := by decide
      omega
    have noAlloc := sourceInside.quiet targetInside mirrors source.heap source.2.blocks
      resident memory' tail
    have view' := rel.store.spared resident mirrors pos
      (sourceInside.spares mirrors source.2.blocks)
      (targetInside.spares_other mirrors source.heap source.2.blocks)
      shares memory' targetFrontier rel.startBase
    have writing := hostedStoreRel_writing (n := n) (T := T) (start := start)
      (g := g) (world0 := world0) (dispatch := dispatch) (descriptors := descriptors)
      (lowInv := ReportImage n observe) rel.startBase
      (reportImage_lowCongr reportStart reportFinish startFits)
    exact writing.replace rel noAlloc view'
  have relatedRun : Wasm.TerminatesWith {} n idx b
      [.i32 (UInt32.ofNat (Word32.ofUInt32 default).value)]
      (fun final out => out = [] ∧
        HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
          (replaceHeap a mid) final ∧ final.globals = b.globals) := by
    obtain ⟨fuel, all⟩ := helperRun
    refine ⟨fuel, fun larger ge => ?_⟩
    obtain ⟨out, final, ran, post⟩ := all larger ge
    refine ⟨out, final, ran, post.1, postRelation final out post, ?_⟩
    obtain ⟨_, rfl, _⟩ := post.2
    rfl
  obtain ⟨b1, fixedRun, after⟩ := terminatesWith_fixed_final relatedRun
  exact ⟨mid, b1, sourceIncrement,
    (by simpa [Word32.ofUInt32_ofNat_value] using fixedRun), after⟩

end FirTalos.Binary.PanicCoreIncrement

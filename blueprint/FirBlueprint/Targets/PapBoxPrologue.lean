import FirBlueprint.Targets.PapNumericPrefix
import FirTalos.ConcreteRuntimeAlignment

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Execute one caller-side `UInt64` box prologue
(`.localGet src :: .call boxId :: .localSet dst`) before the PAP, for arbitrary
pre-existing locals, operand stack, outer frames, Wasm/host globals, and
instruction suffix. No `NamedHop`, `lowerSupported`, or fixed local layout is
assumed. -/
theorem boxUInt64Prologue
    {sm : Fir.Wasm.Module} {m : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {caller : Fir.Wasm.Function} {rt : RuntimeState} {env : Env}
    {st : Wasm.Store Host} {ls : Wasm.Locals} {w : RefinementWitness}
    {srcId dstId : FVarId} {src dst boxId reserve : Nat} {n : UInt64}
    (adapted : FirTalos.adapt sm = .ok m)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (state : FirTalos.Concrete.StateRelated caller rt env st ls w)
    (size : ConcreteLocalFrameAligned caller rt env st ls w)
    (budget : st.host.runtime.heap.AddressSpaceBudget (boxScalarAllocationBytes + reserve))
    (hit : lookup env srcId = some (.scalar (.uint64 n)))
    (srcSlot : findFVar? (functionBindings caller) srcId = some src)
    (dstSlot : findFVar? (functionBindings caller) dstId = some dst)
    (dstKind : (functionBindings caller)[dst]?.map Prod.snd = some .tobject)
    (boxIndex : callIndex? sm (.runtime (.box .uint64 .tobject)) = some boxId) :
    let rt' := (alloc rt (.boxed LCNF.ImpureType.uint64 (.scalar (.uint64 n)))).1
    let env' := Fir.LeanIR.Impure.bind env dstId (.object (.heap rt.nextLocation))
    ∃ (heap : MemoryState) (addr : Word32) (next : Wasm.Locals) (w' : RefinementWitness),
      Fir.Wasm.Concrete.boxScalar st.host.runtime.heap (.uint64 n) = .ok (heap, addr) ∧
      ls.set? dst (.i32 (UInt32.ofNat addr.value)) = some next ∧
      next.values = ls.values ∧
      w.Extends w' ∧
      ClosureAllocationsPersistent w w' ∧
      w'.locations.lookup? rt.nextLocation = some addr ∧
      (replaceHeap st heap).host.runtime.heap.AddressSpaceBudget reserve ∧
      FirTalos.Concrete.StateRelated caller rt' env' (replaceHeap st heap) next w' ∧
      ConcreteLocalFrameAligned caller rt' env' (replaceHeap st heap) next w' ∧
      ∀ (rest : Wasm.Program) (frames : List StructuredWasmFrame),
        FinitePath (StructuredWasmStep m.wasmModule hosts.env) 3
          ⟨st, .running ls (.localGet src :: .call boxId :: .localSet dst :: rest), frames⟩
          ⟨replaceHeap st heap, .running next rest, frames⟩ := by
  intro rt' env'
  have readSrc : ls.get src = some (.i64 n) := by
    obtain ⟨idx, _, _, found, _, read, valRel⟩ := state.2.2 hit
    cases Option.some.inj (found.symm.trans srcSlot)
    cases valRel with
    | word32 r => cases r
    | word64 r => cases r; exact read
    | float32Bits r => cases r
    | float64Bits r => cases r
  obtain ⟨heap, addr, boxed, remaining⟩ :=
    state.1.heap.frontier.boxScalar_eq_ok_of_budget (.uint64 n) budget
      (Nat.le_add_right boxScalarAllocationBytes reserve)
  have reserveOk : (replaceHeap st heap).host.runtime.heap.AddressSpaceBudget reserve := by
    simpa only [replaceHeap, clearFailure, Nat.add_sub_cancel_left] using remaining
  obtain ⟨actualRt, actualVal, w', ext, closurePers, runtimeRel, valRel, semBox⟩ :=
    FirTalos.Concrete.ConcreteRuntimeRel.boxScalar state.1 boxed
  rw [semanticBox_heap_eq_of_tagged_disallowed rt (.uint64 n) rfl] at semBox
  cases Except.ok.inj semBox
  have mapped : w'.locations.lookup? rt.nextLocation = some addr :=
    valueRel_heapObject_mapped valRel
  obtain ⟨next, write, nextSize⟩ :=
    size.set? (nextRuntime := rt') (nextEnv := env')
      (nextStore := replaceHeap st heap) (nextWitness := w')
      (physical := .i32 (UInt32.ofNat addr.value)) dstSlot
  have nextValues : next.values = ls.values := by
    unfold Wasm.Locals.set? at write
    split at write
    · cases write; rfl
    · split at write
      · cases write; rfl
      · contradiction
  have nextEq : ({ next with values := ls.values } : Wasm.Locals) = next := by
    rcases next with ⟨ps, locs, vals⟩
    dsimp only at nextValues
    rw [nextValues]
  --    across `localUpdate_of_set? write` and `ext`), giving post-box `StateRelated`.
  have envRel' : FirTalos.Concrete.EnvLocalsRelated w' (functionBindings caller) env' next :=
    FirTalos.Concrete.EnvLocalsRelated.bind state.2.2 dstSlot dstKind
      (localUpdate_of_set? write) ext (.word32 valRel)
  have state' : FirTalos.Concrete.StateRelated caller rt' env' (replaceHeap st heap) next w' :=
    ⟨runtimeRel, rfl, envRel'⟩
  have step : boxStep .uint64 .tobject st [.i64 n] =
      .Return [.i32 (UInt32.ofNat addr.value)] (replaceHeap st heap) := by
    simp [boxStep, clearFailure, decodeBoxedScalar, boxed, replaceHeap]
  refine ⟨heap, addr, next, w', boxed, write, nextValues, ext, closurePers, mapped,
    reserveOk, state', nextSize, ?_⟩
  intro rest frames
  have path := importSet (step := boxStep .uint64 .tobject) (rest := rest) (frames := frames)
    (.localGet readSrc .nil) adapted resolved boxIndex rfl rfl rfl step write
  rw [nextEq] at path
  exact path

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

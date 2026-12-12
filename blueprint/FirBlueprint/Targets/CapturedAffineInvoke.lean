import FirBlueprint.Targets.CapturedAffineWidth

/-! Distinguish an input that cannot be represented from a trap after
control has reached the generated affine export. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension FirBlueprint.Targets.NatFragment
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

/-- Keep the actual result of the call, including traps and fuel exhaustion.
A missing result means that the call itself could not be made. -/
def invoke? (program : Fir.LeanIR.ImpureProgram) (gas a b : Nat) :
    Option (Wasm.Result Host) := do
  let c ← (checkUnifiedCompilation program).toOption
  let start := initialStore c.symbolic c.target.wasmModule unifiedProvider
  let (middle, l) ← (allocateNatural start.host.runtime.heap a).toOption
  let (heap, r) ← (allocateNatural middle b).toOption
  let idx ← c.target.wasmModule.findExport (``sourceAffineNat).toString
  return Wasm.run gas c.target.wasmModule idx (replaceHeap start heap)
    [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] c.hosts.env

theorem projection (program : Fir.LeanIR.ImpureProgram) (gas a b : Nat) :
    evaluateNat? program gas a b =
      (do let .Success values last ← invoke? program gas a b | none
          decodeResult? last values) := by
  simp only [evaluateNat?, run?, invoke?, bind_assoc, pure_bind]
  rfl

open private depth checked from FirBlueprint.Targets.CapturedAffineDepth

theorem invoke_iff (gas a b : Nat) :
    (invoke? capturedAffineNat gas a b).isSome = true ↔ inputEnd a b ≤ wordModulus := by
  obtain ⟨sym, target, hosts, compiled, _⟩ := arbitrary
  have check : checkUnifiedCompilation capturedAffineNat = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, compiled.1, compiled.2.2.1, compiled.2.2.2,
      Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨i, _, found, _⟩ := depth (checked compiled)
  simp only [invoke?, check, Except.toOption, Bind.bind, Option.bind_some, found]
  constructor
  · intro got
    obtain ⟨out, ran⟩ := Option.isSome_iff_exists.mp got
    simp only [Option.bind_eq_some_iff] at ran
    obtain ⟨⟨mid, l⟩, first, ⟨heap, r⟩, second, _⟩ := ran
    apply prepare_fits (sym := sym) (m := target.wasmModule)
      (st := replaceHeap (initialStore sym target.wasmModule natAddProvider) heap) (l := l) (r := r)
    change (allocateNatural (initialStore sym target.wasmModule natAddProvider).host.runtime.heap a).toOption =
      some (mid, l) at first
    change (allocateNatural mid b).toOption = some (heap, r) at second
    simp only [prepare?, first, second, Bind.bind, Option.bind_some]
    rfl
  · intro room
    unfold inputEnd at room
    obtain ⟨_, _, _, _, _, first, second, _⟩ := marshalPair sym target.wasmModule a b 0 (by omega)
    simp [first, second]

/-- The measured nesting depth applies to all Wasm results, even traps.
The reversed operand stack is the one passed to the actual export. -/
theorem invoke_eq {sym target hosts a b middle heap l r i}
    (compiled : Compiles capturedAffineNat sym target hosts)
    (first : allocateNatural (initialStore sym target.wasmModule unifiedProvider).host.runtime.heap a =
      .ok (middle, l))
    (second : allocateNatural middle b = .ok (heap, r))
    (found : target.wasmModule.findExport (``sourceAffineNat).toString = some i) (gas : Nat) :
    invoke? capturedAffineNat gas a b =
      some (if gas = 0 then .OutOfFuel else
        Wasm.run 1 target.wasmModule i
          (replaceHeap (initialStore sym target.wasmModule unifiedProvider) heap)
          [physicalOfLane (.word32 r), physicalOfLane (.word32 l)] hosts.env) := by
  obtain ⟨_, _, index, absent, fn, flat⟩ := depth (checked compiled)
  cases Option.some.inj (index.symm.trans found)
  have one := NumericBody.singleDepth_run absent fn flat
  have check : checkUnifiedCompilation capturedAffineNat = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, compiled.1, compiled.2.2.1, compiled.2.2.2,
      Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  simp only [invoke?, check, Except.toOption, Bind.bind, Option.bind_some, first, second, index]
  cases gas with
  | zero => rw [(one _ _ _ 0).2]; rfl
  | succ k => rw [(one _ _ _ k).1]; rfl


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine

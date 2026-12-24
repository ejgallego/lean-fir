import FirTalos.Binary.BinaryModel

/-!
How does `binaryModel` read a run that uses up its memory, or that reports a
panic and then never ends?
See `bugs/FIR-BUG-wasm-none-binary-model-exhaustion.md`.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open Lean.Compiler.LCNF

/-! ## The two readings -/

/-- A trap whose report area has not overflowed is read as a wrong run. -/
theorem trap_wrong {m : Wasm.Module} {init : TargetInit} {n : Nat} {st : Wasm.Store Unit} {msg : String}
    {reports : Array Observed}
    (clean : readPanicReports st.mem (reportDescriptor m) = .ok (reports, false)) :
    interpretResult m init n (.Trap st msg) = .goesWrong reports := by
  simp [interpretResult, clean]

/-- A wrong run never refines a source run that returns. -/
theorem wrong_not_returns {E₁ E₂ R₁ R₂ X₁ : Type} {ev : E₁ → E₂ → Prop} {res : R₁ → R₂ → Prop}
    {cut : Array E₁ → Nat → X₁ → Prop} {t : Array E₁} {s : Array E₂} {w : Nat} {r : R₂} :
    ¬ Behavior.Refines ev res cut (.goesWrong t) (.terminates s w r : Behavior E₂ R₂ Unit) := by
  simp [Behavior.Refines]

/-- A run without an end is always read with an empty trace. -/
theorem endless_empty {m : Wasm.Module} {exp : Nat} {init : TargetInit} {raw : RawTargetBehavior}
    (endless : ∀ fuel, isTerminatingResult
      (Wasm.run fuel m exp (binaryInitialStore m init) (binaryEntryArgs init) {}) = false)
    (runs : moduleRuns m exp init raw) : raw = .silentDiverges #[] init.world := by
  rcases runs with ⟨n, min, _⟩ | ⟨_, eq⟩
  · have := min.1; rw [endless n] at this; cases this
  · exact eq

/-- It does not refine a source run that reports a panic and then loops. -/
theorem empty_not_reported {res : RawTargetResult → Unit → Prop}
    {cut : Array Observed → Nat → ExhaustionWitness → Prop} {w w' : Nat} {e : Observed} :
    ¬ Behavior.Refines Eq res cut (.silentDiverges #[] w)
      (.silentDiverges #[e] w' : Behavior Observed Unit ExhaustionWitness) := by
  simp [Behavior.Refines, TraceRel]

/-! ## A compiled and accepted program: `fun x y => (x, y)` -/
def par (n : Name) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := ImpureType.tobject, borrow := false }
def pairInfo : CtorInfo := { name := `Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }
def pairProgram : ImpureProgram := { decls := #[
  { name := `pair, levelParams := [], type := ImpureType.object, params := #[par `x, par `y]
    value := .code (.let { fvarId := ⟨`p⟩, binderName := `p, type := ImpureType.object
                           value := .ctor pairInfo #[.fvar ⟨`x⟩, .fvar ⟨`y⟩] } (.return ⟨`p⟩))
    inlineAttr? := none }] }
def start : TargetInit :=
  { args := #[.word32 (Word32.ofUInt32 3), .word32 (Word32.ofUInt32 5)], hostAddrs := []
    state := { mem := MemoryState.initial, caches := [] }, world := 0 }
def showB : RawTargetBehavior → String
  | .terminates t _ _ => s!"returns, {t.size} reports"
  | .goesWrong t => s!"goes wrong, {t.size} reports"
  | .exhausted .. => "exhausted"
  | _ => "other"
def report : IO Unit := do
  let m : Spec.Module := Spec.Module.ofProgram pairProgram fun _ => {}
  IO.println (match Spec.checkTier1Ownership .bits32 m `pair with | .ok _ => "accepted" | .error e => s!"refused: {repr e}")
  match typedBinaryBackend.compile pairProgram #[`pair] with
  | .error _ => IO.println "not compiled"
  | .ok art =>
    match typedBinaryBackend.lookupExport art `pair, decodeWasmModule art.bytes with
    | some (i, _), .ok d =>
      let st := binaryInitialStore d start
      let go (what : String) (st : Wasm.Store Unit) : IO Unit := do
        let r := Wasm.run 400 d i st (binaryEntryArgs start) {}
        let msg := match r with
          | .Trap _ m => s!"trap: {m}" | .Success .. => "success" | .Invalid m => s!"invalid {m}"
          | .OutOfFuel => "fuel" | _ => "thrown"
        let b := match r with
          | .Success .. => "returns" | r => showB (interpretResult d start 1 r)
        IO.println s!"{what}: {msg}; read as: {b}"
      go "empty heap" st
      -- all of the 4 GiB in use: 65536 pages, and the next free address 8 bytes below the end
      let full := { st with mem := { st.mem with pages := 65536 } }
      go "full heap" (syncInitialFrontier d full (4294967296 - 8))
    | _, _ => IO.println "no export"
/-- info: accepted
empty heap: success; read as: returns
full heap: trap: unreachable; read as: goes wrong, 0 reports -/
#guard_msgs in
#eval report

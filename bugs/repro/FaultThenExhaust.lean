import FirTalos.Binary.BinaryModel

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
open Lean.Compiler.LCNF

def par (n : Name) (t : Expr) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := false }
def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }
def fn (n : Name) (ps : Array (Param .impure)) (c : Code .impure) : Decl .impure :=
  { name := n, levelParams := [], type := ImpureType.object, params := ps, value := .code c, inlineAttr? := none }
def info : CtorInfo := { name := `Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

/-- `grow y` puts `y` in a new pair and calls itself with the pair.
`entry x` calls `grow x`: `x` is any object or small number, `y` must be a heap object. -/
def program : ImpureProgram := { decls := #[
  fn `grow #[par `y ImpureType.object] <|
    .let (ld `z ImpureType.tagged (.lit (.nat 0))) <|
    .let (ld `p ImpureType.object (.ctor info #[.fvar ⟨`y⟩, .fvar ⟨`z⟩])) <|
    .let (ld `r ImpureType.object (.fap `grow #[.fvar ⟨`p⟩])) (.return ⟨`r⟩),
  fn `entry #[par `x ImpureType.tobject] <|
    .let (ld `s ImpureType.object (.fap `grow #[.fvar ⟨`x⟩])) (.return ⟨`s⟩)] }

def m : Spec.Module := Spec.Module.ofProgram program fun _ => {}
def start : TargetInit :=
  { args := #[.word32 (Word32.ofUInt32 1)], hostAddrs := []
    state := { mem := MemoryState.initial, caches := [] }, world := 0 }

def acc {e : Type} [Repr e] : Except e Unit → String | .ok _ => "accepted" | .error e => s!"refused: {repr e}"

def report : IO Unit := do
  IO.println s!"tier 1: {acc (Spec.checkTier1Ownership .bits32 m `entry)}"
  IO.println s!"strict: {acc (Spec.checkOwnership .bits32 m `entry)}"
  let s0 : Spec.State .bits32 := Spec.start m `entry #[.object (.tagged 0 (by decide))] { heap := #[], trace := #[], world := 0, globals := [] }
  for n in [0:6] do
    match Spec.atTime m (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "no externs") s0 n with
    | .inr s => IO.println s!"source step {n}: running, {s.rt.heap.size} cells, {s.frames.length} frames"
    | .inl (.goesWrong _) => IO.println s!"source step {n}: goes wrong"
    | .inl _ => IO.println s!"source step {n}: other end"
  match typedBinaryBackend.compile program #[`entry] with
  | .error _ => IO.println "not compiled"
  | .ok art =>
    match typedBinaryBackend.lookupExport art `entry, decodeWasmModule art.bytes with
    | some (i, _), .ok d =>
      let st := binaryInitialStore d (binarySlots art) start
      for fuel in [500, 1000, 2000, 4000] do
        match Wasm.run fuel d i st (binaryEntryArgs start) {} with
        | .OutOfFuel => IO.println s!"target, fuel {fuel}: still running"
        | .Trap _ e => IO.println s!"target, fuel {fuel}: trap {e}"
        | .Success .. => IO.println s!"target, fuel {fuel}: success"
        | _ => IO.println "other"
      let full := { st with mem := { st.mem with pages := 65536 } }
      match Wasm.run 4000 d i (syncInitialFrontier d full (4294967296 - 1600)) (binaryEntryArgs start) {} with
      | .Trap last e =>
        let b := match trappedBehavior d start 1 last with | .exhausted .. => "exhausted" | .goesWrong _ => "goes wrong" | _ => "other"
        IO.println s!"target, 1600 bytes left: trap {e}; read as {b}"
      | .OutOfFuel => IO.println "target, 1600 bytes left: fuel"
      | _ => IO.println "target, 1600 bytes left: other"
    | _, _ => IO.println "no export"
#eval report

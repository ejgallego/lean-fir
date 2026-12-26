import FirTalos.Binary.BinaryModel

/-!
A small number passed to a join parameter that gets the kind `object`.
See `bugs/FIR-BUG-wasm-none-untied-join-decrement.md`.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder
abbrev Ty := Lean.Compiler.LCNF.ImpureType.tobject
abbrev Bit := Lean.Compiler.LCNF.ImpureType.uint8
def par (n : Name) (t : Expr) : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := false }
def ld (n : Name) (v : Lean.Compiler.LCNF.LetValue .impure) : Lean.Compiler.LCNF.LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := Bit, value := v }
def no : Lean.Compiler.LCNF.CtorInfo := { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
/-- `f x := jp j p g := (if g is false then dec p; return 7); jump j x false`.
With `other`, the flag has a second arm that also releases `p`. -/
def program (other : Bool) : ImpureProgram :=
  let first := .ctorAlt no (.dec ⟨`p⟩ 1 true false none (.let (ld `r (.lit (.uint8 7))) (.return ⟨`r⟩)))
  let arms := if other then #[first, .default (.dec ⟨`p⟩ 1 true false none (.return ⟨`g⟩))] else #[first]
  let body := .jp ⟨⟨`j⟩, `j, #[par `p Ty, par `g Bit], Bit, .cases ⟨`Bool, Bit, ⟨`g⟩, arms⟩⟩ <|
    .let (ld `b (.lit (.uint8 0))) (.jmp ⟨`j⟩ #[.fvar ⟨`x⟩, .fvar ⟨`b⟩])
  { decls := #[{ name := `f, levelParams := [], type := Bit, params := #[par `x Ty], inlineAttr? := none
                 value := .code body }] }
def source (m : Spec.Module) : Nat → Spec.State .bits32 → String
  | 0, _ => "running"
  | n + 1, s => match Spec.step m (Spec.stickyRcPolicy _) (fun _ _ _ => .refuse "") s with
    | .inr s => source m n s
    | .inl (.terminates _ _ (.scalar (.uint8 v))) => s!"returns {v}"
    | .inl _ => "other"
/-- The number 5 as a tagged word. -/
def start : TargetInit :=
  { args := #[.word32 (Word32.ofUInt32 11)], hostAddrs := []
    state := { mem := MemoryState.initial, caches := [] }, world := 0 }
def target (p : ImpureProgram) : String :=
  match typedBinaryBackend.compile p #[`f] with
  | .error _ => "not compiled"
  | .ok art => match typedBinaryBackend.lookupExport art `f, decodeWasmModule art.bytes with
    | some (i, _), .ok d => match Wasm.run 100 d i (binaryInitialStore d (binarySlots art) start) (binaryEntryArgs start) {} with
      | .Success [.i32 v] _ => s!"returns {v}"
      | .Trap _ msg => s!"trap: {msg}"
      | _ => "other"
    | _, _ => "no export"
/--
info: other arm false: accepted; source returns 7; target returns 7
other arm true: accepted; source returns 7; target returns 7
-/
#guard_msgs in
#eval show IO Unit from do
  for other in [false, true] do
    let p := program other
    let m := Spec.Module.ofProgram p fun _ => {}
    let ok := match Spec.checkTier1Ownership .bits32 m `f with | .ok _ => "accepted" | .error e => s!"refused {repr e}"
    IO.println s!"other arm {other}: {ok}; source {source m 20 (Spec.start m `f #[.object (.tagged 5 (by decide))])}; target {target p}"

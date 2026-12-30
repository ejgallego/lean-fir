import Fir.LeanIR.Spec
import Fir.Compiler.Unrefined
import Fir.Compiler.Contract
/-!
An accepted program reports a panic and then reads object field 1 of a
constructor that has one object field and one word field. The binary returns
the word as a pointer. The word points into the panic report, so the next
increment changes the text of the report. Usage: `bugs/FIR-BUG-contract-report-before-wrong-shape.md`.
-/

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler
open Lean.Compiler
open Lean.Compiler.LCNF.ImpureType (tobject object uint8 usize)
def id' (n : Name) : FVarId := ⟨n⟩
def x := id' `x
def y := id' `y
def z := id' `z
def w := id' `w
def c := id' `c
def u := id' `u
def r := id' `r
def param (id : FVarId) (t : Expr) (borrow := false) : Param := ⟨id, id.name, t, borrow⟩
def fn (n : Name) (ps : Array Param) (t : Expr) (k : Code) : Decl :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none, value := .code k }
def pc : Decl := { fn `panicCore #[param x LCNF.ImpureType.erased, param y tobject true, param z object] tobject (.unreach tobject) with value := .extern ⟨[]⟩ }
def T : LCNF.CtorInfo := ⟨`T,0,1,1,0⟩
def lt (v : FVarId) (t : Expr) (e : LCNF.LetValue .impure) (k : Code) : Code := .let ⟨v,v.name,t,e⟩ k
def body (addr : Nat) (wrongField : Bool) : Code :=
  lt z object (.lit (.str "bbbbbbbb")) <| lt y tobject (.lit (.nat 42)) <| lt u usize (.lit (.usize (UInt64.ofNat addr))) <|
  lt c object (.ctor T #[.fvar y]) <| .uset c 1 u <|
  lt r tobject (.fap `panicCore #[.erased,.fvar y,.fvar z]) <|
  lt w tobject (.oproj (if wrongField then 1 else 0) c) <| .inc w 1 true false <| .dec c 1 true false none <| .dec r 1 true false none <| .return w
def mk (addr : Nat) (b : Bool) := Module.ofProgram ⟨#[pc, fn `bad #[param x uint8] tobject (body addr b)]⟩ (fun _ => { publicIO := false })
def go (m : Spec.Module) : Nat → State .bits32 → String
  | 0, _ => "timeout"
  | n+1, st => match step m (stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unexpected") st with
    | .inl (.goesWrong tr) => s!"goesWrong, public trace {(publicTrace m tr).size}"
    | .inl (.terminates tr ..) => s!"terminates, public trace {(publicTrace m tr).size}"
    | .inl _ => "other"
    | .inr s => go m n s
#eval do
  IO.FS.createDirAll ".deps/report-fault"
  for b in [false, true] do
    let m := mk 0 b
    IO.println s!"wrongField={b} check={(checkTier1Wide .bits32 m `bad).isOk} {(match checkTier1Wide .bits32 m `bad with | .error e => toString e | _ => "")} unrefined={Unrefined.unrefined m `bad} source: {go m 60 (start m `bad #[.scalar (.uint8 0)] {})}"
    match Contract.compileBinaryArtifact m.program #[`bad] with
    | .error e => IO.println s!"compile: {e.take 300}"
    | .ok art =>
      let .ok d := Fir.Wasm.Emit.ResidentPanicReport.place {capacity := Contract.floorReportBytes} art.linked.dataSegments | IO.println "place"
      IO.println s!"descriptor {d.start} {d.byteLength}"
      let m' := mk (d.start+8) b
      let .ok art' := Contract.compileBinaryArtifact m'.program #[`bad] | IO.println "second"
      let .ok d' := Fir.Wasm.Emit.ResidentPanicReport.place {capacity := Contract.floorReportBytes} art'.linked.dataSegments | IO.println "place"
      IO.println s!"descriptor again {d'.start}; check {(checkTier1Wide .bits32 m' `bad).isOk}; source {go m' 60 (start m' `bad #[.scalar (.uint8 0)] {})}"
      IO.FS.writeBinFile s!".deps/report-fault/fault-{b}.wasm" art'.bytes

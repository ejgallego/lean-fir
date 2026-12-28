import FirTalos.HostedModel
import FirTalos.HostedExternalServiceBridge
import Fir.Compiler.WideCheck

/-! Executable counterexample: `idle_at_call` does not hold for hosts whose guard ignores the program (`HostedClosureIdle`).
A legal run of an accepted program can go on after the source has stopped. The object that a host returns then is
arbitrary, and an application of it leaves a projection pending when the next import is called.

The run below uses the guard `open`. The guard `strict` accepts the same calls: it asks for some tables and some source
heap that justify the call, and the tables may give `f` any descriptor of the module. -/

set_option autoImplicit false
namespace FirTalos.ClosureShapes.IdleCheck

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.HostedTrace
open FirTalos FirTalos.HostedSteps FirTalos.Simulation FirTalos.Correctness FirTalos.GenericTargetMachine
open Lean.Compiler.LCNF.ImpureType (object tobject erased)

private def v (n : Name) : FVarId := ⟨n⟩
private def param (n : Name) (t : Expr) (borrow := false) : Spec.Param := ⟨v n, n, t, borrow⟩
private def decl (n : Name) (ps : Array Spec.Param) (t : Expr) (body : Spec.Code) : Spec.Decl :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none, value := .code body }
private def bind (n : Name) (t : Expr) (e : LCNF.LetValue .impure) (k : Spec.Code) : Spec.Code := .let ⟨v n, n, t, e⟩ k

/- the first parameter of `f` is erased, the first parameter of `g` is not -/
private def f := decl `f #[param `e erased, param `y tobject] tobject
  (.dec (v `y) 1 true false none (bind `r tobject (.lit (.nat 7)) (.return (v `r))))
private def g := decl `g #[param `x tobject, param `y tobject] tobject (.dec (v `x) 1 true false none (.return (v `y)))
private def closeF := decl `closeF #[param `x tobject true] object (bind `k object (.pap `f #[.erased]) (.return (v `k)))
private def closeG := decl `closeG #[param `x tobject] object (bind `k object (.pap `g #[.fvar (v `x)]) (.return (v `k)))
private def host : Spec.Decl :=
  { name := `host, params := #[param `x object true], levelParams := [], type := object, inlineAttr? := none
    value := .extern ⟨[]⟩ }
/- the projection has the type `object`, but the field of the argument below holds the number 5 -/
private def entry := decl `entry #[param `p object true] tobject
  (bind `y object (.oproj 0 (v `p))
    (bind `c object (.fap `host #[.fvar (v `y)])
      (bind `a tobject (.lit (.nat 3))
        (bind `r tobject (.fvar (v `c) #[.fvar (v `a)]) (.return (v `r))))))
private def mod := Spec.Module.ofProgram ⟨#[f, g, closeF, closeG, host, entry]⟩

#guard (Spec.checkTier1Wide .bits32 mod `entry).isOk
#guard Unrefined.unrefined mod `entry

/-! The source stops at the projection. -/

private def heap : Spec.Heap .bits32 :=
  #[{ object := .ctor ⟨0, #[.object (.tagged 5 (by decide))], #[], #[]⟩, rc := 1 }]
private def source (n : Nat) := Spec.atTime mod (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "no")
  (Spec.start mod `entry #[.object (.heap 0)] { heap }) n
#guard match source 20 with | .inl (.goesWrong #[]) => true | _ => false

/-! The target goes on. Its host answers a request with a number, which no source request has, because the parameter has
the type `object`. The answer is a closure of `f` with the descriptor of `g`. -/

private def run : Except String (Nat × Nat) := do
  let art ← (FirTalos.hostedBackend.compile mod.program #[`entry]).mapError fun _ => "compile"
  let some (sym, _) := FirTalos.hostedLookupExport art `entry | throw "export"
  let .ok hosts := resolveHostsIn (.lists .open) art.symbolic | throw "hosts"
  let some fn := art.adapted.wasmModule.funcs[sym.sourceIndex]? | throw "function"
  let .ok (mem, p) := allocateConstructor .initial ⟨`C, 0, 1, 0, 0⟩ #[Word32.ofUInt32 11] | throw "argument"
  let oracle : TargetOracle := fun _ args mem world =>
    match args.toList with
    | [.word32 w] =>
      if w.value % 2 = 0 then .refuse "no"
      else match allocateClosure mem art.symbolic.closureDispatch art.symbolic.closureDescriptors `f 2 #[.tobject]
          #[.word32 (Word32.ofUInt32 11)] with
        | .ok (mem, c) => .ok (.word32 c) mem world none
        | .error _ => .refuse "allocation"
    | _ => .refuse "no"
  let init : TargetInit := ⟨#[.word32 p], [p], ⟨mem, []⟩, 0⟩
  let store := initializeInstance art init (hostedServices.externals oracle)
  let machine := returnMachine (readInstance art init) (hostedServices.trap oracle) art.adapted.wasmModule hosts.env
  for i in [0:400] do
    match atTime machine (entryFrame store fn init) i with
    | .inr s =>
      if let .running _ (.call l :: _) := s.control then
        if let some row := art.symbolic.imports[l]? then
          if let .runtime (.dec ..) := row.key then return (i, s.store.host.closureRemaining)
    | .inl _ => throw s!"stopped at {i}"
  throw "no call"

#guard match run with | .ok (_, 1) => true | _ => false

end FirTalos.ClosureShapes.IdleCheck

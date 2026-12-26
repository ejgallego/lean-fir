import FirTalos.HostedClosureExcess

/-! Executable regression for the excess-argument path. The apply function gives
the result of the source. -/

namespace FirTalos.HostedSteps.ExcessExample

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open Lean.Compiler.LCNF.ImpureType (object tobject)
private def x : FVarId := ⟨`x⟩
private def y : FVarId := ⟨`y⟩
private def z : FVarId := ⟨`z⟩
private def k : FVarId := ⟨`k⟩
private def param (id : FVarId) (t : Expr) (borrow := false) : Spec.Param :=
  ⟨id, id.name, t, borrow⟩
private def decl (n : Name) (ps : Array Spec.Param) (t : Expr) (body : Spec.Code) : Spec.Decl :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none, value := .code body }
private def binary := decl `fst #[param x tobject, param y tobject] tobject (.return x)
private def pap := decl `pap #[param x tobject] object (.let ⟨k,`k,object,.pap `fst #[.fvar x]⟩ (.return k))
private def entry := decl `app #[param x tobject,param y tobject] tobject
  (.let ⟨k,`k,object,.pap `pap #[]⟩
    (.let ⟨z,`z,tobject,.fvar k #[.fvar x,.fvar y]⟩ (.return z)))
private def mod := Spec.Module.ofProgram ⟨#[binary,pap,entry]⟩
private def outcome (n : Nat) := Spec.atTime mod (Spec.stickyRcPolicy .bits32)
  (fun _ _ _ => .refuse "unused")
  (Spec.start mod `app #[.object (.tagged 2 (by decide)),.object (.tagged 3 (by decide))]) n
private def targetResult : Bool := Id.run do
  let .ok art := FirTalos.hostedBackend.compile mod.program #[`app] | return false
  let some (sym,_) := FirTalos.hostedLookupExport art `app | return false
  let .ok hosts := FirTalos.Concrete.resolveHosts art.symbolic | return false
  let some fn := art.adapted.wasmModule.funcs[sym.sourceIndex]? | return false
  let init : TargetInit := ⟨#[.word32 (Word32.ofUInt32 5), .word32 (Word32.ofUInt32 7)],[],⟨.initial,[]⟩,0⟩
  let store := initializeInstance art init ⟨fun req _ => .error (.source (.externalFailure req.name "unused"))⟩
  let run := returnMachine (readInstance art init) (fun _ _ => .definedFail #[] 0 (.panic "trap"))
    art.adapted.wasmModule hosts.env
  let start := entryFrame store fn init
  let .inl (.terminates #[] 0 result) := atTime run start 300 | return false
  return match result.returned with | .word32 word => word.value == 5 | _ => false

#guard Spec.checkModule .bits32 mod
#guard (Spec.checkTier1Ownership .bits32 mod `app) == .error "closure"
#guard match outcome 5 with
  | .inr ⟨.call `pap #[.object (.tagged 2 _)], .apply #[.object (.tagged 3 _)] :: _, _⟩ => true
  | _ => false
#guard match outcome 15 with
  | .inl (.terminates #[] 0 (.tagged 2)) => true
  | _ => false
#guard targetResult

end FirTalos.HostedSteps.ExcessExample

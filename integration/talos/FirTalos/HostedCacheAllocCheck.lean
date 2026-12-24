import FirTalos.HostedCachePublication
namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


/- A checked closed-lazy initializer allocates two objects. A subsequent call
   starts from the first final state and must reuse its published root. -/
namespace AllocatingExample
open Lean.Compiler.LCNF.ImpureType (object tobject)
private def x : FVarId := ⟨`x⟩
private def y : FVarId := ⟨`y⟩
private def z : FVarId := ⟨`z⟩
private def lazyDecl : Spec.Decl :=
  {name := `nested, params := #[], levelParams := [], type := object, inlineAttr? := none,
   value := .code
     (.let ⟨y,`y,object,.ctor ⟨`Leaf,0,0,0,1⟩ #[]⟩
       (.let ⟨z,`z,object,.ctor ⟨`Root,0,1,0,0⟩ #[.fvar y]⟩ (.return z)))}
private def caller : Spec.Decl :=
  {lazyDecl with
    name := `caller, params := #[⟨x,`x,tobject,true⟩],
    value := .code (.let ⟨z,`z,object,.fap `nested #[]⟩ (.return z))}
private def m := Spec.Module.ofProgram ⟨#[lazyDecl,caller]⟩
  (fun n => if n == `nested then {initClass := .closedLazy} else {})
private def checkRun (steps : Nat) (reuseSteps : Nat) : Bool := Id.run do
  let .ok art := FirTalos.hostedBackend.compile m.program #[`caller] | return false
  let some (sym,_) := FirTalos.hostedLookupExport art `caller | return false
  let .ok hosts := FirTalos.Concrete.resolveHosts art.symbolic | return false
  let some fn := art.adapted.wasmModule.funcs[sym.sourceIndex]? | return false
  let init : TargetInit := ⟨#[.word32 (Word32.ofUInt32 5)],[],⟨.initial,[]⟩,42⟩
  let stores := fun (i : TargetInit) => initializeInstance art i
    ⟨fun req _ => .error (.source (.externalFailure req.name "unused"))⟩
  let step := fun (i : TargetInit) => returnMachine (readInstance art i)
    (fun _ _ => .goesWrong #[]) art.adapted.wasmModule hosts.env
  let .inl (.terminates #[] 42 res) :=
    atTime (step init) (entryFrame (stores init) fn init) steps | return false
  let .word32 ptr := res.returned | return false
  let .ok child := readObjectField res.final.mem ptr 0 | return false
  let .ok rootHeader := res.final.mem.readLiveHeader ptr | return false
  let .ok childHeader := res.final.mem.readLiveHeader child | return false
  unless rootHeader.persistent && childHeader.persistent && ptr != child do return false
  unless res.final.caches == [(`nested,.word32 ptr)] do return false
  let warm := {init with state := res.final}
  let .inl (.terminates #[] 42 again) :=
    atTime (step warm) (entryFrame (stores warm) fn warm) reuseSteps | return false
  return again.returned == res.returned && again.final.mem.heapCursor == res.final.mem.heapCursor

private def sourceRun (n : Nat) : Bool :=
  match Spec.atTime m (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unused")
      (Spec.start m `caller #[.object (.tagged 2 (by decide))] {world := 42}) n with
  | .inl (.terminates #[] 42 (.ctor 0 [.ctor 0 [] _ _] _ _)) => true
  | _ => false

#guard (Spec.checkTier1Ownership .bits32 m `caller).isOk
#guard Spec.checkModule .bits32 m
#guard !sourceRun 10 && sourceRun 11
#guard !checkRun 21 9 && checkRun 22 9 && !checkRun 22 8

end AllocatingExample
end FirTalos.HostedSteps

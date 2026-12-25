import FirTalos.HostedExternalVisibility

/-!
A regular entry calls two different closed-lazy scalar constants.
Compare the actual source globals just before its return with the
concrete cache projection of the corresponding target state and final instance.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm.Concrete FirTalos.HostedSteps
open Fir.LeanIR.InterpreterExamples

namespace CacheOrder

def scalarDecl (n : Name) (b : UInt64) : Spec.Decl :=
  decl n #[] u64Type (.code <| .let (letDecl r u64Type (.lit (.uint64 b))) (.return r))

def reader : Spec.Code :=
  .let (letDecl x u64Type (.fap `first #[])) <|
  .let (letDecl y u64Type (.fap `second #[])) <|
  .return y

def testModule := Spec.Module.ofProgram
  ⟨#[scalarDecl `first 1, scalarDecl `second 2,
      decl `main #[param z u64Type] u64Type (.code reader)]⟩
  (fun n => if n == `main then {} else {initClass := .closedLazy})

def namesAt (n : Nat) : Option (List Name) := do
  let .inr ⟨.code _ (.return returned),[],rt⟩ := Spec.atTime testModule
    (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unused")
    (Spec.start testModule `main #[.scalar (.uint64 0)] { world := 0 }) n | none
  let .inl (.terminates #[] 0 (.scalar (.uint64 2))) := Spec.atTime testModule
    (Spec.stickyRcPolicy .bits32) (fun _ _ _ => .refuse "unused")
    (Spec.start testModule `main #[.scalar (.uint64 0)] { world := 0 }) (n + 2) | none
  guard (returned == y)
  guard (rt.globals.lookup `first == some (.scalar (.uint64 1)))
  guard (rt.globals.lookup `second == some (.scalar (.uint64 2)))
  return rt.globals.map Prod.fst

def hosted (atStep : Nat) : Option (Array Name × List Name) := do
  let .ok art := FirTalos.hostedBackend.compile testModule.program #[`main] | none
  let some (exp, _) := FirTalos.hostedLookupExport art `main | none
  let .ok hosts := FirTalos.Concrete.resolveHosts art.symbolic | none
  let some fn := art.adapted.wasmModule.funcs[exp.sourceIndex]? | none
  let init : TargetInit := ⟨#[.word64 0], [], ⟨MemoryState.initial, []⟩, 0⟩
  let store := initializeInstance art init (externalImplOfOracle worldEchoOracle)
  guard store.host.failure?.isNone
  let machine := returnMachine (readInstance art init) (fun _ _ => .goesWrong #[])
    art.adapted.wasmModule hosts.env
  let .inr ⟨atReturn,.running ls [.localGet i,.ret],[]⟩ :=
    FirTalos.GenericTargetMachine.atTime machine (entryFrame store fn init) atStep | none
  guard (ls.get i == some (.i64 2))
  let .inl (.terminates #[] 0 ⟨state, .word64 2⟩) :=
    FirTalos.GenericTargetMachine.atTime machine (entryFrame store fn init) 128 | none
  guard (readInstance art init atReturn == state.caches)
  guard (state.caches.lookup `first == some (.word64 1))
  guard (state.caches.lookup `second == some (.word64 2))
  return (art.symbolic.initializers, state.caches.map Prod.fst)

#guard (Spec.checkTier1Ownership .bits32 testModule `main).isOk
#guard namesAt 14 == some [`second,`first]
#guard hosted 30 == some (#[`first,`second], [`first,`second])

end CacheOrder

import FirTalos.HostedExternalVisibility

/-!
The only difference between the two executions is the classification of
`constant`. Both use an empty cache at entry and the same echo import.
The source repeats a ground call. The target reuses the first result.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm.Concrete FirTalos.HostedSteps
open Fir.LeanIR.InterpreterExamples

namespace GroundCall

def reader : Spec.Code :=
  .let (letDecl x u64Type (.fap `constant #[])) <|
  .let (letDecl y u64Type (.fap `constant #[])) <|
  .return y

def testModule (kind : DeclInitClass) := Spec.Module.ofProgram
  ⟨#[externalDecl,decl `constant #[] u64Type (.code externalCode),
      decl `main #[] u64Type (.code reader)]⟩
  (fun n => if n == `main then {initClass := .closedLazy}
    else if n == `constant then {initClass := kind} else {publicIO := true})

def source : Spec.ExternalOracle .bits32 := fun q h w =>
  if q.name == `external && q.args == #[.scalar (.uint64 90)] then
    .ok (.scalar (.uint64 90)) h (w + 1) none
  else .refuse "unexpected external request"

/-- Source and target worlds and public call counts, measured after
checking the returned value and the published target slot. -/
def check (kind : DeclInitClass) : Option (Nat × Nat × Nat × Nat) := do
  let m := testModule kind
  let .ok () := Spec.checkTier1Ownership .bits32 m `main | none
  let .ok art := FirTalos.hostedBackend.compile m.program #[`main] | none
  let some (exp, _) := FirTalos.hostedLookupExport art `main | none
  let .ok hosts := FirTalos.Concrete.resolveHosts art.symbolic | none
  let some fn := art.adapted.wasmModule.funcs[exp.sourceIndex]? | none
  let init : TargetInit := ⟨#[], [], ⟨MemoryState.initial, []⟩, 0⟩
  let store := initializeInstance art init (externalImplOfOracle worldEchoOracle)
  guard store.host.failure?.isNone
  let machine := returnMachine (readInstance art init) (fun _ _ => .goesWrong #[])
    art.adapted.wasmModule hosts.env
  let .inl (.terminates raw w (.scalar (.uint64 90))) := Spec.atTime m
    (Spec.stickyRcPolicy .bits32) source (Spec.start m `main #[] {world := 0}) 128 | none
  let .inl (.terminates rawT wt ⟨state, .word64 result⟩) :=
    FirTalos.GenericTargetMachine.atTime machine (entryFrame store fn init) 256 | none
  guard (result == 90 && state.caches == [(`constant, .word64 90)])
  guard (raw.all (·.name == `external) && rawT.all (·.name == `external))
  return (w, (publicObservedTrace m raw).size, wt, rawT.size)

#guard check .closedLazy == some (1, 1, 1, 1)
#guard check .simpleGround == some (2, 2, 1, 1)

end GroundCall

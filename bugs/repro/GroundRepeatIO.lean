import FirTalos.HostedExternalVisibility

/-!
Two internal calls of a constant whose body calls a public import. Source
and target both evaluate the constant once, for a ground and for a lazy
constant. Before the fix the source evaluated a ground constant at each call.

`checkExport` calls an exported constant that has no cache slot.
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
#guard check .simpleGround == some (1, 1, 1, 1)

/-- Worlds after two target calls of the exported constant on one instance,
and after the source calls that correspond to them. Without an internal call
the constant has no slot, so the target evaluates it at each call. -/
def checkExport (kind : DeclInitClass) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let m := Spec.Module.ofProgram ⟨#[externalDecl,decl `constant #[] u64Type (.code externalCode)]⟩
    (fun n => if n == `constant then {initClass := kind} else {publicIO := true})
  let .ok () := Spec.checkTier1Ownership .bits32 m `constant | none
  let .ok art := FirTalos.hostedBackend.compile m.program #[`constant] | none
  guard (instanceSlots art).isEmpty
  let some (exp, _) := FirTalos.hostedLookupExport art `constant | none
  let .ok hosts := FirTalos.Concrete.resolveHosts art.symbolic | none
  let some fn := art.adapted.wasmModule.funcs[exp.sourceIndex]? | none
  let target (state : MemoryState × Nat) : Option (MemoryState × Nat) := do
    let init : TargetInit := ⟨#[], [], ⟨state.1, []⟩, state.2⟩
    let store := initializeInstance art init (externalImplOfOracle worldEchoOracle)
    guard store.host.failure?.isNone
    let machine := returnMachine (readInstance art init) (fun _ _ => .goesWrong #[])
      art.adapted.wasmModule hosts.env
    let .inl (.terminates _ w ⟨after, .word64 result⟩) :=
      FirTalos.GenericTargetMachine.atTime machine (entryFrame store fn init) 256 | none
    guard (result == 90 && after.caches.isEmpty)
    return (after.mem, w)
  let source (rt : Spec.Runtime .bits32) : Option (Spec.Runtime .bits32) := do
    let mut st := Spec.start m `constant #[] rt
    for _ in [:64] do
      match Spec.step m (Spec.stickyRcPolicy .bits32) source st with
      | .inr next => st := next
      | .inl (.terminates _ _ (.scalar (.uint64 90))) => return st.rt
      | .inl _ => none
    none
  let one ← target (MemoryState.initial, 0)
  let two ← target one
  let first ← source {world := 0}
  let again ← source {first with trace := #[], globals := []}
  let kept ← source {first with trace := #[]}
  return (one.2, two.2, first.world, again.world, kept.world)

/- `LegalInput.entrySlot` asks for an empty source global at a constant without
a slot. `ResultRel` allows for that: the runtime it relates to the target may be
the one before the global was filled. So the second target call corresponds to
`again`. The last number is a source call that keeps the filled global. The
contract of a single call does not cover chaining that exact runtime. -/
#guard checkExport .closedLazy == some (1, 2, 1, 2, 1)
#guard checkExport .simpleGround == some (1, 2, 1, 2, 1)

end GroundCall

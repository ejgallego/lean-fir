import FirTalos.HostedCacheEffect
import FirTalos.HostedCacheSite

/-!
# The two sides of an allocating lazy initializer

The entry guard pushes a zero-result label. After the initializer
has returned, the call to cacheSet writes its result and persists any
reachable heap graph. The last two globals and the caller's local are
then written by the compiled instruction stream.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {ctx : Fir.Wasm.Context} {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {wm : Wasm.Module}
  {env : Wasm.HostEnv Host} {time slot n : Nat} {name entry : Name}
  {rt : Spec.Runtime .bits32} {sc : Spec.Scope .bits32} {tail : Spec.Code}
  {d : LCNF.LetDecl .impure} {decl : Spec.Decl} {ty : ImpureType} {kind : AbiKind}
  {saved : List (Spec.Frame .bits32)} {v : Spec.Value .bits32}
  {c : ConcreteValue} {store : Wasm.Store Host} {ls : Wasm.Locals}
  {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {rel : E → Observed → Prop}

variable {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {spell : Name → String} {body : Spec.Code} {stOut : Wasm.Store Host}
  {s : CacheSite mod tables seed ctx source fn labels stack outer frames sc d tail rt
    before name slot kind}

namespace CacheSite

def continuation (s : CacheSite mod tables seed ctx source fn labels stack outer frames
    sc d tail rt before name slot kind) : Wasm.Program :=
  [.call s.setId,.globalSet (2 * slot + 1),.const 1,.globalSet (2 * slot)]

def guardLabel (s : CacheSite mod tables seed ctx source fn labels stack outer frames
    sc d tail rt before name slot kind) : StructuredWasmFrame :=
  .label 0 s.ls.values (.globalGet (2 * slot + 1) :: .localSet s.dest :: (s.last ++ outer))

theorem enterMiss (s : CacheSite mod tables seed ctx source fn labels stack outer frames
    sc d tail rt before name slot kind)
    (call : GeneralLazyCall mod name d decl ty) (code : decl.value = .code body)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail),saved,rt⟩)
    (startAt : atTime (returnMachine cache trap wm env) start time = .inr before)
    (miss : rt.globals.lookup name = none)
    (flag : before.store.globals.globals[2 * slot]? = some (.i32 0)) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 2) =
        .inr ⟨.code {env := [],result := some ty} body,
          .cache name :: .bind sc d.fvarId ty tail :: saved,rt⟩ ∧
    atTime (returnMachine cache trap wm env) start (time + 2) =
      .inr ⟨before.store,.running s.ls (.call s.evalId :: s.continuation),s.guardLabel :: frames⟩ :=
  ⟨call.missStart code sourceAt miss,
   cacheMiss_enterEvaluator (isAtomic := hostedAtomic)
    (fun b => b.host.runtime.trace) (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
    wm env (fun _ => rfl) (slot := slot) (rest := .localSet s.dest :: (s.last ++ outer))
    (cacheSetId := s.setId) (evaluatorId := s.evalId) flag (s.atGuard startAt) rfl⟩

/-- Finish publication from the post-evaluation store. Both physical
cells must still exist. Their old contents are immaterial. -/
theorem publishResult (s : CacheSite mod tables seed ctx source fn labels stack outer frames
    sc d tail rt before name slot kind)
    {oldValue oldFlag : Wasm.Value}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (operation : cacheSetStep name kind store [physicalOfLane c.toLaneValue] =
        .Return [physicalOfLane c.toLaneValue] stOut)
    (read : stOut.host.runtime.globals.read name kind = .ok c.toLaneValue)
    (ready : stOut.host.failure? = none)
    (globals : stOut.globals = store.globals)
    (valueCell : store.globals.globals[2 * slot + 1]? = some oldValue)
    (flagCell : store.globals.globals[2 * slot]? = some oldFlag)
    (returned : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store,.running {s.ls with values := physicalOfLane c.toLaneValue :: s.ls.values}
        s.continuation,s.guardLabel :: frames⟩) :
    let out := writeWasmGlobal (writeWasmGlobal stOut (2 * slot + 1)
      (physicalOfLane c.toLaneValue)) (2 * slot) (.i32 1)
    PublishedSlot out name slot kind c ∧
    atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 6) =
      .inr ⟨out,.running {s.ls with values := physicalOfLane c.toLaneValue :: s.ls.values}
        (.localSet s.dest :: (s.last ++ outer)),frames⟩ := by
  refine ⟨⟨?_,?_,read,ready⟩,?_⟩
  · apply writeWasmGlobal_get_self (old := oldFlag)
    rw [writeWasmGlobal_get_ne (by omega),globals]
    exact flagCell
  · rw [writeWasmGlobal_get_ne (by omega)]
    apply writeWasmGlobal_get_self (old := oldValue)
    rw [globals]
    exact valueCell
  · exact cacheMiss_publishAfterEvaluator (isAtomic := hostedAtomic)
      (fun b => b.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) adapted resolved (fun _ => rfl) (fun _ => rfl)
      rfl (slot := slot) (locals := s.ls) (rest := .localSet s.dest :: (s.last ++ outer))
      s.setAt rfl operation valueCell flagCell returned

end CacheSite
end FirTalos.HostedSteps

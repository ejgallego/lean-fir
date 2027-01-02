module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedMemRel
public import FirTalos.HostedStoreCalls
import all FirTalos.HostedGeneralLiteral
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedInline

/-!
# Allocating steps with one statement for the hosts with and without reuse
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedReuse
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open private persistentPreserved_payload_literal from FirTalos.HostedGeneralLiteral
open private persistentPreserved_alloc from FirTalos.HostedBalancedRC
open FirTalos.HostedSteps (PersistentPreserved)
open private no_fields from FirTalos.HostedInline

variable {guard : CallGuard} {reuse : FirTalos.Concrete.Hosting} {tables : ClosureTables} {m : AddrMap} {store : Wasm.Store Host}

/-! ## Steps that allocate -/

section Allocate
variable {spell : Name → String} {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {wFrames : List StructuredWasmFrame} {initial : StructuredWasmState Host} {ls : Wasm.Locals}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {sc : Spec.Scope .bits32} {program outer : Wasm.Program} {time : Nat}
  {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
  {tDecl : ImpureType} {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
  {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}

/-- The two ends of `let d := …` when the value is a new object. `P` keeps what the case knows about the value. -/
def LetEnds (reuse : FirTalos.Concrete.Hosting) (tables : ClosureTables) (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts)
    (fn : Fir.Wasm.Function) (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (initial : StructuredWasmState Host) (store : Wasm.Store Host) (ls : Wasm.Locals) (outer : Wasm.Program)
    (wFrames : List StructuredWasmFrame) (am : AddrMap) (d : LCNF.LetDecl .impure) (tail : Spec.Code)
    (sFrames : List (Spec.Frame .bits32)) (sc : Spec.Scope .bits32) (rt : Spec.Runtime .bits32)
    (next : Spec.State .bits32) (P : Spec.Value .bits32 → Prop) (finish : Nat) : Prop :=
  (∃ v out mem am',
      next = { rt := { rt with heap := next.rt.heap },
               control := .code (Spec.boundScope sc d.fvarId v) tail, frames := sFrames } ∧
      (∃ obj, v = .object obj) ∧ P v ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      am.Extends am' ∧ MemRel reuse tables next.rt.heap mem am' ∧
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
        mem.heapCursor ≤ heapBase + heapBytes next.rt.heap + reserve) ∧
      Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial finish =
        .inr ⟨replaceHeap store mem, .running out outer, wFrames⟩) ∨
  (∃ (failAt : Nat) (witness : ExhaustionWitness)
      (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env initial failAt),
    (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes rt.heap + reserve →
      ¬ (heapBase + heapBytes next.rt.heap + reserve ≤ wordModulus)) ∧
    witness.stepIndex = failAt ∧
    classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
      .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
    (∃ s, atTime (returnMachine cache trap target.wasmModule hosts.env) initial failAt = .inr s) ∧
    atTime (returnMachine cache trap target.wasmModule hosts.env) initial (failAt + 1) =
      .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness))

private theorem Allocated.ends {v : Spec.Value .bits32} {P : Spec.Value .bits32 → Prop} {finish : Nat}
    (state : next = ⟨.code (Spec.boundScope sc d.fvarId v) tail, sFrames, { rt with heap := next.rt.heap }⟩)
    (object : ∃ obj, v = .object obj) (known : P v) (persistent : PersistentPreserved rt.heap next.rt.heap)
    (ends : Allocated tables target hosts fn cache trap initial store ls outer wFrames m rt.heap next.rt.heap
      (Spec.boundScope sc d.fvarId v) finish) :
    LetEnds (.lists guard) tables target hosts fn cache trap initial store ls outer wFrames m d tail sFrames sc rt next P finish := by
  rcases ends with ⟨out, heap, blocks, am', ext, rel, room, image, values, at_⟩ | failed
  · exact .inl ⟨v, out, { heap with released := blocks }, am', state, object, known, persistent, ext, rel.toMem, room,
      image, values, at_⟩
  · exact .inr failed

theorem literal_ends {lit : LCNF.LitValue} {p : Payload} (runtime : RuntimeLiteral lit p)
    (literal : d.value = .lit lit) (type : ImpureType.ofExpr? d.type = some tDecl)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage m sc (fun _ => True) fn ls) (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (rel : MemRel reuse tables rt.heap store.host.runtime.heap m)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    LetEnds reuse tables target hosts fn cache trap initial store ls outer wFrames m d tail sFrames sc rt next
      (fun v => v.matchesType tDecl = true) (time + 2) := by
  cases reuse
  · exact
      literal_step_exec_frames runtime literal type step compiled emitted image adapted resolved rel.heap targetAt
  · obtain ⟨v, state, payload, object, matched, ends⟩ :=
      literal_allocated runtime literal type step compiled emitted image adapted resolved rel.toStore targetAt
    exact ends.ends state object matched (persistentPreserved_payload_literal runtime payload)

theorem box_ends {type : Expr} {y : FVarId} (boxed : d.value = .box type y)
    (typed : ImpureType.ofExpr? d.type = some tDecl) (kept : tDecl ≠ .erased ∧ tDecl ≠ .void)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage m sc (fun _ => True) fn ls) (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (rel : MemRel reuse tables rt.heap store.host.runtime.heap m)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    LetEnds reuse tables target hosts fn cache trap initial store ls outer wFrames m d tail sFrames sc rt next
      (fun v => v.matchesType tDecl = true) (time + 3) := by
  cases reuse
  · exact
      box_step_exec_frames boxed typed kept step compiled emitted image adapted resolved rel.heap targetAt
  · obtain ⟨v, scalar, state, payload, object, matched, ends⟩ :=
      box_allocated boxed typed kept step compiled emitted image adapted resolved rel.toStore targetAt
    exact ends.ends state object matched (persistentPreserved_payload_box payload)

theorem ctor_ends {entry : Name} {input : SourceInput} {n : Nat} {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩)
    (ctor : d.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage m sc (fun _ => True) fn ls) (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (rel : MemRel reuse tables rt.heap store.host.runtime.heap m)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    LetEnds reuse tables target hosts fn cache trap initial store ls outer wFrames m d tail sFrames sc rt next
      (fun _ => True) (time + (raw.size + 2)) := by
  cases reuse
  · simpa only [LetEnds, MemRel, Hosting.reuses, true_and] using
      refCtor_step_exec_frames_budget accepted admissible entryArgs owned reached ctor ref step compiled emitted image
        adapted resolved rel.heap targetAt
  · obtain ⟨xs, state, ends⟩ := ctor_allocated accepted admissible entryArgs owned reached ctor ref step compiled
      emitted image adapted resolved rel.toStore targetAt
    have heap : next.rt.heap = (Spec.alloc rt.heap (.ctor (newCtor info xs))).1 := by rw [state]
    rw [← heap] at ends
    exact ends.ends (by rw [heap]; exact state) ⟨_, rfl⟩ trivial (heap ▸ persistentPreserved_alloc)

/-- A constructor without an object is a tagged word. The heap stays as it is. -/
theorem _root_.Fir.Compiler.Primitives.MemRel.enum {h : Spec.Heap .bits32} {info : LCNF.CtorInfo} (rel : MemRel reuse tables h store.host.runtime.heap m)
    (tag : info.isRef = false) (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload) (kind : AbiKind) :
    ∃ f, FirTalos.Concrete.hostFnIn? reuse (.allocCtor info #[] kind) = some f ∧
      f.invoke store [] = .Return [physicalOfLane (ConcreteValue.word32
        (Word32.encodeImmediate info.cidx bound)).toLaneValue] (clearFailure store) := by
  cases reuse
  · exact ⟨_, rfl, enum_call tag bound store kind⟩
  · obtain ⟨f, selected, run⟩ := ctor_host (info := info) (kinds := #[]) kind (fields := []) rfl rel.toStore
    refine ⟨f, selected, ?_⟩
    obtain ⟨size, usize, ssize⟩ := no_fields tag
    change info.cidx ≤ maxImmediatePayload at bound
    have fits : Spec.layoutFits .bits32 .leanC info := by simp [Spec.layoutFits, tag, bound]
    have u32 : info.cidx < UInt32.size := Nat.lt_of_le_of_lt bound (by decide)
    have u64 : info.cidx < UInt64.size := Nat.lt_of_le_of_lt bound (by decide)
    refine run.trans (tagged_step rel.toStore fun s => ?_)
    simp [allocateConstructor, size, usize, ssize, fits, uint32Field, u32, UInt32.toNat_ofNat_of_lt' u32,
      UInt64.toNat_ofNat_of_lt' u64, encodeTagged, bound, bind, Except.bind]

end Allocate
end FirTalos.HostedReuse

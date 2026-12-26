import Batteries.Tactic.OpenPrivate
import Fir.Compiler.HeapClosureCall
import FirTalos.HostedReturn

/-!
# Capture loads in a hosted closure branch

The matcher has already consumed the closure. The projection instructions
use the saved application even if the header is no longer live. The stack
contains the capture words in reverse order below the new arguments.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program from FirTalos.HostedContinuation

variable {m : AddrMap} {ks params : Array AbiKind} {xs : Array (Spec.Value .bits32)}
  {lanes : Array LaneValue} {a : Word32} {arity : Nat} {decl : Spec.Decl}
  {x : FVarId} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {source : Fir.Wasm.Module} {spell : Name → String} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {ls : Wasm.Locals} {store : Wasm.Store Host}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {start : StructuredWasmState Host} {time index : Nat} {frames : List StructuredWasmFrame}
  {program rest : Wasm.Program}

/-- The stored capture descriptor must refine the kind used by the generated
projection. A represented parameter always uses a load and an import. -/
def ProjectionKinds (ks params : Array AbiKind) : Prop :=
  ∀ (i : Nat) (k : AbiKind), ks[i]? = some k → ∃ p : AbiKind, params[i]? = some p ∧ p ≠ .erased ∧
    k.refines (closureProjectionKind p) = true

theorem ProjectionKinds.kept (fit : ProjectionKinds ks params) {i : Nat} {k : AbiKind} (atKind : ks[i]? = some k) :
    k ≠ .erased := by
  rintro rfl
  obtain ⟨p, _, kept, refines⟩ := fit i _ atKind
  cases p <;> first | exact kept rfl | cases refines

theorem captureWords (caps : Captures m ks xs lanes) (kept : ∀ (i : Nat) k, ks[i]? = some k → k ≠ .erased) :
    ∃ fields : List Word32, lanes = (fields.map LaneValue.word32).toArray ∧
      TraceRel (SpecValueRel m) (fields.map ConcreteValue.word32).toArray xs := by
  let read : LaneValue → Word32 := fun v => match v with
    | .word32 w => w
    | _ => .zero
  let fields := lanes.toList.map read
  have point : ∀ i (hi : i < lanes.size) (hx : i < xs.size),
      lanes[i] = .word32 (read lanes[i]) ∧
      SpecValueRel m (.word32 (read lanes[i])) xs[i] := by
    intro i hi hx
    obtain ⟨_, w, atLane, rel⟩ := caps.slot i _ _
      (Array.getElem?_eq_getElem (by rw [caps.count]; exact hx))
      (Array.getElem?_eq_getElem hx)
    rw [Array.getElem?_eq_getElem hi] at atLane
    rw [Option.some.inj atLane]
    exact ⟨rfl, (rel.kept (kept i _ (Array.getElem?_eq_getElem (by rw [caps.count]; exact hx)))).toValueRel⟩
  refine ⟨fields, Array.ext (by simp [fields]) ?_, by simp [fields, caps.size], ?_⟩
  · intro i hi _
    simpa [fields] using (point i hi (caps.size ▸ hi)).1
  · intro i _ hx
    simpa [fields] using (point i (by rw [caps.size]; exact hx) hx).2

/-- Each projection that a branch emits is justified: it reads the application in progress at its own object, and
the source holds the captures. No live closure is needed, but a projection must be pending and the block must still
have the captures. -/
theorem projection_fine {tables : ClosureTables} {h : Spec.Heap .bits32} {i : Nat} {p : AbiKind}
    (caps : Captures m ks xs lanes) (fit : ProjectionKinds ks params)
    (snap : store.host.closureApplication? = some ⟨a, decl.name, arity, ks, lanes⟩)
    (pending : store.host.closureRemaining ≠ 0)
    (ready : ClosureApplication.Ready ⟨a, decl.name, arity, ks, lanes⟩ store.host.runtime.heap store.host.runtime.heap.released)
    (inside : i < xs.size) (atParam : params[i]? = some p) :
    Fine tables h m store [objectArg a]
      (.closureProj decl.name arity xs.size i (closureProjectionKind p)) := by
  obtain ⟨fields, lanesEq, related⟩ := captureWords caps fun _ _ => fit.kept
  have count : fields.length = xs.size := by simpa using related.1
  have inside' : i < fields.length := by rwa [count]
  have hk := Array.getElem?_eq_getElem (xs := ks) (i := i) (by rwa [caps.count])
  obtain ⟨q, atParam', _, compatible⟩ := fit i _ hk
  cases Option.some.inj (atParam.symm.trans atParam')
  refine ⟨_, xs, .word32 fields[i], snap, rfl, caps, pending, ready, ?_⟩
  have eq : (a == a) = true := by change (a.value == a.value) = true; simp
  have lane : lanes[i]? = some (.word32 fields[i]) := by simp [lanesEq, inside']
  simp [ClosureApplication.project, caps.size, inside, eq, hk, compatible]
  rw [(Array.getElem?_eq_some_iff.mp lane).2]
  rfl

private theorem projection_run {i : Nat} {kind : AbiKind} {w : Word32}
    (snap : store.host.closureApplication? = some ⟨a, decl.name, arity, ks, lanes⟩)
    (clean : store.host.failure? = none)
    (lookup : findFVar? (fn.params.toList ++ fn.locals.toList) x = some index)
    (load : ls.get index = some (.i32 (UInt32.ofNat a.value)))
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (proj : ClosureApplication.project ⟨a, decl.name, arity, ks, lanes⟩
      a decl.name arity xs.size i kind = .ok (.word32 w))
    (emit : instructions source fn labels [.localGet x,
      .call (.runtime (.closureProj decl.name arity xs.size i kind))] = .ok program)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running ls (program ++ rest), frames⟩) :
    atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 2) =
      .inr ⟨store, .running {ls with values := .i32 (UInt32.ofNat w.value) :: ls.values}
        rest, frames⟩ := by
  let op := RuntimeOp.closureProj decl.name arity xs.size i kind
  obtain ⟨callId, called, rfl⟩ : ∃ id, callIndex? source (.runtime op) = some id ∧
      program = [.localGet index, .call id] := by
    simp only [instructions, instruction, lookup, bind, Except.bind, pure, Except.pure] at emit
    cases h : callIndex? source (.runtime op) with
    | none => simp [op] at h; simp [h, throw] at emit
    | some id =>
      refine ⟨id, rfl, ?_⟩
      simp [op] at h
      simp [h] at emit
      exact emit.symm
  have clear : clearFailure store = store := by
    unfold clearFailure
    rw [← clean]
  have invoke : (closureProjFn decl.name arity xs.size i kind).invoke store
      [.i32 (UInt32.ofNat a.value)] = .Return [.i32 (UInt32.ofNat w.value)] store := by
    simp only [closureProjFn, closureProjStep, clear, snap, Word32.ofUInt32_ofNat_value, proj]
    rfl
  have call := (return_step hostedAtomic (fun s => s.host.runtime.trace)
    (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
    adapted resolved called rfl rfl rfl invoke ls ls.values rest frames).2 (time + 1)
  have get : Wasm.execOne 1 target.wasmModule store ls (.localGet index) hosts.env =
      .Fallthrough store {ls with values := .i32 (UInt32.ofNat a.value) :: ls.values} := by
    simp only [Wasm.execOne.eq_def, load]
  rw [atTime_succ, atTime_succ, reached]
  simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal,
    hostedAtomic, ↓reduceIte, get]
  exact call

/-- Every fixed field is loaded from the same snapshot. A prefix induction
keeps the original stack below the values for the already projected slots. -/
theorem projectClosureFields
    (caps : Captures m ks xs lanes) (fit : ProjectionKinds ks params)
    (snap : store.host.closureApplication? = some ⟨a, decl.name, arity, ks, lanes⟩)
    (clean : store.host.failure? = none)
    (lookup : findFVar? (fn.params.toList ++ fn.locals.toList) x = some index)
    (load : ls.get index = some (.i32 (UInt32.ofNat a.value)))
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (emit : instructions source fn labels
      (compileFixedClosureFields x decl arity xs.size params) = .ok program)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running ls (program ++ rest), frames⟩) :
    ∃ fields : List Word32, lanes = (fields.map LaneValue.word32).toArray ∧
      TraceRel (SpecValueRel m) (fields.map ConcreteValue.word32).toArray xs ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 2 * xs.size) =
        .inr ⟨store, .running {ls with values := (fieldValues fields).reverse ++ ls.values}
          rest, frames⟩ := by
  obtain ⟨fields, lanesEq, related⟩ := captureWords caps fun _ _ => fit.kept
  have count : fields.length = xs.size := by simpa using related.1
  have run : ∀ n, n ≤ xs.size → ∀ (code tail : Wasm.Program),
      instructions source fn labels ((List.range n).flatMap
        (compileFixedClosureField x decl arity xs.size params)) = .ok code →
      atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
        .inr ⟨store, .running ls (code ++ tail), frames⟩ →
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 2 * n) =
        .inr ⟨store, .running {ls with
          values := (fieldValues (fields.take n)).reverse ++ ls.values} tail, frames⟩ := by
    intro n
    induction n with
    | zero =>
      intro _ code tail compiled atStart
      simp [instructions, pure, Except.pure] at compiled
      subst code
      simpa [fieldValues] using atStart
    | succ n ih =>
      intro le code tail compiled atStart
      have hn : n < xs.size := le
      have hn' : n < fields.length := by rwa [count]
      have hk := Array.getElem?_eq_getElem (xs := ks) (i := n) (by rwa [caps.count])
      obtain ⟨p, atParam, ne, compatible⟩ := fit n _ hk
      have shape : compileFixedClosureField x decl arity xs.size params n =
          [.localGet x, .call (.runtime
            (.closureProj decl.name arity xs.size n (closureProjectionKind p)))] := by
        simp only [compileFixedClosureField, atParam]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, shape] at compiled
      obtain ⟨before, pair, prefixOk, pairOk, rfl⟩ := split_program compiled
      rw [List.append_assoc] at atStart
      have atPair := ih (Nat.le_of_lt hn) before (pair ++ tail) prefixOk atStart
      have projected : ClosureApplication.project ⟨a, decl.name, arity, ks, lanes⟩
          a decl.name arity xs.size n (closureProjectionKind p) = .ok (.word32 fields[n]) := by
        have eq : (a == a) = true := by change (a.value == a.value) = true; simp
        have lane : lanes[n]? = some (.word32 fields[n]) := by simp [lanesEq, hn']
        simp [ClosureApplication.project, caps.size, hn, eq, hk, compatible]
        rw [(Array.getElem?_eq_some_iff.mp lane).2]
        rfl
      have done := projection_run snap clean lookup (ls := {ls with
          values := (fieldValues (fields.take n)).reverse ++ ls.values})
        load adapted resolved projected pairOk atPair
      rw [List.take_succ_eq_append_getElem hn', Nat.mul_succ, ← Nat.add_assoc]
      simp only [fieldValues, List.map_append, List.map_cons, List.map_nil,
        List.reverse_append, List.reverse_singleton, List.cons_append,
        List.nil_append]
      exact done
  refine ⟨fields, lanesEq, related, ?_⟩
  simpa only [List.take_of_length_le count.le] using
    run xs.size (le_refl _) program rest emit reached

end FirTalos.HostedSteps

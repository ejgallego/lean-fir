module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.ClosureReuseHeap
public import FirTalos.HostedClosureFields
public import FirTalos.HostedClosureRows
public import FirTalos.HostedClosureShapes
import all FirTalos.HostedContinuation

/-!
# The row of a closure application on both hosts

The host takes the captures at the test that matches. With reuse it keeps the
block of an exclusive closure until the last projection. `Pending` says what
holds in between: the host heap is related to the source heap after the
transfer, and the projections that the row emits are the ones the host expects.

- `match_call`: a test is a pure read, or it starts the application.
- `project_call`: a projection returns the word of its capture.
- `load_captures`: the row loads all captures. An erased parameter gets the word 0.
- `run_rows`: the chain of tests reaches the first row of the closure, or the code behind the rows.

The lemmas hold with and without reuse.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open FirTalos.ClosureShapes (KindsFit projects)
open private split_program from FirTalos.HostedContinuation
open FirTalos.Concrete (representedKind)

variable {hosting : Hosting} {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap} {a : Word32}
  {store : Wasm.Store Host} {f g : Name} {arity n k cursor : Nat} {xs : Array (Spec.Value .bits32)}
  {l : Spec.Location} {c : Spec.HeapCell .bits32} {ks params : Array AbiKind} {lanes : Array LaneValue}
  {app : ClosureApplication} {heap : MemoryState}

/-- The store with a new heap, the application in progress and the number of projections to come. -/
def inApplication (store : Wasm.Store Host) (heap : MemoryState) (app : ClosureApplication) (n : Nat) :
    Wasm.Store Host :=
  { replaceHeap store heap with host := { (replaceHeap store heap).host with
      closureApplication? := some app, closureRemaining := n } }

/-- The host heap when the row still emits `left` projections. `n` is the number in the host, which only
the host with reuse counts. After the last projection of that host the heap is the one of `delete`. -/
def Pending (hosting : Hosting) (tables : ClosureTables) (h : Spec.Heap .bits32) (m : AddrMap)
    (app : ClosureApplication) (cursor : Nat) (heap : MemoryState) (n left : Nat) : Prop :=
  heap.heapCursor = cursor ∧ MemRel hosting tables h heap m ∧
  match hosting with
  | .frontier => n = 0
  | .lists _ => n = left ∧ (left ≠ 0 → app.Ready heap heap.released ∧ ∃ old blocks,
      finishApplicationIn (heap, heap.released) app.object = .ok (old, blocks) ∧ old.heapCursor = cursor ∧
        MemRel true tables h { old with released := blocks } m)

/-- After the last projection nothing is pending. -/
theorem Pending.idle (p : Pending hosting tables h m app cursor heap n 0) : n = 0 := by
  obtain ⟨_, _, rest⟩ := p
  cases hosting with
  | frontier => exact rest
  | lists => exact rest.1

/-- The descriptor of a related closure is one that the module packs for its function. -/
theorem shape_of_view {s : MemoryState} {md : ClosureMetadata} (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    (shape : c.object = .closure f arity xs) (view : Decoded tables s m a c f arity xs md) :
    (f, md.captureKinds) ∈ tables.shapes := by
  cases val with
  | heap _ _ map heap =>
    obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
    obtain ⟨hdr, read, _, _, obj⟩ := rel.at_live atCell alive map
    simp only [ObjectRel, shape] at obj
    obtain ⟨kind, targetId, total, fixed, extent, ks, descriptor, packed, count, _⟩ := obj
    have head := view.header
    rw [read] at head
    have metadata := view.read
    unfold readClosureMetadata at metadata
    cases h₀ : readClosureHeader s a with
    | error => simp [h₀, bind, Except.bind] at metadata
    | ok hdr₀ =>
      have eq : hdr₀ = md.header := by
        have := readClosureHeader_of_metadata view.read
        exact Except.ok.inj (h₀.symm.trans this)
      subst eq
      cases head
      simp only [h₀, bind, Except.bind, targetId, descriptor, pure, Except.pure] at metadata
      repeat' split at metadata
      all_goals first
        | (cases metadata; done)
        | (cases metadata; exact packed)
        | (rw [← Except.ok.inj metadata]; exact packed)

/-- The descriptor of a closure that the host has taken. -/
theorem shape_of_take {s t : MemoryState} (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    (shape : c.object = .closure f arity xs) (lt : xs.size < arity)
    (take : takeClosureApplication s tables.dispatch tables.descriptors a = .ok (t, ⟨a, f, arity, ks, lanes⟩)) :
    (f, ks) ∈ tables.shapes := by
  obtain ⟨md, view⟩ := rel.read_closure val live shape lt
  have same : md.captureKinds = ks := by
    obtain ⟨old, read, _⟩ := view.snapshot
    simp only [takeClosureApplication, view.read, read, bind, Except.bind, pure, Except.pure] at take
    repeat' split at take
    all_goals first
      | (cases take; done)
      | (cases take; rfl)
      | (injection take with take; injection take with _ take; injection take with _ _ _ take; exact take)
  exact same ▸ shape_of_view rel val live shape view

/-- What a test does in a store, for every function, arity and number of captures. -/
def Tests (hosting : Hosting) (tables : ClosureTables) (h : Spec.Heap .bits32) (m : AddrMap) (store : Wasm.Store Host)
    (a : Word32) (f : Name) (arity : Nat) (xs : Array (Spec.Value .bits32)) : Prop :=
  ∀ (g : Name) (n k : Nat), ∃ fn, hostFnIn? hosting (.closureMatches g n k) = some fn ∧
    ((f == g && arity == n && xs.size == k) = false →
      fn.invoke store [objectArg a] = .Return [.i32 0] store) ∧
    ((f == g && arity == n && xs.size == k) = true → ∃ heap ks lanes left,
      fn.invoke store [objectArg a] = .Return [.i32 1] (inApplication store heap ⟨a, f, arity, ks, lanes⟩ left) ∧
      Pending hosting tables h m ⟨a, f, arity, ks, lanes⟩ store.host.runtime.heap.heapCursor heap left
        (projectedCaptures ks) ∧
      Captures m ks xs lanes ∧ (f, ks) ∈ tables.shapes)

/-- **A test of the closure.** A row for another function or another number of captures reads only. The
row of the closure takes the captures: the heap is then the source heap after the transfer. -/
theorem match_call {mod : Spec.Module} {rt : Spec.Runtime .bits32} {roots : Spec.Roots}
    (dispatch : store.host.closureDispatch = tables.dispatch)
    (descriptors : store.host.closureDescriptors = tables.descriptors)
    (ready : clearFailure store = store) (idle : store.host.closureRemaining = 0)
    (rel : MemRel hosting tables rt.heap store.host.runtime.heap m) (wf : Spec.HeapWF mod rt roots)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live rt.heap l = .ok c)
    (shape : c.object = .closure f arity xs) (lt : xs.size < arity) (transfer : Transferred rt.heap l c xs h')
    (accepts : hosting.Fits tables) : Tests hosting tables h' m store a f arity xs := by
  intro g n k
  obtain ⟨md, view⟩ := rel.heap.read_closure val live shape lt
  have read := view.matches g n k
  rw [← dispatch, ← descriptors] at read
  cases hosting with
  | frontier =>
    refine ⟨closureMatchesFn g n k, rfl, fun no => ?_, fun yes => ?_⟩
    · rw [no] at read
      simp only [closureMatchesFn, closureMatchesStep, ready, objectArg, Word32.ofUInt32_ofNat_value]
      rw [read]
      rfl
    · rw [yes] at read
      obtain ⟨t, ks, lanes, take, cursor, image, caps⟩ := rel.heap.take wf val live shape lt transfer
      refine ⟨t, ks, lanes, 0, ?_, ⟨cursor, image, rfl⟩, caps, shape_of_take rel.heap val live shape lt take⟩
      rw [← dispatch, ← descriptors] at take
      simp only [closureMatchesFn, closureMatchesStep, ready, objectArg, Word32.ofUInt32_ofNat_value]
      rw [read, take]
      simp only [inApplication, replaceHeap, clearFailure, idle]
      rfl
  | lists guard =>
    refine ⟨guard.wrap (.closureMatches g n k) { closureMatchesFn g n k with invoke := closureMatchesReuse g n k }, rfl,
      ?_⟩
    have open_ : (guard.wrap (.closureMatches g n k)
        { closureMatchesFn g n k with invoke := closureMatchesReuse g n k }).invoke store [objectArg a] =
        closureMatchesReuse g n k store [objectArg a] :=
      Hosting.wrap_closureMatches (hosting := .lists guard) rel dispatch descriptors val live shape
        (.inr ⟨idle, takeable_of_wf wf live shape lt transfer⟩) accepts
    rw [open_]
    refine ⟨fun no => ?_, fun yes => ?_⟩
    · rw [no] at read
      rw [closureMatchesReuse_mismatch read, ready]
    · rw [yes] at read
      obtain ⟨free, closed⟩ := captures_of_wf wf live shape
      obtain ⟨t, bs, ks, lanes, old, take, begun, cursor, image, blocks, caps, _, more⟩ :=
        rel.1.begin_application rel.2 free closed val live shape lt transfer
      have packed := shape_of_take rel.heap val live shape lt take
      rw [← dispatch, ← descriptors] at begun
      refine ⟨{ t with released := bs }, ks, lanes, _, closureMatchesReuse_match idle read begun,
        ⟨cursor, ⟨image.withReleased _, blocks.withReleased _⟩, rfl, fun some_ => ?_⟩, caps, packed⟩
      obtain ⟨rfl, held, bs', finish, oldCursor, image', blocks', _⟩ := more some_
      refine ⟨ready_released held _, { old with released := store.host.runtime.heap.released }, bs', ?_, ?_, ⟨(image'.withReleased _).withReleased _,
        (blocks'.withReleased _).withReleased _⟩⟩
      · dsimp only
        rw [finishApplicationIn_released, finish]
        rfl
      · exact oldCursor

theorem project_word (caps : Captures m ks xs lanes) (fit : KindsFit ks params) {i : Nat} {p : AbiKind}
    {v : Spec.Value .bits32} (atParam : params[i]? = some p) (atValue : xs[i]? = some v) (kept : p ≠ .erased) :
    ∃ w, ClosureApplication.project ⟨a, f, arity, ks, lanes⟩ a f arity xs.size i (closureProjectionKind p) =
      .ok (.word32 w) ∧ SpecValueRel m (.word32 w) v := by
  have inside := (Array.getElem?_eq_some_iff.mp atValue).1
  have atKind := Array.getElem?_eq_getElem (xs := ks) (i := i) (by rwa [caps.count])
  exact caps.project a f arity atKind atValue (fit.refines atKind atParam) fun e => kept ((fit.erased atKind atParam).mp e)

/-- **One projection.** It returns the word of its capture and there is one less to come. -/
theorem project_call {i left : Nat} {p : AbiKind} {v : Spec.Value .bits32}
    (caps : Captures m ks xs lanes) (fit : KindsFit ks params) (atParam : params[i]? = some p)
    (atValue : xs[i]? = some v) (kept : p ≠ .erased) (base : Wasm.Store Host)
    (pending : Pending hosting tables h m ⟨a, f, arity, ks, lanes⟩ cursor heap n (left + 1)) :
    ∃ fn w heap' n', hostFnIn? hosting (.closureProj f arity xs.size i (closureProjectionKind p)) = some fn ∧
      fn.invoke (inApplication base heap ⟨a, f, arity, ks, lanes⟩ n) [objectArg a] =
        .Return [objectArg w] (inApplication base heap' ⟨a, f, arity, ks, lanes⟩ n') ∧
      Pending hosting tables h m ⟨a, f, arity, ks, lanes⟩ cursor heap' n' left ∧ SpecValueRel m (.word32 w) v := by
  obtain ⟨w, read, related⟩ := project_word (a := a) (f := f) (arity := arity) caps fit atParam atValue kept
  have kindOk : hostFn? (.closureProj f arity xs.size i (closureProjectionKind p)) =
      some (closureProjFn f arity xs.size i (closureProjectionKind p)) := by
    have obj := (caps.slot i _ v (Array.getElem?_eq_getElem (by
      rw [caps.count]; exact (Array.getElem?_eq_some_iff.mp atValue).1)) atValue).1
    have fits := fit.refines (Array.getElem?_eq_getElem (by
      rw [caps.count]; exact (Array.getElem?_eq_some_iff.mp atValue).1)) atParam
    have shown : representedKind (closureProjectionKind p) = true := by
      cases p <;> rfl
    simp only [hostFn?, shown, ↓reduceIte]
  obtain ⟨at_, rel, more⟩ := pending
  cases hosting with
  | frontier =>
    cases more
    refine ⟨_, w, heap, 0, kindOk, ?_, ⟨at_, rel, rfl⟩, related⟩
    simp only [closureProjFn, closureProjStep, inApplication, replaceHeap, clearFailure, objectArg,
      Word32.ofUInt32_ofNat_value, read]
    rfl
  | lists guard =>
    obtain ⟨rfl, more⟩ := more
    obtain ⟨ready, old, blocks, finish, oldCursor, image⟩ := more (Nat.succ_ne_zero _)
    have open_ : (guard.wrap (.closureProj f arity xs.size i (closureProjectionKind p))
        { closureProjFn f arity xs.size i (closureProjectionKind p) with
          invoke := closureProjReuse f arity xs.size i (closureProjectionKind p) }).invoke
          (inApplication base heap ⟨a, f, arity, ks, lanes⟩ (left + 1)) [objectArg a] =
        closureProjReuse f arity xs.size i (closureProjectionKind p)
          (inApplication base heap ⟨a, f, arity, ks, lanes⟩ (left + 1)) [objectArg a] :=
      Hosting.wrap_closureProj (hosting := .lists guard) (app := ⟨a, f, arity, ks, lanes⟩)
        (store := inApplication base heap ⟨a, f, arity, ks, lanes⟩ (left + 1)) rel rfl caps
        (.inr ⟨Nat.succ_ne_zero _, ready⟩) read
    have found : hostFnIn? (.lists guard) (.closureProj f arity xs.size i (closureProjectionKind p)) =
        some (guard.wrap (.closureProj f arity xs.size i (closureProjectionKind p))
          { closureProjFn f arity xs.size i (closureProjectionKind p) with
            invoke := closureProjReuse f arity xs.size i (closureProjectionKind p) }) := by
      simp only [hostFnIn?, reusingFn?, kindOk]
      rfl
    cases left with
    | zero =>
      refine ⟨_, w, { old with released := blocks }, 0, found, ?_, ⟨oldCursor, image, rfl, fun e => (e rfl).elim⟩, related⟩
      rw [open_]
      exact closureProjReuse_last (store := inApplication base heap ⟨a, f, arity, ks, lanes⟩ 1)
        (heap := old) (blocks := blocks) rfl rfl read finish
    | succ left =>
      refine ⟨_, w, heap, left + 1, found, ?_, ⟨at_, rel, rfl, fun _ => ⟨ready, old, blocks, finish, oldCursor, image⟩⟩,
        related⟩
      rw [open_]
      exact closureProjReuse_more (store := inApplication base heap ⟨a, f, arity, ks, lanes⟩ (left + 2)) rfl rfl read

theorem projects_eq (fit : KindsFit ks params) {i : Nat} {k : AbiKind} (atKind : ks[i]? = some k) :
    projects params i = !(k == .erased) := by
  obtain ⟨p, atParam, _⟩ := fit i k atKind
  have same := fit.erased atKind atParam
  unfold projects
  rw [atParam]
  by_cases e : k = .erased
  · rw [same.mp e, e]; rfl
  · have ne : p ≠ .erased := fun x => e (same.mpr x)
    have : (k == .erased) = false := by simpa using e
    rw [this]
    cases p <;> first | rfl | exact (ne rfl).elim

/-- The row emits the projections that the host with reuse expects. -/
theorem projects_count (fit : KindsFit ks params) :
    (List.range ks.size).countP (projects params) = projectedCaptures ks := by
  have fold : ∀ (l : List AbiKind) (z : Nat),
      l.foldl (fun count kind => if kind == .erased then count else count + 1) z =
        z + l.countP (fun k => !(k == .erased)) := by
    intro l
    induction l with
    | nil => intro z; rfl
    | cons k l ih =>
      intro z
      rw [List.foldl_cons, ih, List.countP_cons]
      cases k == .erased <;> simp <;> omega
  have count : ∀ (l : List AbiKind), (∀ (i : Nat) k, l[i]? = some k → projects params i = !(k == .erased)) →
      (List.range l.length).countP (projects params) = l.countP (fun k => !(k == .erased)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton l k ih =>
      intro each
      have last := each l.length k (by simp)
      have before := ih fun i k' at_ => each i k' (by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_)
      rw [List.length_append, List.length_singleton, List.range_succ, List.countP_append, List.countP_append, before]
      simp only [List.countP_cons, List.countP_nil, last]
  unfold projectedCaptures
  rw [← Array.foldl_toList, fold, Nat.zero_add]
  have := count ks.toList fun i k at_ => projects_eq fit (by simpa using at_)
  simpa using this

variable {decl : Spec.Decl} {x : FVarId} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {source : Fir.Wasm.Module} {spell : Name → String} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {start : StructuredWasmState Host} {index : Nat}
  {frames : List StructuredWasmFrame}

/-- What the row loads for a capture: the word 0 at an erased parameter, and else the word of the value. -/
def LoadedCapture (m : AddrMap) (params : Array AbiKind) (i : Nat) (w : Word32) (v : Spec.Value .bits32) : Prop :=
  if projects params i then SpecValueRel m (.word32 w) v else w = .zero

private theorem execOne_get {module : Wasm.Module} {env : Wasm.HostEnv Host} {ls : Wasm.Locals} {v : Wasm.Value}
    (load : ls.get index = some v) : Wasm.execOne 1 module store ls (.localGet index) env =
      .Fallthrough store { ls with values := v :: ls.values } := by
  simp only [Wasm.execOne.eq_def, load]

/-- **The row loads the captures** `L`, in this order. -/
theorem load_captures {base : Wasm.Store Host} (caps : Captures m ks xs lanes) (fit : KindsFit ks params)
    (lookup : findFVar? (fn.params.toList ++ fn.locals.toList) x = some index)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn hosting source = .ok hosts) :
    ∀ (L : List Nat) (_ : ∀ i ∈ L, i < xs.size) (ls : Wasm.Locals) (heap : MemoryState) (n time : Nat)
      (program rest : Wasm.Program) (_ : ls.get index = some (objectArg a))
      (_ : Pending hosting tables h m ⟨a, decl.name, arity, ks, lanes⟩ cursor heap n (L.countP (projects params)))
      (_ : instructions source fn labels (L.flatMap (compileFixedClosureField x decl arity xs.size params)) =
        .ok program)
      (_ : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
        .inr ⟨inApplication base heap ⟨a, decl.name, arity, ks, lanes⟩ n, .running ls (program ++ rest), frames⟩),
      ∃ (heap' : MemoryState) (n' time' : Nat) (words : List Word32),
        Pending hosting tables h m ⟨a, decl.name, arity, ks, lanes⟩ cursor heap' n' 0 ∧ time ≤ time' ∧
        List.Forall₂ (fun i w => ∀ v, xs[i]? = some v → LoadedCapture m params i w v) L words ∧
        atTime (returnMachine cache trap target.wasmModule hosts.env) start time' =
          .inr ⟨inApplication base heap' ⟨a, decl.name, arity, ks, lanes⟩ n',
            .running { ls with values := (words.map objectArg).reverse ++ ls.values } rest, frames⟩ := by
  intro L
  induction L with
  | nil =>
    intro _ ls heap n time program rest _ pending emit reached
    simp only [List.flatMap_nil, instructions, pure, Except.pure, Except.ok.injEq] at emit
    subst program
    exact ⟨heap, n, time, [], pending, Nat.le_refl _, .nil, by simpa using reached⟩
  | cons i L ih =>
    intro inside ls heap n time program rest load pending emit reached
    have lt := inside i (by simp)
    have atValue := Array.getElem?_eq_getElem lt
    have atKind := Array.getElem?_eq_getElem (xs := ks) (i := i) (by rwa [caps.count])
    obtain ⟨p, atParam, _⟩ := fit i _ atKind
    rw [List.flatMap_cons] at emit
    obtain ⟨first, later, firstOk, laterOk, rfl⟩ := split_program emit
    rw [List.append_assoc] at reached
    by_cases er : p = .erased
    · subst er
      have no : projects params i = false := by unfold projects; rw [atParam]
      have code : compileFixedClosureField x decl arity xs.size params i = [.i32Const .erased 0] := by
        simp only [compileFixedClosureField, atParam]
      rw [code] at firstOk
      simp only [instructions, instruction, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at firstOk
      subst first
      have next : atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 1) =
          .inr ⟨inApplication base heap ⟨a, decl.name, arity, ks, lanes⟩ n,
            .running { ls with values := objectArg .zero :: ls.values } (later ++ rest), frames⟩ := by
        rw [atTime_succ, reached]
        simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
          Wasm.execOne.eq_def]
        rfl
      obtain ⟨heap', n', time', words, done, le, related, end_⟩ :=
        ih (fun j mem => inside j (by simp [mem])) { ls with values := objectArg .zero :: ls.values } heap n
          (time + 1) later rest load (by simpa [List.countP_cons, no] using pending) laterOk next
      refine ⟨heap', n', time', .zero :: words, done, by omega, .cons (fun v _ => ?_) related, ?_⟩
      · simp [LoadedCapture, no]
      · simpa using end_
    · have yes : projects params i = true := by
        unfold projects; rw [atParam]; cases p <;> first | rfl | exact (er rfl).elim
      have code : compileFixedClosureField x decl arity xs.size params i =
          [.localGet x, .call (.runtime (.closureProj decl.name arity xs.size i (closureProjectionKind p)))] := by
        simp only [compileFixedClosureField, atParam]
      rw [code] at firstOk
      obtain ⟨id, called, rfl⟩ : ∃ id, callIndex? source (.runtime
          (.closureProj decl.name arity xs.size i (closureProjectionKind p))) = some id ∧
          first = [.localGet index, .call id] := by
        simp only [instructions, instruction, lookup, bind, Except.bind, pure, Except.pure] at firstOk
        cases found : callIndex? source (.runtime (.closureProj decl.name arity xs.size i (closureProjectionKind p))) with
        | none => simp [found, throw, throwThe, MonadExceptOf.throw] at firstOk
        | some id => simp [found] at firstOk; exact ⟨id, rfl, firstOk.symm⟩
      obtain ⟨hf, w, heap₁, n₁, selected, invoke, pending₁, related₁⟩ :=
        project_call caps fit atParam atValue er base
          (by simpa [List.countP_cons, yes] using pending)
      have call := (return_step hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
        (classifyHeapTrap (viewEvents fun e => e) trap) adapted resolved called selected rfl rfl invoke ls ls.values
        (later ++ rest) frames).2 (time + 1)
      have next : atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 2) =
          .inr ⟨inApplication base heap₁ ⟨a, decl.name, arity, ks, lanes⟩ n₁,
            .running { ls with values := objectArg w :: ls.values } (later ++ rest), frames⟩ := by
        rw [atTime_succ, atTime_succ, reached]
        simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal, hostedAtomic,
          ↓reduceIte, execOne_get load]
        exact call
      obtain ⟨heap', n', time', words, done, le, related, end_⟩ :=
        ih (fun j mem => inside j (by simp [mem])) { ls with values := objectArg w :: ls.values } heap₁ n₁
          (time + 2) later rest load pending₁ laterOk next
      refine ⟨heap', n', time', w :: words, done, by omega, .cons (fun v at_ => ?_) related, ?_⟩
      · cases Option.some.inj (atValue.symm.trans at_)
        simpa [LoadedCapture, yes] using related₁
      · simpa using end_

/-- **The tests of a site.** They reach the first row for the closure, below one label for each test, or no
row is for the closure and they reach the code behind the rows. -/
theorem run_rows (tests : Tests hosting tables h m store a f arity xs)
    (lookup : findFVar? (fn.params.toList ++ fn.locals.toList) x = some index)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn hosting source = .ok hosts)
    {ls : Wasm.Locals} (load : ls.get index = some (objectArg a)) (empty : ls.values = [])
    {last : List Instruction} :
    ∀ (rows : List (List Instruction × List Instruction)) (_ : ∀ r ∈ rows, ∃ g n k, r.1 = rowTest x g n k)
      (labels : LabelContext) (time : Nat) (program rest : Wasm.Program) (frames : List StructuredWasmFrame)
      (_ : instructions source fn labels (compileClosureCandidateChainFrom last rows) = .ok program)
      (_ : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
        .inr ⟨store, .running ls (program ++ rest), frames⟩),
      (∃ (depth : Nat) (row : List Instruction × List Instruction) (labels' : LabelContext) (body : Wasm.Program)
        (heap : MemoryState) (ks : Array AbiKind) (lanes : Array LaneValue) (left : Nat),
        row ∈ rows ∧ row.1 = rowTest x f arity xs.size ∧ instructions source fn labels' row.2 = .ok body ∧
        Pending hosting tables h m ⟨a, f, arity, ks, lanes⟩ store.host.runtime.heap.heapCursor heap left
          (projectedCaptures ks) ∧
        Captures m ks xs lanes ∧ (f, ks) ∈ tables.shapes ∧
        atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 3 * (depth + 1)) =
          .inr ⟨inApplication store heap ⟨a, f, arity, ks, lanes⟩ left, .running ls body,
            List.replicate depth (.label 0 [] []) ++ .label 0 [] rest :: frames⟩) ∨
      ((∀ r ∈ rows, r.1 ≠ rowTest x f arity xs.size) ∧ ∃ (labels' : LabelContext) (body : Wasm.Program),
        instructions source fn labels' last = .ok body ∧
        atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 3 * rows.length) =
          .inr (match rows.length with
            | 0 => ⟨store, .running ls (body ++ rest), frames⟩
            | depth + 1 => ⟨store, .running ls body,
              List.replicate depth (.label 0 [] []) ++ .label 0 [] rest :: frames⟩)) := by
  have bare : ∀ v : Wasm.Value, { ls with values := v :: ls.values } = { ls with values := [v] } := by
    intro v; rw [empty]
  have back : { ls with values := [] } = ls := by rw [← empty]
  intro rows
  induction rows with
  | nil =>
    intro _ labels time program rest frames emit reached
    exact .inr ⟨by simp, labels, program, emit, by simpa using reached⟩
  | cons r rows ih =>
    intro shaped labels time program rest frames emit reached
    obtain ⟨g, n, k, test⟩ := shaped r (by simp)
    have chain : compileClosureCandidateChainFrom last (r :: rows) =
        rowTest x g n k ++ [.ifElse r.2 (compileClosureCandidateChainFrom last rows)] := by
      simp only [compileClosureCandidateChainFrom, List.foldr_cons, test]
    rw [chain] at emit
    obtain ⟨id, thenCode, elseCode, called, thenOk, elseOk, rfl⟩ : ∃ id thenCode elseCode,
        callIndex? source (.runtime (.closureMatches g n k)) = some id ∧
        instructions source fn (none :: labels) r.2 = .ok thenCode ∧
        instructions source fn (none :: labels) (compileClosureCandidateChainFrom last rows) = .ok elseCode ∧
        program = [.localGet index, .call id, .iff 0 0 thenCode elseCode] := by
      simp only [rowTest, List.cons_append, List.nil_append, instructions, instruction, lookup, bind, Except.bind,
        pure, Except.pure] at emit
      cases found : callIndex? source (.runtime (.closureMatches g n k)) with
      | none => simp [found, throw, throwThe, MonadExceptOf.throw] at emit
      | some id =>
        cases yes : instructions source fn (none :: labels) r.2 with
        | error => simp [found, yes] at emit
        | ok thenCode =>
          cases no : instructions source fn (none :: labels) (compileClosureCandidateChainFrom last rows) with
          | error => simp [found, yes, no] at emit
          | ok elseCode =>
            simp [found, yes, no] at emit
            exact ⟨id, thenCode, elseCode, rfl, rfl, rfl, emit.symm⟩
    obtain ⟨hf, selected, miss, hit⟩ := tests g n k
    -- the test itself, for either result
    have run : ∀ (matched : UInt32) (out : Wasm.Store Host),
        hf.invoke store [objectArg a] = .Return [.i32 matched] out →
        atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 3) =
          .inr ⟨out, .running ls (if matched = 0 then elseCode else thenCode), .label 0 [] rest :: frames⟩ := by
      intro matched out invoke
      have call := (return_step hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
        (classifyHeapTrap (viewEvents fun e => e) trap) adapted resolved called selected rfl rfl invoke ls []
        (.iff 0 0 thenCode elseCode :: rest) frames).2 (time + 1)
      have second : atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 2) =
          .inr ⟨out, .running { ls with values := [.i32 matched] } (.iff 0 0 thenCode elseCode :: rest), frames⟩ := by
        rw [atTime_succ, atTime_succ, reached]
        simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal, hostedAtomic,
          ↓reduceIte, execOne_get load, bare]
        exact call
      rw [atTime_succ, second]
      by_cases zero : matched = 0
      · subst zero
        simp [returnMachine, targetStepWithTerminal, back]
      · simp [returnMachine, targetStepWithTerminal, zero, back]
    cases key : (f == g && arity == n && xs.size == k) with
    | true =>
      obtain ⟨heap, ks, lanes, left, invoke, pending, caps, packed⟩ := hit key
      simp only [Bool.and_eq_true, beq_iff_eq] at key
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := key
      exact .inl ⟨0, r, _, thenCode, heap, ks, lanes, left, by simp, test, thenOk, pending, caps, packed,
        by simpa using run 1 _ invoke⟩
    | false =>
      have next := run 0 store (miss key)
      have other : r.1 ≠ rowTest x f arity xs.size := by
        intro same
        rw [test] at same
        simp only [rowTest, List.cons.injEq, Instruction.call.injEq, CallTarget.runtime.injEq,
          RuntimeOp.closureMatches.injEq, true_and, and_true] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        simp at key
      simp only [↓reduceIte] at next
      rcases ih (fun r mem => shaped r (by simp [mem])) (none :: labels) (time + 3) elseCode [] (.label 0 [] rest :: frames)
          elseOk (by simpa using next) with
        ⟨depth, row, labels', body, heap, ks, lanes, left, mem, same, ok, pending, caps, packed, at_⟩ |
        ⟨none_, labels', body, ok, at_⟩
      · refine .inl ⟨depth + 1, row, labels', body, heap, ks, lanes, left, by simp [mem], same, ok, pending, caps, packed, ?_⟩
        rw [show time + 3 * (depth + 1 + 1) = time + 3 + 3 * (depth + 1) by omega, at_]
        simp [List.replicate_succ']
      · refine .inr ⟨fun r' mem => ?_, labels', body, ok, ?_⟩
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact other
          · exact none_ r' mem
        · rw [List.length_cons, show time + 3 * (rows.length + 1) = time + 3 + 3 * rows.length by omega, at_]
          cases rows.length with
          | zero => simp
          | succ depth => simp [List.replicate_succ']

end FirTalos.HostedSteps

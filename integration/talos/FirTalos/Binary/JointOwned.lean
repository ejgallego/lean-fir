import Fir.Compiler.OwnedHost
import Fir.Compiler.PrimitiveSignatures
import FirTalos.Binary.JointReleased
import FirTalos.Binary.ReleaseInstalled
import FirTalos.Binary.LinkerDrop

/-!
# Helpers that consume arguments

`callPrimitives` and `callHost` use the borrowing table on all its successful
calls. They also handle array constructors and calls that give up a share of
an argument.

- `HelperEntry.owning` moves an entry that only borrows to the extended table, without a new proof.
- `drops_of_release` relates the emitted release of a local variable to the release of the host.
- `operation_of_step` gives the law of one call from what the helper and the host do on typed arguments. It
  does not depend on the type of the result.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm (AbiKind)
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.ResidentAllocator (oomFrontierMark)
open Fir.Wasm.Emit.ResidentRelease
open FirTalos FirTalos.Concrete FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Binary FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge

/-! ## An entry that borrows -/

/-- **Every entry over `tablePrimitives` and `tableHostIn` is an entry over the extended table.** -/
def HelperEntry.owning (E : HelperEntry tablePrimitives tableHostIn)
    (declared : ∀ {m t}, E.covers m t → ∃ n, t = .declaration n) : HelperEntry callPrimitives callHost :=
  have lends {m : Spec.Module} {entry : Name} {tables : ClosureTables} {q : Spec.Request .bits32} {h : Spec.Heap .bits32}
      {s : MemoryState} {am : AddrMap} (w : Nat) (p : ProgramFacts m entry) (c : E.covers m (.declaration q.name))
      (wf : q.wellFormed m) (typed : q.typed h = true) (live : LiveArgs h q.args) (paid : SharesPaid h q)
      (mem : MemRel true tables h s am) :
      ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none ∧ allLent q.params q.args = true ∧
        callPrimitives.meaning q h w = .ok v h' w none := by
    obtain ⟨v, h', ok⟩ := E.served.total w p c wf typed live paid mem
    exact ⟨v, h', ok, callPrimitives_of_table ok⟩
  let M := E.move (host' := callHost) declared fun {_ _ _ _ args _} w p c ⟨q, _, _, eq, wf, typed, live, paid, mem, vals⟩ => by
    subst eq
    obtain ⟨_, _, ok, lent, _⟩ := lends w p c wf typed live paid mem
    exact callHost_lent _ w wf live mem.heap vals lent (callRoute_table ok).2
  { covers := M.covers
    owns := M.owns
    owned := M.owned
    make := M.make
    scratch := M.scratch
    reserved := M.reserved
    names := M.names
    ordinary := M.ordinary
    free := M.free
    falls := M.falls
    installed := M.installed
    operates := M.operates
    served := {
      total := fun w p c wf typed live paid mem =>
        let ⟨v, h', _, _, ok⟩ := lends w p c wf typed live paid mem
        ⟨v, h', ok⟩
      related := fun _ _ wf _ live _ mem vals ok => callHost_related _ wf live mem vals ok } }

/-! ## The release in the module and in the host -/

variable {V : Type} {m n : Wasm.Module} {env env' : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full cut : Store Unit → Prop} {ends : Store Host → Prop} {start g self release recycle : Nat}
  {tables : ClosureTables} {am : AddrMap}

/-- **The release of one object in the linked module and in the host.** -/
theorem drops_of_release (writing : Writing R ends start g) {descriptors : Array (Array Fir.Wasm.AbiKind)}
    (functions : Installed n self release recycle g (closureProgram self recycle descriptors.toList 0))
    (small : descriptors.size ≤ UInt32.size) (same : tables.descriptors = descriptors)
    {a : Store Host} {b : Store Unit} (rel : R a b) {h h' : Spec.Heap .bits32}
    (mem : MemRel true tables h a.host.runtime.heap am) {w : Word32} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    (val : SpecObjectRel am w (.object (.heap l))) (cell : h[l]? = some c) (alive : c.live = true)
    (leaf : isLeaf c.object = true) (step : Spec.release h (.object (.heap l)) = .ok h') :
    ∃ t b', releaseWords a.host.runtime.heap [w] = .ok t ∧ R (replaceHeap a t) b' ∧
      Drops n self b (UInt32.ofNat w.value) b' := by
  obtain ⟨checks, run⟩ := spec_release_decompose step
  have view₀ : StoreView start g (setHeap a a.host.runtime.heap a.host.runtime.heap.released) b :=
    ⟨(writing.store rel).memory, (writing.store rel).lists, (writing.store rel).frontier⟩
  obtain ⟨r', mem', ok, near, _, state, keeps, ran⟩ := release_linked (held := []) (tables := tables)
    (r := (a.host.runtime.heap, a.host.runtime.heap.released)) functions (by rw [same]; exact closureCode small)
    writing.base h.size (by simp) ⟨mem.1, mem.2, view₀⟩ val (Nat.le_trans mem.1.liveCount_le_fuel (Nat.le_succ _)) checks run
  have class_ : w.classify = .heap := by cases val with | heap _ _ _ heap => exact heap
  exact ⟨_, _, releaseWords_one mem.1 val cell alive leaf ok,
    writing.replace (s' := { r'.1 with released := r'.2 }) rel ⟨near.size, near.cursor, near.blocks, keeps⟩ state.view,
    .inr ⟨(heap_word class_).1, (heap_word class_).2, ran⟩⟩

/-! ## One call of a helper -/

/-- What the helper and the host do for one typed call. Either both return the same result in related stores, or the
helper has no room. In the second case an answer of the host must need more memory than the run may use. -/
def CallStep {V : Type} (n : Wasm.Module) (i g : Nat) (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (cut : Store Unit → Prop) (a : Store Host) (b : Store Unit) (vs tail : List Value) (reply : TargetReply) : Prop :=
  (∃ x t b', reply = .ok x t a.host.runtime.world none ∧ R (replaceHeap a t) b' ∧
    TerminatesWith {} n i b vs fun final out => final = b' ∧ out = physicalOfLane x.toLaneValue :: tail) ∨
  ((∃ N, ∀ fuel ≥ N, Wasm.run fuel n i b vs {} = .Trap (setFrontierStore b g oomFrontierMark) "unreachable") ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∀ x t w r, reply = .ok x t w r →
      ((t.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨ cut (setFrontierStore b g oomFrontierMark)) →
      cut (setFrontierStore b g oomFrontierMark))

theorem replaceHeap_self {a : Store Host} (clean : a.host.failure? = none) : replaceHeap a a.host.runtime.heap = a := by
  cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ host =>
  cases host with | mk _ _ _ _ fail =>
  simp only at clean
  subst clean
  rfl

theorem pages_pos_of_allocating {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    {a : Store Host} {b : Store Unit}
    (alloc : Allocating n R view full ends start g) (rel : R a b) :
    0 < b.mem.pages := by
  have hBase := alloc.startBase
  have hStartLe := alloc.startLe rel
  obtain ⟨t, hMem, hMirr⟩ := (alloc.store rel).memory
  have hSizeEq := hMem.size_eq
  have hCurLe : a.host.runtime.heap.heapCursor ≤ t.memory.size := by
    rw [← hMirr.cursor]; exact hMirr.frontier.cursorInBounds
  have hHb : heapBase = 1024 := rfl
  have hP : wasmPageBytes = 65536 := rfl
  rw [hHb] at hBase
  rw [hP] at hSizeEq
  omega

theorem lanes_not_runtime {idx : Nat} {ks : List AbiKind} {vs : List Wasm.Value} {err : HostFailure}
    (hD : decodePhysicalLanes idx ks vs = .error err) (t : ConcreteTrap) : err ≠ .runtime t := by
  induction ks generalizing idx vs err with
  | nil =>
    cases vs with
    | nil => simp [decodePhysicalLanes] at hD
    | cons => simp only [decodePhysicalLanes, Except.error.injEq] at hD; subst hD; intro h; cases h
  | cons k ks ih =>
    cases vs with
    | nil => simp only [decodePhysicalLanes, Except.error.injEq] at hD; subst hD; intro h; cases h
    | cons v vs =>
      simp only [decodePhysicalLanes, bind, Except.bind] at hD
      cases one : decodePhysicalLane k v with
      | error e =>
        rw [one] at hD
        cases e
        case laneMismatch => cases hD; intro h; cases h
        all_goals exfalso; unfold decodePhysicalLane at one; split at one <;> cases one
      | ok x =>
        rw [one] at hD
        cases more : decodePhysicalLanes (idx + 1) ks vs with
        | error e => rw [more] at hD; cases hD; exact ih more
        | ok y => rw [more] at hD; cases hD

/-- **The law of a call follows from `CallStep` on typed arguments**, in both modes and for every result type. -/
theorem operation_of_step {mod : Spec.Module} {host : TargetOracle}
    {l i : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {z : Shape} {imp : Wasm.ImportDecl} {fn : Wasm.Function} {o : ExternalOperation} {kind : AbiKind}
    (store : HelperStore (typedTarget mod tables host) n start g dispatch descriptors R view full ends)
    (mode : Mode n env env' g R cut ends)
    (closed : n.imports = []) (emitted : Emitted n) (found : n.funcs[i]? = some fn)
    (imported : m.imports[l]? = some imp) (one : imp.results.length = 1)
    (hostAt : env.funcs[l]? = some (externalFn o kind)) (ordinary : o.isPanicCore = false)
    (step : ∀ {a : Store Host} {b : Store Unit} {args : List Wasm.Value} {lanes : List LaneValue} {tail : List Wasm.Value},
      R a b → decodePhysicalLanes 0 o.signature.params.toList args = .ok lanes →
      TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap →
      CallStep n i g R view cut a b (args.reverse ++ tail) tail
        (host o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world)) :
    Operation m n env' R view cut ends z l [.call i] := by
  obtain ⟨hf', hostAt', returns, traps⟩ := mode.row hostAt
  refine operation_helper closed emitted found imported hostAt' ?_ ?_
  · intro a a' b args vs tail rel inv'
    obtain ⟨inv, bound⟩ := returns rel inv'
    unfold externalFn externalStep at inv; dsimp only at inv
    cases dec : decodePhysicalLanes 0 o.signature.params.toList args with
    | error _ => rw [dec] at inv; simp [trap] at inv
    | ok lanes =>
      rw [dec] at inv; dsimp only at inv
      cases called : a.host.externals.invoke (concreteExternalRequest o kind lanes.toArray) a.host.runtime with
      | error _ => rw [called] at inv; simp [trap] at inv
      | ok pair =>
        obtain ⟨rt', lane⟩ := pair
        rw [called] at inv; dsimp only at inv
        split at inv
        case isFalse => simp [trap] at inv
        simp only [Wasm.HostResult.Return.injEq] at inv
        obtain ⟨rfl, rfl⟩ := inv
        unfold ConcreteExternalImpl.invoke at called
        cases call : a.host.externals.call (concreteExternalRequest o kind lanes.toArray) a.host.runtime with
        | error _ => rw [call] at called; simp at called
        | ok resp =>
          rw [call] at called
          simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at called
          obtain ⟨rfl, rfl⟩ := called
          rw [store.pinned rel] at call
          simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true, ↓reduceIte,
            ExternalOracleReply] at call
          by_cases here : TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap
          case neg => simp only [typedTarget, here, ↓reduceIte] at call; cases call
          simp only [typedTarget, here, ↓reduceIte] at call
          rcases step (tail := tail) rel dec here with ⟨x, t, b', tgt, after, run⟩ | ⟨out, seen, room⟩
          · rw [tgt] at call
            cases call
            have silent := store.silent after (e := {
              name := o.name, paramKinds := o.signature.params, resultKind := kind, args := lanes.toArray,
              result := x.toLaneValue, heapBefore := a.host.runtime.heap, worldBefore := a.host.runtime.world,
              worldAfter := a.host.runtime.world, isPanicCore := false }) (by
                simp only [hostedServices, Bool.false_eq_true, ↓reduceIte, typedTarget, here, tgt])
            left
            obtain ⟨N, runs⟩ := run
            refine ⟨N, fun fuel le => ?_⟩
            obtain ⟨out, final, ran, rfl, rfl⟩ := runs fuel le
            refine ⟨_, _, ran, by simp [one], ?_⟩
            simpa [ordinary, ConcreteRuntimeState.applyExternalResponse, concreteExternalRequest,
              ConcreteExternalRequest.event, replaceRuntime, replaceHeap, clearFailure] using silent
          · right
            obtain ⟨N, runs⟩ := out
            refine ⟨N, _, _, runs N (Nat.le_refl _), ?_, seen⟩
            cases tgt : host o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world with
            | ok x t w r =>
              rw [tgt] at call
              cases call
              exact room x t w r tgt (by
                simpa [replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using bound)
            | _ => rw [tgt] at call; cases call
  · intro a a' b args tail msg rel inv' ended
    obtain ⟨inv, cut_⟩ := traps rel inv' ended
    have exhausted := store.exhausted a' ended
    unfold externalFn externalStep at inv; dsimp only at inv
    cases dec : decodePhysicalLanes 0 o.signature.params.toList args with
    | error err =>
      rw [dec] at inv; simp only [trap, Wasm.HostResult.Trap.injEq] at inv
      obtain ⟨rfl, _⟩ := inv
      rcases exhausted with ⟨_, bad⟩ | ⟨_, bad⟩ <;> exact (lanes_not_runtime dec _ (Option.some.inj bad)).elim
    | ok lanes =>
      rw [dec] at inv; dsimp only at inv
      cases called : a.host.externals.invoke (concreteExternalRequest o kind lanes.toArray) a.host.runtime with
      | ok pair =>
        obtain ⟨rt', lane⟩ := pair
        rw [called] at inv; dsimp only at inv
        split at inv
        · cases inv
        · simp only [trap, Wasm.HostResult.Trap.injEq] at inv
          obtain ⟨rfl, _⟩ := inv
          simp [HostedExhausted] at exhausted
      | error fail =>
        rw [called] at inv
        simp only [trap, Wasm.HostResult.Trap.injEq] at inv
        obtain ⟨rfl, _⟩ := inv
        unfold ConcreteExternalImpl.invoke at called
        cases call : a.host.externals.call (concreteExternalRequest o kind lanes.toArray) a.host.runtime with
        | ok _ => rw [call] at called; simp [Bind.bind, Except.bind, pure, Except.pure] at called
        | error fail' =>
          rw [call] at called
          simp only [Bind.bind, Except.bind, Except.error.injEq] at called
          subst called
          rw [store.pinned rel] at call
          simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true, ↓reduceIte,
            ExternalOracleReply] at call
          by_cases here : TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap
          · simp only [typedTarget, here, ↓reduceIte] at call
            rcases step (tail := tail) rel dec here with ⟨x, t, b', tgt, _⟩ | ⟨⟨N, runs⟩, seen, _⟩
            · rw [tgt] at call; cases call
            · exact ⟨N, _, _, runs N (Nat.le_refl _), cut_, seen⟩
          · simp only [typedTarget, here, ↓reduceIte] at call
            cases call
            simp [HostedExhausted, ConcreteError.toTrap] at exhausted

/-- The release helper of a binary, with what its proof needs of the module. -/
def Releases (n : Wasm.Module) (self g : Nat) (descriptors : Array (Array Fir.Wasm.AbiKind)) : Prop :=
  descriptors.size ≤ UInt32.size ∧ ∃ release recycle,
    Installed n self release recycle g (closureProgram self recycle descriptors.toList 0)

/-- **Every compiled binary with the decrement helper has a correct one.** -/
theorem Site.releases {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts) {self : Nat}
    (own : FirTalos.callIndex? art.linked (.declaration decrementOnceName) = some self) :
    Releases (CompiledTransport.translated art.linked rows) self g (ClosureTables.ofModule hosted.symbolic).descriptors := by
  have := release_installed site.compiled (decoded_rows site.bytes) site.bytes.closed own site.frontier
  rw [← site.imports.descriptors] at this
  exact this

/-- What the helper does in terms of the answer that the host gives before it releases. Then the code of the release
runs, and `Drops` says from which store to which. -/
def AnswerStep {V : Type} (n : Wasm.Module) (i g self : Nat) (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (cut : Store Unit → Prop) (a : Store Host) (b : Store Unit) (vs tail : List Value) (word : Word32) (answer : TargetReply) :
    Prop :=
  (∃ x t b', answer = .ok x t a.host.runtime.world none ∧ R (replaceHeap a t) b' ∧
    ∀ b'', (∃ a'', R a'' b'') → Drops n self b' (UInt32.ofNat word.value) b'' →
      TerminatesWith {} n i b vs fun final out => final = b'' ∧ out = physicalOfLane x.toLaneValue :: tail) ∨
  ((∃ N, ∀ fuel ≥ N, Wasm.run fuel n i b vs {} = .Trap (setFrontierStore b g oomFrontierMark) "unreachable") ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∀ x t w r, answer = .ok x t w r →
      ((t.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨ cut (setFrontierStore b g oomFrontierMark)) →
      cut (setFrontierStore b g oomFrontierMark))

/-- A parameter of an object type does not take a scalar. -/
theorem boxed_of_checked {v w : Spec.Value .bits32} (ok : Spec.checkedValue v .tobject = .ok w) : ∀ s, v ≠ .scalar s := by
  rintro s rfl
  have no : Spec.checkedValue (.scalar s) .tobject = .error .invalid := by cases s <;> rfl
  cases no.symm.trans ok

theorem val_word {w : Word32} {v : Spec.Value .bits32} (val : SpecValueRel am (.word32 w) v) (boxed : ∀ s, v ≠ .scalar s) :
    (∃ l, v = .object (.heap l) ∧ SpecObjectRel am w (.object (.heap l))) ∨
      (v.loc? = none ∧ (UInt32.ofNat w.value = 0 ∨ 1 &&& UInt32.ofNat w.value ≠ 0)) := by
  cases val with
  | heap l _ map heap => exact .inl ⟨l, rfl, .heap l _ map heap⟩
  | tagged => exact .inr ⟨rfl, .inr tagged_odd⟩
  | erased => exact .inr ⟨rfl, .inl rfl⟩
  | _ => exact (boxed _ rfl).elim

/-- **From the answer to the call.** One argument, `v`, is consumed. If it is an object, the host releases it after the
answer and the helper runs the same release. If it is an immediate, both do nothing. -/
theorem AnswerStep.call {mod : Spec.Module} {cut : Store Unit → Prop} {i : Nat} (writing : Writing R ends start g)
    (releases : Releases n self g tables.descriptors) {a : Store Host} {b : Store Unit} {vs tail : List Value}
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {args : Array ConcreteValue} (wf : q.wellFormed mod)
    (live : LiveArgs h q.args) (mem : MemRel true tables h a.host.runtime.heap am)
    (vals : TraceRel (SpecValueRel am) args q.args) {word : Word32} {v : Spec.Value .bits32}
    (val : SpecValueRel am (.word32 word) v) (boxed : ∀ s, v ≠ .scalar s) (alive : LiveValue h v)
    (one : taken q.params.toList q.args.toList = v.loc?.toList) (scalar : isArrayRead q.name = false)
    (mode : q.resultMode = .owned) {cs : List Content} {c : Content} (read : contents h q.args = some cs)
    (row : scalarTable q.name cs = some c) (fine : answerable c = true) (fits : (build h c).2.matchesType q.result = true)
    (step : AnswerStep n i g self R view cut a b vs tail word (answerIn a.host.runtime.heap a.host.runtime.world c)) :
    CallStep n i g R view cut a b vs tail
      (callHost mod q.name args a.host.runtime.heap a.host.runtime.world) := by
  rcases val_word val boxed with ⟨l, rfl, obj⟩ | ⟨none, still⟩
  · have gives : allLent q.params q.args = false := by
      rw [Bool.eq_false_iff]
      intro lends
      have : l ∈ taken q.params.toList q.args.toList := by rw [one]; simp [Spec.Value.loc?]
      obtain ⟨⟨p, x⟩, inside, eq⟩ := List.mem_filterMap.mp this
      have := List.all_eq_true.mp lends _ inside
      simp only at eq this
      split at eq
      · cases eq
      · next no => simp [no, eq] at this
    rw [callHost_owned mod _ wf live mem.heap vals gives read row]
    obtain ⟨_, _, _, _, _, _, _, _, _, bound⟩ := wf
    have words := taken_words mem.heap live bound vals
    rw [one] at words
    have same : takenAt q.params.toList args.toList = [word] := by
      generalize takenAt q.params.toList args.toList = ws at words
      cases words with
      | cons first rest =>
        cases rest
        cases first with | heap _ _ m₁ => cases obj with | heap _ _ m₂ => rw [Option.some.inj (m₁.symm.trans m₂)]
    rw [same]
    obtain ⟨cell, at_, up⟩ := alive l rfl
    have leaf : isLeaf cell.object = true := by
      obtain ⟨d, there, leaf⟩ := taken_isLeaf read l (by rw [one]; simp [Spec.Value.loc?])
      cases at_.symm.trans there
      exact leaf
    obtain ⟨k, ran⟩ := releaseAll_one mem.heap at_ up (isLeaf_fields leaf) c
    have single : Spec.release (build h c).1 (.object (.heap l)) = .ok k := by
      unfold releaseAll at ran
      rw [List.foldlM_cons] at ran
      cases e : Spec.release (build h c).1 (.object (.heap l)) with
      | error _ => rw [e] at ran; cases ran
      | ok k' => rw [e] at ran; cases ran; rfl
    rcases answerIn_related mem a.host.runtime.world fine with ⟨e, out, _⟩ | ⟨x, t, am', out, _, ext, next, _⟩
    · rcases step with ⟨_, _, _, ok, _⟩ | ⟨trap, seen, _⟩
      · cases out.symm.trans ok
      · refine .inr ⟨trap, seen, fun _ _ _ _ ok => ?_⟩
        rw [out] at ok; cases ok
    · have obj' : SpecObjectRel am' word (.object (.heap l)) := obj.mono ext
      rcases step with ⟨x', t', b', ok, rel, run⟩ | ⟨trap, seen, room⟩
      · cases out.symm.trans ok
        obtain ⟨u, b'', freed, after, drops⟩ := drops_of_release (a := replaceHeap a t) writing releases.2.choose_spec.choose_spec
          releases.1 rfl rel (am := am') next obj' (build_old c at_) up leaf single
        exact .inl ⟨x, u, b'', by rw [out]; simp only [settle]; rw [show releaseWords t [word] = .ok u from freed], after, run b'' ⟨_, after⟩ drops⟩
      · refine .inr ⟨trap, seen, fun x' t' w r ok bound' => room x t _ _ out ?_⟩
        obtain ⟨u, freed, _, cursor⟩ := releaseWords_related (.cons obj' .nil) (fun i mem => by
          cases List.mem_singleton.mp mem
          exact ⟨cell, build_old c at_, leaf⟩) next ran
        rw [out] at ok
        simp only [settle, freed] at ok
        cases ok
        rwa [cursor] at bound'
  · have lends : allLent q.params q.args = true := by
      unfold allLent
      rw [List.all_eq_true]
      rintro ⟨p, x⟩ inside
      have empty : taken q.params.toList q.args.toList = [] := by rw [one, none]; rfl
      have := List.filterMap_eq_nil_iff.mp empty _ inside
      simp only at this ⊢
      split at this
      · next yes => simp [yes]
      · simp [this]
    have answer : callHost mod q.name args a.host.runtime.heap a.host.runtime.world =
        answerIn a.host.runtime.heap a.host.runtime.world c := by
      rw [callHost_lent mod _ wf live mem.heap vals lends (callRoute_scalar row true)]
      have unread : tableHostIn mod q.name = leafHostIn mod scalarTable q.name := by
        funext x y z; simp [tableHostIn, scalar]
      rw [unread]
      obtain ⟨_, d, found, _, params, type, _, own, env, bound⟩ := wf
      obtain ⟨same, lent⟩ := arguments_eq mem.heap (fun _ mem => LiveArgs.value live mem) bound vals
      have fits' : hasType c q.result = true := by rw [← fits]; cases c <;> rfl
      unfold leafHostIn
      simp only [found, ← params, type, own, mode, same, lent, lends, read, row, fine, fits', Option.bind_some, Option.any_some,
        show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl, Bool.and_self, ↓reduceIte]
    rw [answer]
    rcases step with ⟨x, t, b', ok, rel, run⟩ | exhausted
    · exact .inl ⟨x, t, b', ok, rel, run b' ⟨_, rel⟩ (.inl ⟨still, rfl⟩)⟩
    · exact .inr exhausted

/-! ## Lean's signature at a call -/

open Fir.Compiler.PrimitiveSignatures

/-- What the checks give for a call of a declaration with the signature `r`. -/
structure Asked (r : Row) (q : Spec.Request .bits32) : Prop where
  private_ : q.publicIO = false
  mode : q.resultMode = Spec.resultModeFor r.name
  result : q.result = r.result
  params : Spec.RC.signature q.params.toList = r.expected

theorem asked {mod : Spec.Module} {entry : Name} {r : Row} {q : Spec.Request .bits32} (p : ProgramFacts mod entry)
    (decl : Declared mod r) (name : q.name = r.name) (wf : q.wellFormed mod) :
    Asked r q ∧ q.args.size = r.params.length := by
  obtain ⟨_, d, found, ext, params, result, pub, mode, env, bound⟩ := wf
  have found' : mod.program.findDecl? r.name = some d := name ▸ found
  have shape := decl.shape found'
  have quiet : Spec.isPanicCore r.name q.attr = false := by
    obtain ⟨_, _, known, body, quiet, _⟩ := decl
    cases Option.some.inj (found'.symm.trans known)
    cases ext.symm.trans body
    exact quiet
  refine ⟨⟨pub.symm.trans (p.priv _ d found _ ext (name ▸ quiet)), ?_, ?_, by rw [params]; exact shape.2.1⟩, ?_⟩
  · exact mode.symm.trans (((Spec.checkModule_sound (accepted_start p.accepted).1).mode found).trans (by rw [name]))
  · exact Option.some.inj (result.symm.trans shape.2.2)
  · have := congrArg List.length shape.2.1
    rw [← (Spec.RC.bindParams_typed bound).1, params]
    simpa [Spec.RC.signature, Row.expected] using this

/-- **The import of a declaration with Lean's signature**, as the hosted module and its host see it. -/
theorem Site.called {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts) {l : Nat} {row : Fir.Wasm.Import}
    {imp : Wasm.ImportDecl} {r : Row} {kind : AbiKind} (orig : hosted.symbolic.imports[l]? = some row)
    (at_ : hosted.adapted.wasmModule.imports[l]? = some imp) (key : row.key = .external r.name) (decl : Declared mod r)
    (result : Fir.Wasm.impureTypeToAbiKind? r.result = some kind) :
    ∃ o : ExternalOperation, o.name = r.name ∧ o.signature = r.abi ∧ o.isPanicCore = false ∧
      hosts.env.funcs[l]? = some (externalFn o kind) ∧ imp.results.length = 1 := by
  obtain ⟨types, kind?, host, meta_, results, _, hostAt, hostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at site.resolved orig key
  have mem : row ∈ art.source.imports := by rw [← site.imports.same]; exact Array.mem_of_getElem? orig
  obtain ⟨e, attr, found, ext, made⟩ := sourceExternal_of_key site.program.accepted site.compiled mem key
  obtain ⟨_, made', _, sig⟩ := (decl.shape found).lower
  cases made.symm.trans made'
  have quiet : types.isPanicCore = false := by
    obtain ⟨e', attr', found', ext', quiet, _⟩ := decl
    cases found.symm.trans found'
    cases ext.symm.trans ext'
    have name : e.name = r.name := by simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
    unfold Fir.Wasm.externalImport at made
    dsimp only [bind, Except.bind, pure, Except.pure] at made
    split at made
    · cases made
    · cases made
      cases Option.some.inj meta_
      simp only [ext, name, quiet]
  have some_ : kind? = some kind := by
    rw [sig, Row.abi, result] at results
    cases kind? with
    | none => simp at results
    | some k => simpa using results.symm
  subst some_
  refine ⟨⟨r.name, types.params, types.result, row.signature, types.isPanicCore⟩, rfl, sig, quiet, ?_, ?_⟩
  · change (hosts.hosts.map (·.function))[l]? = _
    rw [List.getElem?_map, hostAt]
    simp only [Option.map_some, hostFn]
  · obtain ⟨_, _, eq⟩ := FirTalos.Correctness.adapt_preserves_module_layout hosted.adaptedFromSource
    have same : hosted.adapted.wasmModule.imports = hosted.symbolic.imports.toList.map FirTalos.importDecl :=
      congrArg Wasm.Module.imports eq
    rw [same, List.getElem?_map, Array.getElem?_toList, orig] at at_
    cases Option.some.inj at_
    simp [FirTalos.importDecl, results]

/-- What a call of the table does with one argument that it consumes: the part of the premises of `AnswerStep.call` and
of `callPrimitives_answers` that does not mention the module. -/
structure GivesOne (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (v : Spec.Value .bits32) (cs : List Content)
    (c : Content) : Prop where
  boxed : ∀ s, v ≠ .scalar s
  alive : LiveValue h v
  one : taken q.params.toList q.args.toList = v.loc?.toList
  scalar : isArrayRead q.name = false
  mode : q.resultMode = .owned
  read : contents h q.args = some cs
  row : scalarTable q.name cs = some c
  fine : answerable c = true
  fits : (build h c).2.matchesType q.result = true

/-- **A primitive of one owned object.** -/
theorem unary_gives {α γ : Type} [Leaf α] [Leaf γ] {S : Spec.ArgType} (first : Reads S α) {f : α → γ} {mod : Spec.Module}
    {entry : Name} {r : Row} {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (p : ProgramFacts mod entry)
    (decl : Declared mod r) (name : q.name = r.name) (owned : r.params = [(.tobject, false)]) (wf : q.wellFormed mod)
    (typed : q.typed h = true) (live : LiveArgs h q.args) (row : leafTable r.name = some (fn1 f))
    (scalar : isArrayRead r.name = false) (types : Spec.argTypes .bits32 r.name = some [S])
    (mode : Spec.resultModeFor r.name = .owned) (fits : ∀ x : γ, (build h (Leaf.give x)).2.matchesType r.result = true) :
    ∃ v c x, q.args = #[v] ∧ content h v = some c ∧ Leaf.read (α := α) c = some x ∧ GivesOne q h v [c] (Leaf.give (f x)) := by
  obtain ⟨facts, size⟩ := asked p decl name wf
  obtain ⟨v, args⟩ : ∃ v, q.args = #[v] := by
    rw [owned] at size
    match e : q.args.toList with
    | [v] => exact ⟨v, Array.toList_inj.mp e⟩
    | [] | _ :: _ :: _ => simp [← Array.length_toList, e] at size
  obtain ⟨x₀, params, type, lends⟩ : ∃ x, q.params.toList = [x] ∧ ImpureType.ofExpr? x.type = some .tobject ∧
      x.borrow = false := by
    have eq := facts.params
    simp only [Spec.RC.signature, Row.expected, owned] at eq
    match e : q.params.toList with
    | [x] => rw [e] at eq; simp at eq; exact ⟨x, rfl, eq.1, eq.2⟩
    | [] | _ :: _ :: _ => rw [e] at eq; simp at eq
  simp only [Spec.Request.typed, facts.private_, name, types, args, Bool.false_or, Bool.and_eq_true] at typed
  have fit : S.admits h v = true := by simpa using typed.1.1
  have alive : LiveValue h v := fun l at_ => live l (.root (by simp [args]) at_)
  obtain ⟨c, x, got, read⟩ := first fit alive
  have boxed : ∀ s, v ≠ .scalar s := by
    obtain ⟨_, _, _, _, _, _, _, _, _, bound⟩ := wf
    obtain ⟨t, w, eq, ok⟩ := (Spec.RC.bindParams_typed bound).2 (x₀, v) (by simp [params, args])
    cases Option.some.inj (type.symm.trans eq)
    exact boxed_of_checked ok
  refine ⟨v, c, x, args, got, read, ⟨boxed, alive, ?_, by rw [name]; exact scalar, facts.mode.trans mode, ?_, ?_, Leaf.allowed _, ?_⟩⟩
  · rw [params, args]
    simp only [taken, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, lends, Bool.false_eq_true, ↓reduceIte,
      List.filterMap_nil]
    cases v.loc? <;> rfl
  · simp [contents, args, got]
  · unfold scalarTable
    rw [name, row]
    simp [fn1, fn1?, read]
  · rw [facts.result]; exact fits _

theorem GivesOne.answers {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {v : Spec.Value .bits32} {cs : List Content}
    {c : Content} (g : GivesOne q h v cs c) {s : MemoryState} (w : Nat) (rel : HeapRel tables h s am) :
    ∃ u k, callPrimitives.meaning q h w = .ok u k w none :=
  callPrimitives_answers w rel g.alive g.one g.scalar g.mode g.read g.row g.fine g.fits

theorem GivesOne.call {mod : Spec.Module} {cut : Store Unit → Prop} {i : Nat} (writing : Writing R ends start g)
    (releases : Releases n self g tables.descriptors) {a : Store Host} {b : Store Unit} {vs tail : List Value}
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} {args : Array ConcreteValue} (wf : q.wellFormed mod)
    (live : LiveArgs h q.args) (mem : MemRel true tables h a.host.runtime.heap am)
    (vals : TraceRel (SpecValueRel am) args q.args) {word : Word32} {v : Spec.Value .bits32} {cs : List Content}
    {c : Content} (G : GivesOne q h v cs c) (val : SpecValueRel am (.word32 word) v)
    (step : AnswerStep n i g self R view cut a b vs tail word (answerIn a.host.runtime.heap a.host.runtime.world c)) :
    CallStep n i g R view cut a b vs tail (callHost mod q.name args a.host.runtime.heap a.host.runtime.world) :=
  AnswerStep.call writing releases wf live mem vals val G.boxed G.alive G.one G.scalar G.mode G.read G.row G.fine G.fits step

end FirTalos.Linking.Joint

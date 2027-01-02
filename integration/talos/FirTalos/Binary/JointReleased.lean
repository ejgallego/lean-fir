import Fir.Compiler.ReleasedHost
import FirTalos.Binary.JointArraySize
import FirTalos.Binary.JointNatDecision

/-!
# Entries over the host that allocates from the released blocks

The final table is over `tableHostIn` (`Fir/Compiler/ReleasedHost.lean`). An entry over
`tableHost` whose primitives allocate nothing moves there without a new proof:

* `HelperEntry.move`: for any two hosts that agree on the typed calls of the entry.
* `HelperEntry.released`: from `tableHost` to `tableHostIn`. The premise `AllocatesNothing` is
  about the primitives only: an array read, or an answer that leaves the source heap as it is.
* `Fixed.released`, `Decision.released`, `ArraySize.released`: the entries of today, moved. Their
  files need no edit. For a new family of array reads, copy `ArraySize.released`.

New entries that allocate nothing may use either host.

## Guide: a primitive that allocates

State the entry over `tableHostIn`. The host side is short:

1. `served`. Use `Served.released`: only `total` is left, that is, the table answers each
   typed request. For a primitive with two numbers this is `two_total`, and
   `Add.served` is the complete example. It says nothing about blocks or exhaustion.
2. The new object. Every object of `scalarTable` has its `Fresh` already (`leaf_fresh`). Only a
   primitive with another kind of object, for example a constructor or an array, proves
   `Fresh` for its allocator and then uses `Fresh.place`.
3. `operates`. This is the work, and `Add` is **not** an example of it. The emitted helper has to
   take the same block as `allocateIn` and to leave the same frontier. `box_from_entry_facts` in
   `JointHelpers.lean` shows an allocation in both runs. If the proof is about the host of the
   family alone, `Operation.move` takes it to the host of the table, with the capabilities to
   allocate. The older `Operation.retarget` gives only the capabilities to read.
4. The helper may not use other memory than the result. One that leaves a buffer, or returns an operand
   with a higher count, does not fit: `Nat.mul`, `Nat.pow`, `Nat.shiftLeft`, `Nat.div`, `Nat.mod`,
   `Int.mul` and `Int.negSucc` stay out.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Resident.Reuse Fir.Wasm.Emit Headroom
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)

/-! ## An operation for another host

`HelperStore` has a relation that the operation does not know. The proof gives the operation another
relation, for the store with the other oracle. An event that only the new oracle would observe is
remembered by its place in the trace, and the old relation keeps the trace without it. -/

/-- The store with another oracle and another trace. -/
def recast (tgt : TargetOracle) (tr : Array ConcreteExternalEvent) (a : Store Host) : Store Host :=
  { a with host := { a.host with
      externals := hostedServices.externals tgt, runtime := { a.host.runtime with trace := tr } } }

section Move
variable {V : Type} {one all : TargetOracle} {n : Wasm.Module} {start g : Nat}
  {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
  {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full : Store Unit → Prop}
  {ends : Store Host → Prop}

/-- The relation for `one`. `N` is the length of the trace at the call. -/
def Recast (one all : TargetOracle) (R : Store Host → Store Unit → Prop) (N : Nat)
    (a : Store Host) (b : Store Unit) : Prop :=
  a.host.externals = hostedServices.externals one ∧ N ≤ a.host.runtime.trace.size ∧
    ∃ tr, R (recast all tr a) b ∧ (tr = a.host.runtime.trace ∨
      ∃ i e, N ≤ i ∧ a.host.runtime.trace[i]? = some e ∧
        ¬ (hostedServices.observe one e = none → hostedServices.observe all e = none))

theorem HelperStore.recast (store : HelperStore all n start g dispatch descriptors R view full ends) (N : Nat) :
    HelperStore one n start g dispatch descriptors (Recast one all R N) view full
      (fun a => ends (withTarget all a)) := by
  have reading : Reading (Recast one all R N) (fun a => ends (withTarget all a)) start g := {
    store := fun ⟨_, _, _, r, _⟩ => ⟨(store.reading.store r).memory, (store.reading.store r).lists, (store.reading.store r).frontier⟩
    clear := fun ⟨p, size, tr, r, past⟩ => ⟨p, size, tr, store.reading.clear r, past⟩
    refusal := fun a => store.reading.refusal (withTarget all a) }
  exact {
    pinned := fun r => r.1
    clean := fun ⟨_, _, _, r, _⟩ => (store.clean r :)
    dispatched := fun ⟨_, _, _, r, _⟩ => (store.dispatched r :)
    exhausted := fun a h => show HostedExhausted (withTarget all a) from store.exhausted _ h
    silent := by
      rintro a b e ⟨p, size, tr, r, past⟩ hidden
      refine ⟨p, by show N ≤ (a.host.runtime.trace.push e).size; simp; omega, ?_⟩
      have cleared : R (Joint.recast all tr (clearFailure a)) b := store.reading.clear r
      rcases past with rfl | ⟨i, e', le, at_, no⟩
      · by_cases ok : hostedServices.observe one e = none → hostedServices.observe all e = none
        · exact ⟨_, store.silent r (ok hidden), .inl rfl⟩
        · exact ⟨_, cleared, .inr ⟨_, e, size, by simp [replaceRuntime], ok⟩⟩
      · refine ⟨tr, cleared, .inr ⟨i, e', le, ?_, no⟩⟩
        show (a.host.runtime.trace.push e)[i]? = some e'
        have lt := (Array.getElem?_eq_some_iff.mp at_).1
        rw [Array.getElem?_push_lt lt]
        exact (Array.getElem?_eq_getElem lt).symm.trans at_
    reading := reading
    writing := {
      toReading := reading
      base := store.writing.base
      replace := fun ⟨p, size, tr, r, past⟩ quiet v =>
        ⟨p, size, tr, store.writing.replace r quiet ⟨v.memory, v.lists, v.frontier⟩, past⟩ }
    allocating := {
      store := reading.store
      startBase := store.allocating.startBase
      startLe := fun ⟨_, _, _, r, _⟩ => (store.allocating.startLe r :)
      releasedAbove := fun ⟨_, _, _, r, _⟩ => (store.allocating.releasedAbove r :)
      frontier := fun ⟨_, _, _, r, _⟩ => (store.allocating.frontier r :)
      pageAlign := fun ⟨_, _, _, r, _⟩ => (store.allocating.pageAlign r :)
      zeroTail := fun ⟨_, _, _, r, _⟩ => (store.allocating.zeroTail r :)
      cap := fun ⟨_, _, _, r, _⟩ => (store.allocating.cap r :)
      clear := reading.clear
      keep := fun ⟨p, size, tr, r, past⟩ v h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
        ⟨p, size, tr, store.allocating.keep r ⟨v.memory, v.lists, v.frontier⟩ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀, past⟩
      oom := fun ⟨_, _, _, r, _⟩ => (store.allocating.oom r :)
      endsIsOom := fun h => (store.allocating.endsIsOom h :) }
    viewLow := store.viewLow
    viewGrow := fun ⟨_, _, _, r, _⟩ => store.viewGrow r }

theorem Recast.here (store : HelperStore all n start g dispatch descriptors R view full ends) {a b} (rel : R a b) :
    Recast one all R a.host.runtime.trace.size (withTarget one a) b :=
  ⟨rfl, Nat.le_refl _, a.host.runtime.trace, by
    have : Joint.recast all a.host.runtime.trace (withTarget one a) = a := withTarget_self (store.pinned rel)
    rw [this]; exact rel, .inl rfl⟩

/-- At the length `N` nothing is remembered yet. -/
theorem Recast.first {N : Nat} {a : Store Host} {b : Store Unit} (pin : a.host.externals = hostedServices.externals all)
    (size : a.host.runtime.trace.size = N) (r : Recast one all R N (withTarget one a) b) : R a b := by
  obtain ⟨_, _, tr, r, rfl | ⟨i, e, le, at_, _⟩⟩ := r
  · have : Joint.recast all (withTarget one a).host.runtime.trace (withTarget one a) = a := withTarget_self pin
    rwa [this] at r
  · have lt := (Array.getElem?_eq_some_iff.mp at_).1
    exact absurd (show i < a.host.runtime.trace.size from lt) (by omega)

open Classical in
/-- The host that answers one call of function `k` and no other. -/
noncomputable def onlyAt (env : HostEnv Host) (k : Nat) (a : Store Host) (args : List Value) (out : HostResult Host) :
    HostEnv Host where
  funcs := env.funcs.mapIdx fun i _ =>
    { invoke := fun x ys => if i = k ∧ x = a ∧ ys = args then out else .Throw x 0 [] }

theorem onlyAt_get {env : HostEnv Host} {k i : Nat} {a : Store Host} {args : List Value} {out : HostResult Host}
    {hf : HostFn Host} (at_ : env.funcs[i]? = some hf) : ∃ hf', (onlyAt env k a args out).funcs[i]? = some hf' ∧
      (∀ {x ys vs a'}, hf'.invoke x ys = .Return vs a' → i = k ∧ x = a ∧ ys = args ∧ out = .Return vs a') ∧
      (∀ {x ys a' msg}, hf'.invoke x ys = .Trap a' msg → i = k ∧ x = a ∧ ys = args ∧ out = .Trap a' msg) ∧
      (i = k → hf'.invoke a args = out) := by
  refine ⟨_, by simp only [onlyAt, List.getElem?_mapIdx, at_, Option.map_some]; rfl, ?_, ?_, ?_⟩
  · intro x ys vs a' h
    simp only at h
    split at h
    · next c => exact ⟨c.1, c.2.1, c.2.2, h⟩
    · cases h
  · intro x ys a' msg h
    simp only at h
    split at h
    · next c => exact ⟨c.1, c.2.1, c.2.2, h⟩
    · cases h
  · intro h; simp [h]

/-- **An operation proved for the oracle `one` holds for `all`**, with every capability of
`HelperStore` and in both runs. The two oracles have to agree on the heaps that `R` allows. -/
theorem Operation.move {m : Wasm.Module} {env env' : HostEnv Host} {cut : Store Unit → Prop} {z : Shape} {k : Nat}
    {q : Program} {imp : Wasm.ImportDecl} {hf : HostFn Host} {o : ExternalOperation}
    (store : HelperStore all n start g dispatch descriptors R view full ends) (mode : Mode n env env' g R cut ends)
    (agrees : ∀ {a b}, R a b → AgreesOn one all o.name a.host.runtime.heap)
    (impAt : m.imports[k]? = some imp) (at_ : env.funcs[k]? = some hf)
    (row : hf = externalVoidFn o ∨ ∃ k, hf = externalFn o k)
    (op : ∀ {R' ends' env''}, HelperStore one n start g dispatch descriptors R' view full ends' →
      Mode n env env'' g R' cut ends' → Operation m n env'' R' view cut ends' z k q) :
    Operation m n env' R view cut ends z k q := by
  obtain ⟨hf', at', returns, traps⟩ := mode.row at_
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, impAt, at'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 =>
        rw [inv] at run
        cases run
        have ideal := returns rel inv
        obtain ⟨there, pin', e, trace, see⟩ := ((agrees rel).invoke row (store.pinned rel) _).1 _ _ ideal.1
        have mode' : Mode n env (onlyAt env k (withTarget one a) (s.values.take imp.params.length).reverse
            (.Return vs (withTarget one a'))) g (Recast one all R a.host.runtime.trace.size) cut
            (fun a => ends (withTarget all a)) := by
          refine ⟨fun {j hj} atj => ?_, fun ⟨_, _, _, r, _⟩ ⟨_, _, _, r', _⟩ => mode.cutOom r r'⟩
          obtain ⟨hj', here, ret, trp, _⟩ := onlyAt_get (k := k) (a := withTarget one a)
            (args := (s.values.take imp.params.length).reverse) (out := .Return vs (withTarget one a')) atj
          refine ⟨hj', here, fun r h => ?_, fun r h _ => ?_⟩
          · obtain ⟨rfl, rfl, rfl, eq⟩ := ret h
            cases eq
            cases atj.symm.trans at_
            exact ⟨there, (returns (Recast.first (store.pinned rel) rfl r) inv).2⟩
          · exact nomatch (trp h).2.2.2
        obtain ⟨hk, here, _, _, fires⟩ := onlyAt_get (k := k) (a := withTarget one a)
          (args := (s.values.take imp.params.length).reverse) (out := .Return vs (withTarget one a')) at_
        have run' : execOne (fuel + 1) m (withTarget one a) s (.call k) (onlyAt env k (withTarget one a)
            (s.values.take imp.params.length).reverse (.Return vs (withTarget one a'))) =
            .Fallthrough (withTarget one a')
              { s with values := vs.take imp.results.length ++ s.values.drop imp.params.length } := by
          rw [FirTalos.ExecSteps.execOne_call_eq]
          simp only [Wasm.run, impAt, here, fires rfl]
        rcases (op (store.recast _) mode').returns (Recast.here store rel) more run' with
          ⟨b', t', ⟨_, _, tr, r, past⟩, more', walk⟩ | out
        · refine .inl ⟨b', t', ?_, more', walk⟩
          rcases past with rfl | ⟨i, e', le, at₁, no⟩
          · have : Joint.recast all (withTarget one a').host.runtime.trace (withTarget one a') = a' := withTarget_self pin'
            rwa [this] at r
          · have at₁ : a'.host.runtime.trace[i]? = some e' := at₁
            rw [trace] at at₁
            have lt := (Array.getElem?_eq_some_iff.mp at₁).1
            simp at lt
            have : i = a.host.runtime.trace.size := by omega
            subst this
            simp at at₁
            subst at₁
            exact absurd see no
        · exact .inr out
  · intro a a' b s t fuel msg rel more run ended
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, impAt, at'] at run
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 =>
        rw [inv] at run
        cases run
        obtain ⟨there, pin'⟩ := ((agrees rel).invoke row (store.pinned rel) _).2 _ _ (traps rel inv ended).1
          (store.exhausted _ ended)
        have mode' : Mode n env (onlyAt env k (withTarget one a) (s.values.take imp.params.length).reverse
            (.Trap (withTarget one a') msg)) g (Recast one all R a.host.runtime.trace.size) cut
            (fun a => ends (withTarget all a)) := by
          refine ⟨fun {j hj} atj => ?_, fun ⟨_, _, _, r, _⟩ ⟨_, _, _, r', _⟩ => mode.cutOom r r'⟩
          obtain ⟨hj', here, ret, trp, _⟩ := onlyAt_get (k := k) (a := withTarget one a)
            (args := (s.values.take imp.params.length).reverse) (out := .Trap (withTarget one a') msg) atj
          refine ⟨hj', here, fun r h => ?_, fun r h _ => ?_⟩
          · exact nomatch (ret h).2.2.2
          · obtain ⟨rfl, rfl, rfl, eq⟩ := trp h
            cases eq
            cases atj.symm.trans at_
            exact ⟨there, (traps (Recast.first (store.pinned rel) rfl r) inv ended).2⟩
        obtain ⟨hk, here, _, _, fires⟩ := onlyAt_get (k := k) (a := withTarget one a)
          (args := (s.values.take imp.params.length).reverse) (out := .Trap (withTarget one a') msg) at_
        have run' : execOne (fuel + 1) m (withTarget one a) s (.call k) (onlyAt env k (withTarget one a)
            (s.values.take imp.params.length).reverse (.Trap (withTarget one a') msg)) = .Trap (withTarget one a') msg := by
          rw [FirTalos.ExecSteps.execOne_call_eq]
          simp only [Wasm.run, impAt, here, fires rfl]
        exact (op (store.recast _) mode').traps (Recast.here store rel) more run'
          (by rw [withTarget_twice, withTarget_self pin']; exact ended)

end Move

/-! ## An entry for another host -/

/-- The two hosts give the same answer to every call of the family that a run can make. -/
def SameOn (host host' : TableHost) (covers : Spec.Module → CallTarget → Prop) : Prop :=
  ∀ {m entry tables n args s} (w : Nat), ProgramFacts m entry → covers m (.declaration n) →
    TypedCall m tables n args s →
      host' tables.descriptors m n args s w = host tables.descriptors m n args s w

/-- **An entry moves to any host that agrees with its own.** The code, the linker part and the names stay as
they are. The family covers declarations only: the two hosts are oracles for declarations. -/
def HelperEntry.move {prims : Primitives} {host host' : TableHost} (E : HelperEntry prims host)
    (declared : ∀ {m t}, E.covers m t → ∃ n, t = .declaration n) (same : SameOn host host' E.covers) :
    HelperEntry prims host' where
  covers := E.covers
  owns := E.owns
  owned := E.owned
  make := E.make
  scratch := E.scratch
  reserved := E.reserved
  names := E.names
  ordinary := E.ordinary
  free := E.free
  falls := E.falls
  served := {
    total := E.served.total
    related := by
      intro m entry tables q h h' s am args w v p c wf typed live paid mem vals ok
      rw [same w p c ⟨q, h, am, rfl, wf, typed, live, paid, mem, vals⟩]
      exact E.served.related p c wf typed live paid mem vals ok }
  installed := E.installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq⟩ := declared covered
    have key : row.key = .external nm := by
      have eq : targetOf art.source row = .declaration nm := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have covered' : E.covers mod (.declaration nm) := eq ▸ covered
    obtain ⟨types, kind?, hostRow, _, _, _, hostAt, fn⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
    have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
    have shape : ∃ o : ExternalOperation, o.name = nm ∧
        (hostRow.function = externalVoidFn o ∨ ∃ k, hostRow.function = externalFn o k) := by
      cases kind? with
      | none => exact ⟨_, rfl, .inl fn⟩
      | some k => exact ⟨_, rfl, .inr ⟨k, fn⟩⟩
    obtain ⟨o, named, shape⟩ := shape
    refine Operation.move (one := typedTarget mod tables (host tables.descriptors mod)) store mode ?_ at_ hostAt shape
      fun store' mode' => E.operates site orig at_ covered made moved clean hit store' mode'
    intro a b _ args w
    left
    rw [named]
    by_cases here : TypedCall mod tables nm args a.host.runtime.heap
    · simp only [typedTarget, here, ↓reduceIte, same w site.program covered' here]
    · simp only [typedTarget, here, ↓reduceIte]

/-- The primitives of a family allocate nothing: each is an array read or leaves the source heap as it is. -/
def AllocatesNothing (covers : Spec.Module → CallTarget → Prop) : Prop :=
  ∀ {m : Spec.Module} {entry : Name} {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat),
    ProgramFacts m entry → covers m (.declaration q.name) → q.wellFormed m → q.typed h = true → LiveArgs h q.args →
    isArrayRead q.name = true ∨ ∃ v, tablePrimitives.meaning q h w = .ok v h w none

/-- **Every entry over `tableHost` that allocates nothing is an entry over `tableHostIn`.** -/
def HelperEntry.released (E : HelperEntry tablePrimitives tableHost)
    (declared : ∀ {m t}, E.covers m t → ∃ n, t = .declaration n) (quiet : AllocatesNothing E.covers) :
    HelperEntry tablePrimitives tableHostIn :=
  E.move declared fun w p c ⟨_, _, _, eq, wf, typed, live, _, mem, vals⟩ => by
    subst eq
    exact tableHostIn_still wf live mem.heap vals (quiet w p c wf typed live)

/-! ## The entries of today -/

noncomputable def Fixed.released : HelperEntry tablePrimitives tableHostIn :=
  Fixed.entry.released (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) fun w p ⟨_, eq, t⟩ wf _ _ => by
    cases eq
    obtain ⟨x, eq⟩ := Fixed.answers p t wf
    exact .inr ⟨_, (eq _ w).1⟩

noncomputable def Decision.released : HelperEntry tablePrimitives tableHostIn :=
  Decision.entry.released (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) fun w p ⟨_, eq, t⟩ wf typed live => by
    cases eq
    obtain ⟨b, eq, _⟩ := Decision.answers p t wf typed live w
    exact .inr ⟨_, eq⟩

open Fir.Wasm.Emit.ResidentLinker (isTailCallStep)

/-- For array reads the premise is their name. The other reads move in the same way. -/
noncomputable def ArraySize.released
    (installs : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → Installs ArraySize.Helper `Array.size s) :
    HelperEntry tablePrimitives tableHostIn :=
  (ArraySize.entry installs).released (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) fun _ _ ⟨_, eq, t⟩ _ _ _ => by
    cases eq
    exact .inl (by rw [t.1]; rfl)

/-! ## The host side of a primitive that allocates -/

/-- With `tableHostIn` a family proves only that the table answers. -/
theorem Served.released {covers : Spec.Module → Name → Prop}
    (total : ∀ {m : Spec.Module} {entry : Name} {tables : ClosureTables} {q : Spec.Request .bits32}
      {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap} (w : Nat), ProgramFacts m entry →
      covers m q.name → q.wellFormed m → q.typed h = true → LiveArgs h q.args → MemRel true tables h s am →
      ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none) :
    Served tablePrimitives tableHostIn covers where
  total w p c wf typed live _ mem := total w p c wf typed live mem
  related _ _ wf _ live _ mem vals ok := tableHostIn_related _ wf live mem vals ok

open private content_of_admits_nat content_of_admits_int array_to_two allLent_of_all_borrow
  from FirTalos.Binary.NatDecisionContract

/-- A typed argument of this type is read as a Lean value. -/
def Reads (T : Spec.ArgType) (α : Type) [Leaf α] : Prop :=
  ∀ {h : Spec.Heap .bits32} {v : Spec.Value .bits32}, T.admits h v = true →
    (∀ l, Spec.pointsTo v l → Spec.LiveAt h l) → ∃ c x, content h v = some c ∧ Leaf.read (α := α) c = some x

theorem reads_nat : Reads .nat Nat := content_of_admits_nat
theorem reads_int : Reads .int Int := content_of_admits_int

/-- The declaration takes two lent objects and returns an object. -/
def TwoObjects (m : Spec.Module) (n : Name) : Prop :=
  ∃ d attr, m.program.findDecl? n = some d ∧ d.value = .extern attr ∧ Spec.isPanicCore n attr = false ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = [some .tobject, some .tobject] ∧
    d.params.toList.all (·.borrow) = true ∧ ImpureType.ofExpr? d.type = some .tobject

/-- The table answers a typed request of a primitive with two arguments, whatever the result is. -/
theorem two_total {α β γ : Type} [Leaf α] [Leaf β] [Leaf γ] {S T : Spec.ArgType} (first : Reads S α) (second : Reads T β)
    {f : α → β → γ} {m : Spec.Module} {entry : Name} {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat)
    (p : ProgramFacts m entry) (decl : TwoObjects m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (row : leafTable q.name = some (fn2 f)) (none_ : isArrayRead q.name = false)
    (types : Spec.argTypes .bits32 q.name = some [S, T]) (owned : Spec.resultModeFor q.name = .owned)
    (object : ∀ x : γ, (build h (Leaf.give x)).2.matchesType .tobject = true) :
    ∃ v h', tablePrimitives.meaning q h w = .ok v h' w none := by
  obtain ⟨_, d, found, ext, params, result, pub, mode, env, bound⟩ := wf
  obtain ⟨d', _, found', ext', quiet, tys, borrow, ret⟩ := decl
  cases found.symm.trans found'
  have io : q.publicIO = false := pub.symm.trans (p.priv _ d found _ ext' quiet)
  have owned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start p.accepted).1).mode found).trans owned)
  have res : q.result = .tobject := Option.some.inj (result.symm.trans ret)
  have lent : allLent q.params q.args = true := by rw [params]; exact allLent_of_all_borrow borrow
  have count : q.args.size = 2 := by
    have := congrArg List.length tys
    rw [← (Spec.RC.bindParams_typed bound).1, params]
    simpa using this
  obtain ⟨v₀, v₁, args⟩ := array_to_two count
  simp only [Spec.Request.typed, io, types, args, Bool.false_or, Bool.and_eq_true] at typed
  have both : S.admits h v₀ = true ∧ T.admits h v₁ = true := by simpa using typed.1.1
  obtain ⟨c₀, x, e₀, r₀⟩ := first both.1 fun l at_ => live l (.root (by simp [args]) at_)
  obtain ⟨c₁, y, e₁, r₁⟩ := second both.2 fun l at_ => live l (.root (by simp [args]) at_)
  have got : contents h q.args = some [c₀, c₁] := by simp [contents, args, e₀, e₁]
  refine ⟨(build h (Leaf.give (f x y))).2, (build h (Leaf.give (f x y))).1, ?_⟩
  simp only [tablePrimitives, Contract.Primitives.select, none_, Bool.false_eq_true, ↓reduceIte]
  change leafMeaning (fun args => do (← leafTable q.name) args) q h w = _
  have run : fn2 f [c₀, c₁] = some (Leaf.give (f x y)) := by simp [fn2, fn2?, r₀, r₁]
  simp [leafMeaning, lent, owned, got, row, run, res, object, Leaf.allowed,
    show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl]

/-- `Nat.add` returns a new number for large results. This is its whole host side. -/
def Add.Typed (m : Spec.Module) (n : Name) : Prop := n = ``Nat.add ∧ TwoObjects m n

theorem Add.served : Served tablePrimitives tableHostIn Add.Typed :=
  .released fun w p ⟨name, decl⟩ wf typed live _ =>
    two_total reads_nat reads_nat (f := Nat.add) w p decl wf typed live
      (by rw [name]; rfl) (by rw [name]; decide) (by rw [name]; rfl) (by rw [name]; rfl)
      fun x => by unfold Leaf.give instLeafNat; dsimp only; split <;> rfl

end FirTalos.Linking.Joint

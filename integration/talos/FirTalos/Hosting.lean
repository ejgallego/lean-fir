import FirTalos.ConcreteReuse
import Fir.Compiler.ReuseBoundary
import Fir.Compiler.HeapClosureCall

/-!
# The choice of the host functions

The hosts allocate at the frontier only, or they use released blocks again.
In the second case a guard can refuse calls. Every guard accepts a call that a
related source heap justifies. The general simulation proves this for each
call, so it holds for every guard.

The linking theorem uses the guard that accepts nothing else. A proof about
an emitted helper then knows that the argument is a live object. Without this,
the bytes of a released block could pass for one.

A test of a closure needs a live source closure and the tables of the module.
It also needs that no projection is pending and that the source can take the
captures, because a match takes them at once. A projection needs a pending one.
So a justified call of the two operations does not trap.

A projection comes after a successful test. That test has taken the captures
and the source closure may be dead, so the projection is justified by the
application in progress, not by a live cell: the captures are those that the
source holds, and the block of the closure still has them.
-/

set_option autoImplicit false
namespace FirTalos.Concrete
open Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

/-- The physical form of an object word. -/
abbrev objectArg (w : Word32) : Wasm.Value := .i32 (UInt32.ofNat w.value)

/-- Ownership says that a scalar with a tagged representation is not boxed in the heap. -/
def BoxedLarge (h : Spec.Heap .bits32) : Prop :=
  ∀ (l : Spec.Location) c x, h[l]? = some c → c.live = true → c.object = .boxed x → x.type.boxIsTagged .bits32 = false

theorem BoxedLarge.of_ownership {m : Spec.Module} {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {slots : Spec.OpenSlots}
    (own : Spec.Ownership m rt roots slots) : BoxedLarge rt.heap := fun l c x cell live boxed => by
  have coherent := (own.coherent l c cell live).1
  rw [boxed] at coherent
  exact coherent

/-- The source can take the captures `xs` out of the closure at `l`. A heap that satisfies the source invariant has no
closure that captures itself, and the host relies on that when it releases the closure before it retains the captures. -/
def Takeable (h : Spec.Heap .bits32) (l : Spec.Location) (c : Spec.HeapCell .bits32) (arity : Nat)
    (xs : Array (Spec.Value .bits32)) : Prop :=
  xs.size < arity ∧ (∀ v ∈ xs.toList, v.loc? ≠ some l) ∧ ∃ h', Transferred h l c xs h'

/-- Is the operation a test of a closure? -/
def _root_.Fir.Wasm.RuntimeOp.isClosureTest : RuntimeOp → Bool
  | .closureMatches .. => true
  | _ => false

/-- What the source knows about a call: the corresponding step of the source succeeds. -/
def Fine (tables : ClosureTables) (h : Spec.Heap .bits32) (am : AddrMap) (store : Wasm.Store Host)
    (args : List Wasm.Value) : RuntimeOp → Prop
  | .objectProj i _ => ∃ w v c x, args = [objectArg w] ∧ SpecValueRel am (.word32 w) v ∧ Spec.ctorAt h v = .ok c ∧
      c.objectFields[i]? = some x
  | .usizeProj i => ∃ w v c j u, args = [objectArg w] ∧ SpecValueRel am (.word32 w) v ∧ Spec.ctorAt h v = .ok c ∧
      c.usizeIndex i = .ok j ∧ c.usizeFields[j]? = some (some u)
  | .scalarProj i off kind => ∃ w v c t x, args = [objectArg w] ∧ SpecValueRel am (.word32 w) v ∧
      Spec.ctorAt h v = .ok c ∧ kind = (scalarKind t).abiKind ∧ c.read i off t = .ok x
  | .unbox kind => ∃ w v t x, args = [objectArg w] ∧ SpecValueRel am (.word32 w) v ∧ kind = (scalarKind t).abiKind ∧
      Spec.unbox h v t = .ok x ∧ BoxedLarge h
  | .isShared => ∃ w l c, args = [objectArg w] ∧ SpecValueRel am (.word32 w) (.object (.heap l)) ∧ Spec.live h l = .ok c
  | .getTag => ∃ w v n, args = [objectArg w] ∧ SpecValueRel am (.word32 w) v ∧ (∀ s, v ≠ .scalar s) ∧
      Spec.discriminator h v = .ok n
  | .objectSet i _ => ∃ w v y x h', args = [objectArg w, objectArg y] ∧ SpecValueRel am (.word32 w) v ∧
      SpecObjectRel am y x ∧ Spec.modifyCtor h v (fun c => do
        Spec.ensure .cUB (i < c.objectFields.size)
        return { c with objectFields := c.objectFields.setIfInBounds i x }) = .ok h'
  | .usizeSet slot => ∃ w v u h', args = [objectArg w, .i32 (UInt32.ofBitVec u)] ∧ SpecValueRel am (.word32 w) v ∧
      Spec.modifyCtor h v (fun c => do
        let idx ← c.usizeIndex slot
        return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h'
  | .scalarSet slot off kind => ∃ w v c x h', args = [objectArg w, physicalOfLane c.toLaneValue] ∧
      SpecValueRel am (.word32 w) v ∧ SpecValueRel am c (.scalar x) ∧ kind = (scalarKind x.type).abiKind ∧
      Spec.modifyCtor h v (·.write slot off x) = .ok h'
  | .setTag tag => ∃ w v h', args = [objectArg w] ∧ SpecValueRel am (.word32 w) v ∧
      Spec.modifyCtor h v (fun c => .ok { c with tag := tag }) = .ok h'
  | .inc n check => ∃ w v h', args = [objectArg w] ∧ SpecObjectRel am w v ∧ Spec.retains h v n check = .ok h'
  | .dec _ check known => store.host.closureDescriptors = tables.descriptors ∧ ∃ w v h', args = [objectArg w] ∧
      SpecObjectRel am w v ∧ Spec.release h v check known = .ok h'
  | .delete => ∃ w v h', args = [objectArg w] ∧ SpecObjectRel am w v ∧ specDel h v = .ok h'
  | .box kind _ => ∃ c x, args = [physicalOfLane c.toLaneValue] ∧ SpecValueRel am c (.scalar x) ∧ kind = (scalarKind x.type).abiKind
  | .cacheSet _ kind => store.host.closureDescriptors = tables.descriptors ∧ ∃ c v h', args = [physicalOfLane c.toLaneValue] ∧
      SpecValueRel am c v ∧ Spec.persistAt h.size h v = .ok h' ∧ (kind.isObjectLike = true → ∀ x, v ≠ .scalar x)
  | .closureMatches _ _ _ => store.host.closureRemaining = 0 ∧ store.host.closureDispatch = tables.dispatch ∧
      store.host.closureDescriptors = tables.descriptors ∧ ∃ w l c f arity captures, args = [objectArg w] ∧
      SpecValueRel am (.word32 w) (.object (.heap l)) ∧ Spec.live h l = .ok c ∧ c.object = .closure f arity captures ∧
      Takeable h l c arity captures
  | .closureProj fn arity fixed i kind => ∃ app xs lane, store.host.closureApplication? = some app ∧
      args = [objectArg app.object] ∧ Captures am app.captureKinds xs app.captures ∧ store.host.closureRemaining ≠ 0 ∧
      app.Ready store.host.runtime.heap store.host.runtime.heap.released ∧
      app.project app.object fn arity fixed i kind = .ok lane
  | _ => True

/-- A source heap that is related to the store justifies the call. -/
def Justified (op : RuntimeOp) (store : Wasm.Store Host) (args : List Wasm.Value) : Prop :=
  ∃ tables h am, MemRel true tables h store.host.runtime.heap am ∧ Fine tables h am store args op

/-- The argument of a justified boxing call is the word of a scalar of that kind. So the host can read it, and a small
scalar is in its range. The emitted code relies on the range, because it tags the whole word. -/
theorem Justified.box_scalar {kind : BoxedScalarKind} {result : AbiKind} {store : Wasm.Store Host} {args : List Wasm.Value}
    (ok : Justified (.box kind.abiKind result) store args) :
    ∃ scalar : BoxedScalar, scalar.kind = kind ∧ args = [physicalOfLane scalar.lane] := by
  obtain ⟨_, _, _, _, c, x, rfl, rel, same⟩ := ok
  refine ⟨boxInput x, ?_, ?_⟩
  · rw [boxInput_kind]
    cases kind <;> cases x <;> first | rfl | cases same
  · cases rel <;> rfl

theorem Justified.box_range {kind : BoxedScalarKind} {result : AbiKind} {store : Wasm.Store Host} {bits : UInt32}
    (ok : Justified (.box kind.abiKind result) store [.i32 bits]) :
    (kind = .uint8 → bits.toNat < 256) ∧ (kind = .uint16 → bits.toNat < 65536) := by
  obtain ⟨scalar, rfl, eq⟩ := ok.box_scalar
  cases scalar <;> refine ⟨fun e => ?_, fun e => ?_⟩ <;> first | (cases e; done) | skip
  all_goals
    next v =>
    have lt := v.toNat_lt
    injection eq with eq _
    injection eq with eq
    rw [eq]
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (UInt32.toNat_ofNat_of_lt' (Nat.lt_trans lt (by decide)))) lt

/-- The call is justified. If it is a test of a closure, the tables that relate the closure satisfy `fits`. -/
def JustifiedIn (fits : ClosureTables → Prop) (op : RuntimeOp) (store : Wasm.Store Host) (args : List Wasm.Value) : Prop :=
  ∃ tables h am, MemRel true tables h store.host.runtime.heap am ∧ Fine tables h am store args op ∧
    (op.isClosureTest = true → fits tables)

theorem JustifiedIn.justified {fits : ClosureTables → Prop} {op : RuntimeOp} {store : Wasm.Store Host} {args : List Wasm.Value}
    (ok : JustifiedIn fits op store args) : Justified op store args :=
  have ⟨tables, h, am, rel, fine, _⟩ := ok
  ⟨tables, h, am, rel, fine⟩

/-- A guard accepts at least the justified calls. It can restrict the tables of the closures that a test takes. -/
structure CallGuard where
  test : RuntimeOp → Wasm.Store Host → List Wasm.Value → Bool
  fits : ClosureTables → Prop := fun _ => True
  accepts : ∀ {op store args}, JustifiedIn fits op store args → test op store args = true

/-- The guard that accepts every call. -/
def CallGuard.open : CallGuard where
  test _ _ _ := true
  accepts _ := rfl

open Classical in
/-- The guard that accepts the justified calls only. -/
noncomputable def CallGuard.strict : CallGuard where
  test op store args := decide (Justified op store args)
  accepts := fun ⟨tables, h, am, rel, fine, _⟩ => decide_eq_true ⟨tables, h, am, rel, fine⟩

open Classical in
/-- The guard that accepts the justified calls only, and a test of a closure only with tables that satisfy `fits`. -/
noncomputable def CallGuard.strictIn (fits : ClosureTables → Prop) : CallGuard where
  test op store args := decide (JustifiedIn fits op store args)
  fits := fits
  accepts := decide_eq_true

def CallGuard.wrap (guard : CallGuard) (op : RuntimeOp) (f : Wasm.HostFn Host) : Wasm.HostFn Host :=
  { f with invoke := fun store args =>
      if guard.test op store args then f.invoke store args
      else trap store (.runtime (ConcreteError.source (.malformed "unjustified call")).toTrap) }

inductive Hosting where
  | frontier
  | lists (guard : CallGuard)

namespace Hosting

/-- Do the hosts use released blocks again? -/
def reuses : Hosting → Bool
  | frontier => false
  | lists _ => true

/-- The tables of the closures that a test of the hosts accepts. -/
def Fits : Hosting → ClosureTables → Prop
  | frontier, _ => True
  | lists guard, tables => guard.fits tables

instance : Coe Hosting Bool := ⟨reuses⟩

def ofBool : Bool → Hosting
  | false => frontier
  | true => lists .open

@[simp] theorem reuses_ofBool (b : Bool) : (ofBool b).reuses = b := by cases b <;> rfl

def wrap : Hosting → RuntimeOp → Wasm.HostFn Host → Wasm.HostFn Host
  | frontier, _, f => f
  | lists guard, op, f => guard.wrap op f

@[simp] theorem wrap_params (hosting : Hosting) (op : RuntimeOp) (f : Wasm.HostFn Host) :
    (hosting.wrap op f).params = f.params := by cases hosting <;> rfl

@[simp] theorem wrap_results (hosting : Hosting) (op : RuntimeOp) (f : Wasm.HostFn Host) :
    (hosting.wrap op f).results = f.results := by cases hosting <;> rfl

variable {hosting : Hosting} {op : RuntimeOp} {f : Wasm.HostFn Host} {store : Wasm.Store Host}
  {args : List Wasm.Value} {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}

/-- Without reuse the relation is the plain heap relation. -/
theorem _root_.Fir.Compiler.Primitives.MemRel.plain {mem : MemoryState} (rel : HeapRel tables h mem am) :
    MemRel Hosting.frontier.reuses tables h mem am := rel

/-- A justified call is not refused. -/
theorem wrap_invoke (rel : MemRel hosting tables h store.host.runtime.heap am) (fine : Fine tables h am store args op)
    (fits : op.isClosureTest = true → hosting.Fits tables := by nofun) :
    (hosting.wrap op f).invoke store args = f.invoke store args := by
  cases hosting with
  | frontier => rfl
  | lists guard => exact ite_eq_left (guard.accepts ⟨tables, h, am, rel, fine, fits⟩)

/-! A call is not refused if the source makes the same step. -/

section Calls
variable {w : Word32} (rel : MemRel hosting tables h store.host.runtime.heap am)
include rel

theorem wrap_objectProj {i : Nat} {kind : AbiKind} {v : Spec.Value .bits32} {c : Spec.Constructor .bits32} {x : Spec.Value .bits32}
    (val : SpecValueRel am (.word32 w) v)
    (ctor : Spec.ctorAt h v = .ok c) (field : c.objectFields[i]? = some x) :
    (hosting.wrap (.objectProj i kind) f).invoke store [objectArg w] = f.invoke store [objectArg w] :=
  wrap_invoke (op := .objectProj i kind) rel ⟨w, v, c, x, rfl, val, ctor, field⟩

theorem wrap_usizeProj {i j : Nat} {v : Spec.Value .bits32} {c : Spec.Constructor .bits32} {u : Spec.USizeVal .bits32}
    (val : SpecValueRel am (.word32 w) v)
    (ctor : Spec.ctorAt h v = .ok c) (slot : c.usizeIndex i = .ok j) (field : c.usizeFields[j]? = some (some u)) :
    (hosting.wrap (.usizeProj i) f).invoke store [objectArg w] = f.invoke store [objectArg w] :=
  wrap_invoke (op := .usizeProj i) rel ⟨w, v, c, j, u, rfl, val, ctor, slot, field⟩

theorem wrap_scalarProj {i off : Nat} {t : ScalarType} {v : Spec.Value .bits32} {c : Spec.Constructor .bits32} {x : Spec.ScalarValue .bits32}
    (val : SpecValueRel am (.word32 w) v)
    (ctor : Spec.ctorAt h v = .ok c) (read : c.read i off t = .ok x) :
    (hosting.wrap (.scalarProj i off (scalarKind t).abiKind) f).invoke store [objectArg w] = f.invoke store [objectArg w] :=
  wrap_invoke (op := .scalarProj i off (scalarKind t).abiKind) rel ⟨w, v, c, t, x, rfl, val, ctor, rfl, read⟩

theorem wrap_unbox {t : ScalarType} {v : Spec.Value .bits32} {x : Spec.ScalarValue .bits32}
    (val : SpecValueRel am (.word32 w) v)
    (read : Spec.unbox h v t = .ok x) (large : hosting = .frontier ∨ BoxedLarge h) :
    (hosting.wrap (.unbox (scalarKind t).abiKind) f).invoke store [objectArg w] = f.invoke store [objectArg w] := by
  rcases large with rfl | large
  · rfl
  · exact wrap_invoke (op := .unbox (scalarKind t).abiKind) rel ⟨w, v, t, x, rfl, val, rfl, read, large⟩

theorem wrap_isShared {l : Spec.Location} {c : Spec.HeapCell .bits32}
    (val : SpecValueRel am (.word32 w) (.object (.heap l)))
    (live : Spec.live h l = .ok c) :
    (hosting.wrap (.isShared) f).invoke store [objectArg w] = f.invoke store [objectArg w] :=
  wrap_invoke (op := .isShared) rel ⟨w, l, c, rfl, val, live⟩

theorem wrap_getTag {v : Spec.Value .bits32} {n : Nat}
    (val : SpecValueRel am (.word32 w) v)
    (object : ∀ s, v ≠ .scalar s) (read : Spec.discriminator h v = .ok n) :
    (hosting.wrap (.getTag) f).invoke store [objectArg w] = f.invoke store [objectArg w] :=
  wrap_invoke (op := .getTag) rel ⟨w, v, n, rfl, val, object, read⟩

theorem wrap_objectSet {i : Nat} {kind : AbiKind} {y : Word32} {v x : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (val : SpecValueRel am (.word32 w) v)
    (field : SpecObjectRel am y x) (step : Spec.modifyCtor h v (fun c => do
      Spec.ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i x }) = .ok h') :
    (hosting.wrap (.objectSet i kind) f).invoke store [objectArg w, objectArg y] = f.invoke store [objectArg w, objectArg y] :=
  wrap_invoke (op := .objectSet i kind) rel ⟨w, v, y, x, h', rfl, val, field, step⟩

theorem wrap_usizeSet {slot : Nat} {v : Spec.Value .bits32} {u : Spec.USizeVal .bits32} {h' : Spec.Heap .bits32}
    (val : SpecValueRel am (.word32 w) v)
    (step : Spec.modifyCtor h v (fun c => do
      let idx ← c.usizeIndex slot
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some u) }) = .ok h') :
    (hosting.wrap (.usizeSet slot) f).invoke store [objectArg w, .i32 (UInt32.ofBitVec u)] = f.invoke store [objectArg w, .i32 (UInt32.ofBitVec u)] :=
  wrap_invoke (op := .usizeSet slot) rel ⟨w, v, u, h', rfl, val, step⟩

theorem wrap_scalarSet {slot off : Nat} {v : Spec.Value .bits32} {c : ConcreteValue} {x : Spec.ScalarValue .bits32} {h' : Spec.Heap .bits32}
    (val : SpecValueRel am (.word32 w) v)
    (scalar : SpecValueRel am c (.scalar x)) (step : Spec.modifyCtor h v (·.write slot off x) = .ok h') :
    (hosting.wrap (.scalarSet slot off (scalarKind x.type).abiKind) f).invoke store [objectArg w, physicalOfLane c.toLaneValue] = f.invoke store [objectArg w, physicalOfLane c.toLaneValue] :=
  wrap_invoke (op := .scalarSet slot off (scalarKind x.type).abiKind) rel ⟨w, v, c, x, h', rfl, val, scalar, rfl, step⟩

theorem wrap_setTag {tag : Nat} {v : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (val : SpecValueRel am (.word32 w) v)
    (step : Spec.modifyCtor h v (fun c => .ok { c with tag := tag }) = .ok h') :
    (hosting.wrap (.setTag tag) f).invoke store [objectArg w] = f.invoke store [objectArg w] :=
  wrap_invoke (op := .setTag tag) rel ⟨w, v, h', rfl, val, step⟩

theorem wrap_increment {n : Nat} {check : Bool} {v : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (object : SpecObjectRel am w v)
    (step : Spec.retains h v n check = .ok h') :
    (hosting.wrap (.inc n check) f).invoke store [objectArg w] = f.invoke store [objectArg w] :=
  wrap_invoke (op := .inc n check) rel ⟨w, v, h', rfl, object, step⟩

theorem wrap_decrement {n : Nat} {check : Bool} {known : Option Nat} {v : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (descriptors : store.host.closureDescriptors = tables.descriptors)
    (object : SpecObjectRel am w v) (step : Spec.release h v check known = .ok h') :
    (hosting.wrap (.dec n check known) f).invoke store [objectArg w] = f.invoke store [objectArg w] :=
  wrap_invoke (op := .dec n check known) rel ⟨descriptors, w, v, h', rfl, object, step⟩

theorem wrap_delete {v : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (object : SpecObjectRel am w v) (step : specDel h v = .ok h') :
    (hosting.wrap (.delete) f).invoke store [objectArg w] = f.invoke store [objectArg w] :=
  wrap_invoke (op := .delete) rel ⟨w, v, h', rfl, object, step⟩

theorem wrap_box {result : AbiKind} {c : ConcreteValue} {x : Spec.ScalarValue .bits32} (scalar : SpecValueRel am c (.scalar x)) :
    (hosting.wrap (.box (scalarKind x.type).abiKind result) f).invoke store [physicalOfLane c.toLaneValue] =
      f.invoke store [physicalOfLane c.toLaneValue] :=
  wrap_invoke (op := .box (scalarKind x.type).abiKind result) rel ⟨c, x, rfl, scalar, rfl⟩

theorem wrap_cacheSet {name : Lean.Name} {kind : AbiKind} (fine : Fine tables h am store args (.cacheSet name kind)) :
    (hosting.wrap (.cacheSet name kind) f).invoke store args = f.invoke store args :=
  wrap_invoke (op := .cacheSet name kind) rel fine

/-- A test of a live source closure against one candidate is not refused, whether it matches or not. With reuse no
projection may be pending, and the source must be able to take the captures. -/
theorem wrap_closureMatches {fn f' : Lean.Name} {arity arity' fixed : Nat} {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {captures : Array (Spec.Value .bits32)}
    (dispatch : store.host.closureDispatch = tables.dispatch)
    (descriptors : store.host.closureDescriptors = tables.descriptors)
    (val : SpecValueRel am (.word32 w) (.object (.heap l)))
    (live : Spec.live h l = .ok c) (shape : c.object = .closure f' arity' captures)
    (free : hosting = .frontier ∨ (store.host.closureRemaining = 0 ∧ Takeable h l c arity' captures))
    (fits : hosting.Fits tables) :
    (hosting.wrap (.closureMatches fn arity fixed) f).invoke store [objectArg w] = f.invoke store [objectArg w] := by
  rcases free with rfl | ⟨idle, takes⟩
  · rfl
  · exact wrap_invoke (op := .closureMatches fn arity fixed) rel
      ⟨idle, dispatch, descriptors, w, l, c, f', arity', captures, rfl, val, live, shape, takes⟩ fun _ => fits

/-- A projection from the application in progress is not refused. The closure itself need not be live any more: the
match has taken its captures, and they are what the source still holds. With reuse a projection must be pending, and
the block must still have the captures. -/
theorem wrap_closureProj {fn : Lean.Name} {arity fixed i : Nat} {kind : AbiKind} {app : ClosureApplication}
    {xs : Array (Spec.Value .bits32)} {lane : LaneValue}
    (current : store.host.closureApplication? = some app)
    (held : Captures am app.captureKinds xs app.captures)
    (ready : hosting = .frontier ∨ (store.host.closureRemaining ≠ 0 ∧
      app.Ready store.host.runtime.heap store.host.runtime.heap.released))
    (read : app.project app.object fn arity fixed i kind = .ok lane) :
    (hosting.wrap (.closureProj fn arity fixed i kind) f).invoke store [objectArg app.object] =
      f.invoke store [objectArg app.object] := by
  rcases ready with rfl | ⟨pending, ready⟩
  · rfl
  · exact wrap_invoke (op := .closureProj fn arity fixed i kind) rel ⟨app, xs, lane, current, rfl, held, pending, ready, read⟩

/-- The operations without a condition on their arguments. -/
def quiet : RuntimeOp → Bool
  | .literal .. | .allocCtor .. => true
  | _ => false

theorem wrap_quiet (shape : quiet op = true) : (hosting.wrap op f).invoke store args = f.invoke store args := by
  refine wrap_invoke rel ?_ ?_ <;> cases op <;> first | trivial | nofun

end Calls

/-- A call returns only if the guard has accepted it. -/
theorem wrap_returns {guard : CallGuard} {values : List Wasm.Value} {out : Wasm.Store Host}
    (ran : ((lists guard).wrap op f).invoke store args = .Return values out) :
    guard.test op store args = true ∧ f.invoke store args = .Return values out := by
  simp only [wrap, CallGuard.wrap] at ran
  split at ran
  · next ok => exact ⟨ok, ran⟩
  · cases ran

open Classical in
/-- With the strict guard, a call that returns was justified. -/
theorem justified_of_returns {values : List Wasm.Value} {out : Wasm.Store Host}
    (ran : ((lists .strict).wrap op f).invoke store args = .Return values out) :
    Justified op store args ∧ f.invoke store args = .Return values out := by
  obtain ⟨ok, ran⟩ := wrap_returns ran
  exact ⟨of_decide_eq_true ok, ran⟩

open Classical in
/-- With the guard `strictIn fits`, a call that returns was justified in this sense. -/
theorem justifiedIn_of_returns {fits : ClosureTables → Prop} {values : List Wasm.Value} {out : Wasm.Store Host}
    (ran : ((lists (.strictIn fits)).wrap op f).invoke store args = .Return values out) :
    JustifiedIn fits op store args ∧ f.invoke store args = .Return values out :=
  have ⟨ok, ran⟩ := wrap_returns ran
  ⟨of_decide_eq_true ok, ran⟩

/-- A justified test of a closure has a live source closure behind its argument, with the tables of the store. No
projection is pending, and the source can take the captures. -/
theorem _root_.FirTalos.Concrete.Justified.closure {fn : Lean.Name} {arity fixed : Nat}
    (ok : Justified (.closureMatches fn arity fixed) store args) :
    ∃ tables h am, MemRel true tables h store.host.runtime.heap am ∧
      store.host.closureRemaining = 0 ∧
      store.host.closureDispatch = tables.dispatch ∧ store.host.closureDescriptors = tables.descriptors ∧
      ∃ w l c, args = [objectArg w] ∧ SpecValueRel am (.word32 w) (.object (.heap l)) ∧ Spec.live h l = .ok c ∧
        ∃ f arity captures, c.object = .closure f arity captures ∧ Takeable h l c arity captures := by
  obtain ⟨tables, h, am, rel, idle, dispatch, descriptors, w, l, c, f, n, captures, eq, val, live, shape, takes⟩ := ok
  exact ⟨tables, h, am, rel, idle, dispatch, descriptors, w, l, c, eq, val, live, f, n, captures, shape, takes⟩

/-- A justified projection is one that is pending. It reads the application in progress, at its own object, and the
block still has the captures. -/
theorem _root_.FirTalos.Concrete.Justified.projection {fn : Lean.Name} {arity fixed i : Nat} {kind : AbiKind}
    (ok : Justified (.closureProj fn arity fixed i kind) store args) :
    ∃ app lane, store.host.closureApplication? = some app ∧ args = [objectArg app.object] ∧ store.host.closureRemaining ≠ 0 ∧
      app.Ready store.host.runtime.heap store.host.runtime.heap.released ∧ app.project app.object fn arity fixed i kind = .ok lane := by
  obtain ⟨_, _, _, _, app, _, lane, current, eq, _, pending, ready, read⟩ := ok
  exact ⟨app, lane, current, eq, pending, ready, read⟩

end Hosting

end FirTalos.Concrete

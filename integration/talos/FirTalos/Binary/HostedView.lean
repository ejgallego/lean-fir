module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedDirectCall
public import FirTalos.HostedReads
public import FirTalos.Binary.LinkerGetTag
public import FirTalos.Binary.LinkerIsShared
public import FirTalos.Binary.LinkerObjectProj
public import FirTalos.Binary.LinkerCall
public import FirTalos.ConcreteResidentMemory
public import FirTalos.Resident.FreeLists
import all FirTalos.HostedReads

/-!
# Hosted memory and linked memory

The linked module has data in memory that the hosted model does not have: the
table of the free lists, the panic report, and the link word and dead payload of
each released block. All other bytes are equal. So each source heap that explains
the hosted memory also explains the linked memory (`Mirrors.heapRel`).

A read of a live object therefore gives the same result in both memories. The
guard of the hosts says that the object is live.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

/-- Not in the private range below `start`, and not the link word or dead payload of a released block. -/
def Own (start : Nat) (blocks : ReleasedBlockIndex) (x : Nat) : Prop :=
  start ≤ x ∧ ∀ b ∈ blocks, x < b.address.value + headerAux3Offset ∨ b.address.value + b.bytes ≤ x

/-- The hosted memory `s` and the linked memory `t`. -/
structure Mirrors (start : Nat) (s t : MemoryState) : Prop where
  bytes : ∀ x, Own start s.released x → x < s.memory.size → t.memory[x]? = s.memory[x]?
  size : s.memory.size ≤ t.memory.size
  cursor : t.heapCursor = s.heapCursor
  frontier : t.FrontierInvariant
  low : ∀ x, x < start → ∀ v, s.memory[x]? = some v → v = 0
  aligned : start % 8 = 0
  least : ∀ b ∈ s.released, leastReusable ≤ b.bytes

theorem readByte_of_get {m m' : LinearMemory} {x : Nat} (same : m'[x]? = m[x]?) (lt : x < m.size) :
    m'.readByte x = m.readByte x := by
  simp only [LinearMemory.readByte, same, Array.getElem?_eq_getElem lt]

theorem word_zero {m : LinearMemory} {x : Nat} {v : UInt32} (read : m.readUInt32 x = .ok v)
    (zero : ∀ i, i < 4 → ∀ b, m[x + i]? = some b → b = 0) : v = 0 := by
  have byte {i : Nat} {b : UInt8} (lt : i < 4) (read : m.readByte (x + i) = .ok b) : b = 0 := by
    refine zero i lt b ?_
    simp only [LinearMemory.readByte] at read
    split at read
    · cases read; assumption
    · cases read
  simp only [LinearMemory.readUInt32, bind, Except.bind] at read
  split at read
  · cases read
  next a h =>
  split at read
  · cases read
  next b h' =>
  split at read
  · cases read
  next c h'' =>
  split at read
  · cases read
  next d h''' =>
  cases byte (i := 0) (by omega) h; cases byte (i := 1) (by omega) h'
  cases byte (i := 2) (by omega) h''; cases byte (i := 3) (by omega) h'''
  simp only [pure, Except.pure, Except.ok.injEq] at read
  rw [← read]; rfl

variable {start : Nat} {s t : MemoryState} {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}

/-- The hosted memory has no live object below `start`. -/
theorem Mirrors.above (view : Mirrors start s t) {a : Word32} {hdr : Header} (read : s.readLiveHeader a = .ok hdr) :
    start ≤ a.value := by
  obtain ⟨heap, raw, live, _⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  apply Nat.le_of_not_lt
  intro below
  have align : a.value % 8 = 0 := by
    unfold Word32.classify at heap
    split at heap
    · cases heap
    · split at heap
      · cases heap
      · split at heap
        · assumption
        · cases heap
  have := view.aligned
  simp only [Header.read, bind, Except.bind] at raw
  split at raw
  · cases raw
  split at raw
  · split at raw
    · cases raw
    next flags at_ =>
    have : flags = 0 := word_zero at_ fun i lt b got => view.low _ (by simp only [headerFlagsOffset]; omega) b got
    subst this
    repeat' split at raw
    all_goals cases raw
    simp at live
  · cases raw

theorem Mirrors.own (view : Mirrors start s t) (free : Blocks s.released h s am) {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {a : Word32} {hdr : Header} (cell : h[l]? = some c) (live : c.live = true) (map : am l = some a)
    (read : s.readLiveHeader a = .ok hdr) {x : Nat} (lo : a.value ≤ x) (hi : x < a.value + hdr.allocationBytes.toNat) :
    Own start s.released x := by
  refine ⟨Nat.le_trans (view.above read) lo, fun b mem => ?_⟩
  have := view.least b mem
  rcases free.live b mem l c a hdr cell live map read with apart | apart <;> dsimp only at apart
  · right; omega
  · left; omega

/-- A source heap that explains the hosted memory explains the linked memory. -/
theorem Mirrors.heapRel (view : Mirrors start s t) (rel : HeapRel tables h s am) (free : Blocks s.released h s am) :
    HeapRel tables h t am := by
  have kept {l c w} (cell : h[l]? = some c) (live : c.live = true) (map : am l = some w) :
      ∃ r, s.readLiveHeader w = .ok r ∧ t.readLiveHeader w = .ok r ∧ CellRel tables t am w c := by
    obtain ⟨w', map', _, rel'⟩ := rel.live l c cell live
    cases map.symm.trans map'
    have frame : ∀ r, s.readLiveHeader w = .ok r → ∀ x, w.value ≤ x → x < w.value + r.allocationBytes.toNat →
        t.memory.readByte x = s.memory.readByte x := by
      intro r read x lo hi
      have := (MemoryState.PrefixExtension.readLiveHeader_facts s w r read).2.2.2.2.2
      exact readByte_of_get (view.bytes x (view.own free cell live map read lo hi) (by omega)) (by omega)
    have next := rel'.of_bytes_eq (t := t) (AddrMap.Extends.refl _) (Nat.le_of_eq view.cursor.symm) view.size frame
    obtain ⟨r, read, _⟩ := rel'
    have least := (MemoryState.PrefixExtension.readLiveHeader_facts s w r read).2.2.2.1
    exact ⟨r, read, readLiveHeader_of_bytes_eq view.size read (fun x lo hi => frame r read x lo (by omega)), next⟩
  refine ⟨view.frontier, by rw [view.cursor]; exact rel.cursorPos, rel.domainBound, fun l c cell live => ?_, ?_⟩
  · obtain ⟨w, map, class_, _⟩ := rel.live l c cell live
    exact ⟨w, map, class_, (kept cell live map).choose_spec.2.2⟩
  · intro l₁ l₂ c₁ c₂ w₁ w₂ r₁ r₂ ne at₁ live₁ at₂ live₂ map₁ map₂ read₁ read₂
    obtain ⟨_, before₁, after₁, _⟩ := kept at₁ live₁ map₁
    obtain ⟨_, before₂, after₂, _⟩ := kept at₂ live₂ map₂
    cases read₁.symm.trans after₁
    cases read₂.symm.trans after₂
    exact rel.disjoint _ _ _ _ _ _ _ _ ne at₁ live₁ at₂ live₂ map₁ map₂ before₁ before₂

/-! ## Stores -/

open Wasm FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps Fir.Compiler.Primitives
open FirTalos.Resident.Reuse

/-- The part of the relation between the two stores that concerns the heap. The
global `g` of the linked module holds the end of the heap. -/
structure StoreView (start g : Nat) (a : Store Host) (b : Store Unit) : Prop where
  memory : ∃ t, ResidentMemoryRel t b.mem ∧ Mirrors start a.host.runtime.heap t
  lists : FreeLists b.mem a.host.runtime.heap.heapCursor a.host.runtime.heap.released
  frontier : b.globals.globals[g]? = some (.i32 (UInt32.ofNat a.host.runtime.heap.heapCursor))

/-- The store after a call that the guard refuses. -/
def refused (a : Store Host) : Store Host :=
  { a with host := { a.host with failure? := some (.runtime (ConcreteError.source (.malformed "unjustified call")).toTrap) } }

/-- What a read needs of the relation between the two stores. -/
structure Reading (R : Store Host → Store Unit → Prop) (ends : Store Host → Prop) (start g : Nat) : Prop where
  store : ∀ {a b}, R a b → StoreView start g a b
  clear : ∀ {a b}, R a b → R (clearFailure a) b
  /-- A call that the guard refuses is not a lack of memory. -/
  refusal : ∀ a, ¬ ends (refused a)

variable {V : Type} {m n : Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {k g : Nat} {imp : ImportDecl} {op : Fir.Wasm.RuntimeOp}
  {f : HostFn Host} {code : Program}

/-- A call of an imported function that returns. -/
theorem execOne_host {H : Type} {m : Module} {env : HostEnv H} {f : HostFn H} {imp : ImportDecl} {a a' : Store H} {s s' : Locals}
    {k fuel : Nat} (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some f)
    (done : execOne fuel m a s (.call k) env = .Fallthrough a' s') :
    ∃ vs, f.invoke a (s.values.take imp.params.length).reverse = .Return vs a' ∧
      s' = { s with values := vs.take imp.results.length ++ s.values.drop imp.params.length } := by
  cases fuel with
  | zero => rw [execOne.eq_def] at done; cases done
  | succ fuel =>
    rw [execOne_call_eq] at done
    split at done
    case h_1 ran =>
      cases done
      simp only [run, imported, host] at ran
      split at ran
      · next invoked => cases ran; exact ⟨_, invoked, rfl⟩
      all_goals cases ran
    all_goals cases done

theorem execOne_host_eq {H : Type} {m : Module} {env : HostEnv H} {f : HostFn H} {imp : ImportDecl} {a a' : Store H} {s : Locals}
    {k : Nat} {vs : List Value} (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some f)
    (invoked : f.invoke a (s.values.take imp.params.length).reverse = .Return vs a') :
    execOne 1 m a s (.call k) env = .Fallthrough a' { s with values := vs.take imp.results.length ++ s.values.drop imp.params.length } := by
  rw [execOne_call_eq]
  simp only [run, imported, host, invoked]

theorem execOne_host_trap {H : Type} {m : Module} {env : HostEnv H} {f : HostFn H} {imp : ImportDecl} {a a' : Store H} {s : Locals}
    {k fuel : Nat} {msg : String} (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some f)
    (done : execOne fuel m a s (.call k) env = .Trap a' msg) :
    f.invoke a (s.values.take imp.params.length).reverse = .Trap a' msg := by
  cases fuel with
  | zero => rw [execOne.eq_def] at done; cases done
  | succ fuel =>
    rw [execOne_call_eq] at done
    split at done
    case h_2 ran =>
      cases done
      simp only [run, imported, host] at ran
      split at ran
      case h_2 invoked => cases ran; exact invoked
      all_goals cases ran
    all_goals cases done

/-- The same host with `f` at the import `k`. -/
def withHost (env : HostEnv Host) (k : Nat) (f : HostFn Host) : HostEnv Host := { env with funcs := env.funcs.set k f }

theorem withHost_at {f' : HostFn Host} (host : env.funcs[k]? = some f') : (withHost env k f).funcs[k]? = some f := by
  have lt := (List.getElem?_eq_some_iff.mp host).1
  simp [withHost, lt]

/-- A host function that returns on each justified call, changes nothing, and gives
the same result in each memory that the source heap explains. -/
def Pure (op : Fir.Wasm.RuntimeOp) (f : HostFn Host) : Prop :=
  ∀ {tables h am} {a : Store Host} {t : MemoryState} {args : List Value},
    HeapRel tables h a.host.runtime.heap am → HeapRel tables h t am → Fine tables h am a args op →
    ∃ vs, f.invoke a args = .Return vs (clearFailure a) ∧
      f.invoke (replaceHeap a t) args = .Return vs (clearFailure (replaceHeap a t))

/-- The strict guard stops a call only if it is not justified. -/
theorem strict_trap {a a' : Store Host} {args : List Value} {msg : String}
    (ran : (CallGuard.strict.wrap op f).invoke a args = .Trap a' msg) :
    a' = refused a ∨ Justified op a args ∧ f.invoke a args = .Trap a' msg := by
  simp only [CallGuard.wrap] at ran
  split at ran
  · next ok => exact .inr ⟨@of_decide_eq_true _ (Classical.propDecidable _) ok, ran⟩
  · cases ran; exact .inl rfl

theorem strict_return {a a' : Store Host} {args vs : List Value}
    (ran : (CallGuard.strict.wrap op f).invoke a args = .Return vs a') :
    Justified op a args ∧ f.invoke a args = .Return vs a' := by
  simp only [CallGuard.wrap] at ran
  split at ran
  · next ok => exact ⟨@of_decide_eq_true _ (Classical.propDecidable _) ok, ran⟩
  · cases ran

/-- A read. Its helper is proved for two stores with the same memory. The guarded
host of the general simulation lets it run on the linked memory as well. -/
theorem operation_read (reads : Pure op f) (reading : Reading R ends start g)
    (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some (CallGuard.strict.wrap op f))
    (helper : ∀ {R₀ : Store Host → Store Unit → Prop}, (∀ {a b}, R₀ a b → ResidentMemoryRel a.host.runtime.heap b.mem) →
      (∀ {a b}, R₀ a b → R₀ (clearFailure a) b) →
      Operation m n (withHost env k f) R₀ view full (fun _ => False) z k code) :
    Operation m n env R view full ends z k code where
  returns {a a' b s s' t fuel} rel more done := by
    obtain ⟨vs, invoked, rfl⟩ := execOne_host imported host done
    obtain ⟨⟨tables, h, am, mem, fine⟩, raw⟩ := strict_return invoked
    obtain ⟨u, same, mirrors⟩ := (reading.store rel).memory
    obtain ⟨_, first, again⟩ := reads mem.1 (mirrors.heapRel mem.1 mem.2.blocks) fine
    cases first.symm.trans raw
    have op := helper (R₀ := fun x y => (x = replaceHeap a u ∨ x = clearFailure (replaceHeap a u)) ∧ y = b)
      (by rintro _ _ ⟨rfl | rfl, rfl⟩ <;> exact same) (by rintro _ _ ⟨rfl | rfl, rfl⟩ <;> exact ⟨.inr rfl, rfl⟩)
    refine (op.returns ⟨.inl rfl, rfl⟩ more (execOne_host_eq imported (withHost_at host) again)).imp ?_ id
    rintro ⟨b', t', ⟨_, rfl⟩, more', walk⟩
    exact ⟨b', t', reading.clear rel, more', walk⟩
  traps _ _ done ended := by
    rcases strict_trap (execOne_host_trap imported host done) with rfl | ⟨⟨tables, h, am, mem, fine⟩, raw⟩
    · exact absurd ended (reading.refusal _)
    · obtain ⟨_, first, _⟩ := reads mem.1 mem.1 fine
      cases first.symm.trans raw

/-! ## The reads -/

theorem objectRel_unique {am : AddrMap} {x y : Word32} {v : Spec.Value .bits32} (p : SpecObjectRel am x v)
    (q : SpecObjectRel am y v) : x = y := by
  cases p with
  | tagged => cases q; rfl
  | erased => cases q; rfl
  | heap l a at_ _ => cases q with | heap _ b at' _ => exact Option.some.inj (at_.symm.trans at')

theorem pure_objectProj {i : Nat} {kind : Fir.Wasm.AbiKind} : Pure (.objectProj i kind) (objectProjFn i) := by
  rintro tables h am a t _ rel rel' ⟨w, v, c, x, rfl, val, ctor, field⟩
  obtain ⟨r, read, obj, _⟩ := rel.oproj val ctor field
  obtain ⟨r', read', obj', _⟩ := rel'.oproj val ctor field
  cases objectRel_unique obj obj'
  refine Exists.intro [.i32 (UInt32.ofNat r.value)] (And.intro ?_ ?_)
  · simp only [objectProjFn, objectProjStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, read]
  · simp only [objectProjFn, objectProjStep, objectArg, clearFailure, replaceHeap, Word32.ofUInt32_ofNat_value, read']

theorem pure_usizeProj {i : Nat} : Pure (.usizeProj i) (usizeProjFn i) := by
  rintro tables h am a t _ rel rel' ⟨w, v, c, j, u, rfl, val, ctor, slot, field⟩
  have read := (rel.uproj val ctor slot field).1
  have read' := (rel'.uproj val ctor slot field).1
  refine Exists.intro [.i32 (UInt32.ofBitVec u)] (And.intro ?_ ?_)
  · simp only [usizeProjFn, usizeProjStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, read]
  · simp only [usizeProjFn, usizeProjStep, objectArg, clearFailure, replaceHeap, Word32.ofUInt32_ofNat_value, read']

theorem pure_isShared : Pure .isShared isSharedFn := by
  rintro tables h am a t _ rel rel' ⟨w, l, c, rfl, val, live⟩
  have read := rel.isShared val live
  have read' := rel'.isShared val live
  refine Exists.intro [.i32 (UInt32.ofNat (if (Spec.stickyRcPolicy .bits32).choose c then (0 : UInt8) else 1).toNat)] (And.intro ?_ ?_)
  · simp only [isSharedFn, isSharedStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, read]
  · simp only [isSharedFn, isSharedStep, objectArg, clearFailure, replaceHeap, Word32.ofUInt32_ofNat_value, read']

theorem pure_unbox {t : ScalarType} : Pure (.unbox (scalarKind t).abiKind) (unboxFn (scalarKind t)) := by
  rintro tables h am a u _ rel rel' ⟨w, v, t', x, rfl, val, kind, ok, _⟩
  have : t' = t := by cases t <;> cases t' <;> first | rfl | cases kind
  subst this
  have read := rel.unbox val ok
  have read' := rel'.unbox val ok
  refine Exists.intro [physicalOfLane (boxInput x).lane] (And.intro ?_ ?_)
  · simp only [unboxFn, unboxStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, read]
  · simp only [unboxFn, unboxStep, objectArg, clearFailure, replaceHeap, Word32.ofUInt32_ofNat_value, read']

open private scalar_invoke from FirTalos.HostedReads

theorem pure_scalarProj {i off : Nat} {ty : ScalarType} :
    Pure (.scalarProj i off (scalarKind ty).abiKind) (scalarProjFn i off (scalarKind ty).abiKind) := by
  rintro tables h am a u _ rel rel' ⟨w, v, c, t', x, rfl, val, ctor, kind, ok⟩
  have : t' = ty := by cases ty <;> cases t' <;> first | rfl | cases kind
  subst this
  obtain ⟨cv, read, obj⟩ := rel.sproj val ctor ok
  obtain ⟨cv', read', obj'⟩ := rel'.sproj val ctor ok
  have : cv = cv' := by cases obj <;> cases obj' <;> rfl
  subst this
  exact ⟨_, scalar_invoke read, scalar_invoke (initial := replaceHeap a u) read'⟩

theorem pure_getTag : Pure .getTag getTagFn := by
  rintro tables h am a u _ rel rel' ⟨w, v, n, rfl, val, object, ok⟩
  have read := (FirTalos.HostedSteps.HeapRel.readTag_of_discriminator rel (val.toObjectRel object) ok).1
  have read' := (FirTalos.HostedSteps.HeapRel.readTag_of_discriminator rel' (val.toObjectRel object) ok).1
  refine Exists.intro [.i64 (UInt64.ofNat n)] (And.intro ?_ ?_)
  · simp only [getTagFn, getTagStep, objectArg, clearFailure, Word32.ofUInt32_ofNat_value, read]
  · simp only [getTagFn, getTagStep, objectArg, clearFailure, replaceHeap, Word32.ofUInt32_ofNat_value, read']

/-! ## The operations -/

open Fir.Wasm.Emit.ResidentRuntime (objectProjectionFunction usizeProjectionFunction)

theorem operation_isShared_linked {i : Nat} {sm : Fir.Wasm.Module} {g' : Wasm.Function}
    (reading : Reading R ends start g) (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm Fir.Wasm.Emit.ResidentRuntime.isSharedFunction = .ok g') (found : n.funcs[i]? = some g') (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.isShared) (isSharedFn))) :
    Operation m n env R view full ends z k [.call i] :=
  operation_read pure_isShared reading imported host fun memory clear =>
    operation_isShared memory clear (fun _ _ no => no) closed emitted adapted found imported one (withHost_at host)

theorem operation_objectProj_linked {i index : Nat} {result : Fir.Wasm.AbiKind} {sm : Fir.Wasm.Module} {f' : Fir.Wasm.Function} {g' : Wasm.Function}
    (reading : Reading R ends start g) (closed : n.imports = []) (emitted : Emitted n)
    (function : objectProjectionFunction index result = .ok f') (adapted : FirTalos.function sm f' = .ok g')
    (found : n.funcs[i]? = some g') (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.objectProj index result) (objectProjFn index))) :
    Operation m n env R view full ends z k [.call i] :=
  operation_read pure_objectProj reading imported host fun memory clear =>
    operation_objectProj memory clear (fun _ _ no => no) closed emitted function adapted found imported one (withHost_at host)

theorem operation_usizeProj_linked {i index : Nat} {sm : Fir.Wasm.Module} {f' : Fir.Wasm.Function} {g' : Wasm.Function}
    (reading : Reading R ends start g) (closed : n.imports = []) (emitted : Emitted n)
    (function : usizeProjectionFunction index = .ok f') (adapted : FirTalos.function sm f' = .ok g')
    (found : n.funcs[i]? = some g') (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.usizeProj index) (usizeProjFn index))) :
    Operation m n env R view full ends z k [.call i] :=
  operation_read pure_usizeProj reading imported host fun memory clear =>
    operation_usizeProj memory clear (fun _ _ no => no) closed emitted function adapted found imported one (withHost_at host)

theorem operation_getTag_linked {i : Nat} {sm : Fir.Wasm.Module} {g' : Wasm.Function}
    (reading : Reading R ends start g) (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm Fir.Wasm.Emit.ResidentRuntime.getTagFunction = .ok g') (found : n.funcs[i]? = some g') (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.getTag) (getTagFn))) :
    Operation m n env R view full ends z k [.call i] :=
  operation_read pure_getTag reading imported host fun memory clear =>
    operation_getTag_call memory clear (fun _ _ no => no) closed emitted adapted found imported one (withHost_at host)

theorem operation_getTag_inline_linked {i objIdx resIdx : Nat} {sm : Fir.Wasm.Module} {g' : Wasm.Function}
    (reading : Reading R ends start g) (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm Fir.Wasm.Emit.ResidentRuntime.getTagFunction = .ok g') (found : n.funcs[i]? = some g') (imported : m.imports[k]? = some imp) (params : imp.params.length = 1) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.getTag) (getTagFn)))
    (objGe : z.own ≤ objIdx) (objLt : objIdx < z.own + z.extra) (resGe : z.own ≤ resIdx) (resLt : resIdx < z.own + z.extra) :
    Operation m n env R view full ends z k (getTagInlineProgram objIdx resIdx i) :=
  operation_read pure_getTag reading imported host fun memory clear =>
    operation_getTag_inline memory clear (fun _ _ no => no) closed emitted adapted found imported params one (withHost_at host) objGe objLt resGe resLt

end FirTalos.Linking

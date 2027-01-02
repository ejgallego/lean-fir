module

public import FirTalos.Binary.HostedMark
public import FirTalos.Binary.HostedAgrees
public import FirTalos.Binary.CacheInstalled
import all FirTalos.Binary.LinkerCacheSet
import all FirTalos.Binary.HostedAgrees

/-!
# The cache operation for objects

The host marks the graph of the constant and records its value. The helper marks the same graph in the linked memory. It may also
move the floor, a global of the linked module that no part of the program reads. `Floating` says that the relation leaves this
global free.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Concrete.ResidentAllocator FirTalos.ExecSteps FirTalos.ResidentMark
open private decodePhysicalLane_objectLike from FirTalos.Binary.LinkerCacheSet
open private Mirrors.canonical from FirTalos.Binary.HostedAgrees

/-- The store with a new value in the floor, if there is one. -/
def withFloor (floor : Option Nat) (v : UInt32) (b : Store Unit) : Store Unit :=
  match floor with
  | none => b
  | some x => { b with globals := { globals := b.globals.globals.set x (.i32 v) } }

/-- The floor is a global of the linked module, and the relation says nothing about its value. -/
def Floating (R : Store Host → Store Unit → Prop) (floor : Option Nat) : Prop :=
  (∀ x, floor = some x → ∀ {a b}, R a b → ∃ old, b.globals.globals[x]? = some old) ∧ ∀ {a b} v, R a b → R a (withFloor floor v b)

/-- What the helper does: it returns its argument, marks the graph, and moves the floor to the frontier. -/
def Stores (tables : ClosureTables) (n : Wasm.Module) (i g : Nat) (floor : Option Nat) : Prop :=
  ∀ {s t : MemoryState} {b : Store Unit} {bits front : UInt32} {tail : List Value},
    b.globals.globals[g]? = some (.i32 front) → ValidAlignedFrontier front →
    (∀ x, floor = some x → ∃ old, b.globals.globals[x]? = some old) → ResidentMemoryRel s b.mem → Marks tables s (Word32.ofUInt32 bits) t →
    TerminatesWith {} n i b (.i32 bits :: tail) fun final values => values = .i32 bits :: tail ∧
      ∃ mem, final = withFloor floor front { b with mem := mem } ∧ Held b t mem

variable {start g i k : Nat} {V : Type} {m n : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {z : Shape} {imp : ImportDecl} {name : Name} {kind : AbiKind} {floor : Option Nat}

theorem objectRel_of_value {am : AddrMap} {w : Word32} {v : Spec.Value .bits32} (val : SpecValueRel am (.word32 w) v)
    (object : ∀ x, v ≠ .scalar x) : SpecObjectRel am w v := by
  cases val with
  | tagged p b => exact .tagged p b
  | heap l w map heap => exact .heap l w map heap
  | erased => exact .erased
  | _ => exact absurd rfl (object _)

/-- The write of a justified object constant: the graph is marked, and only the record can fail. -/
theorem writeGlobal_object {a : ConcreteRuntimeState} {w : Word32} {t : MemoryState} {ds : ClosureDescriptorTable}
    (object : kind.isObjectLike = true) (marked : markPersistent a.heap w ds = .ok t) :
    a.writeGlobal name kind (.word32 w) ds = (a.globals.write name kind (.word32 w)).map fun gs => { a with heap := t, globals := gs } := by
  have persist : persistGlobalValue a.heap kind (.word32 w) ds = .ok t := by
    rw [← marked]; cases kind <;> first | rfl | cases object
  simp only [ConcreteRuntimeState.writeGlobal, persist, bind, Except.bind, pure, Except.pure]
  cases a.globals.write name kind (.word32 w) <;> rfl

theorem operation_cacheSet_object_linked {ds : ClosureDescriptorTable} (object : kind.isObjectLike = true) (writing : Writing R HostedExhausted start g)
    (recording : Recording R) (floating : Floating R floor) (low : ∀ {a b}, R a b → heapBase ≤ a.host.runtime.heap.heapCursor)
    (descriptors : ∀ {a b}, R a b → a.host.closureDescriptors = ds)
    (helper : ∀ {tables : ClosureTables}, ds = tables.descriptors → Stores tables n i g floor)
    (closed : n.imports = []) (emitted : Emitted n) {gf : Wasm.Function} (found : n.funcs[i]? = some gf)
    (imported : m.imports[k]? = some imp) (one : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.cacheSet name kind) (cacheSetFn name kind))) :
    Operation m n env R view full HostedExhausted z k [.call i] := by
  -- the argument is the word of an object, and both memories can be marked
  have call {a : Store Host} {b : Store Unit} {args : List Value} (rel : R a b) (ok : Justified (.cacheSet name kind) a args) :
      ∃ (bits : UInt32) (tables : ClosureTables) (u t t' : MemoryState), args = [.i32 bits] ∧ ds = tables.descriptors ∧
        decodePhysicalLane kind (.i32 bits) = .ok (.word32 (Word32.ofUInt32 bits)) ∧
        ResidentMemoryRel u b.mem ∧ Mirrors start a.host.runtime.heap u ∧ 0 < a.host.runtime.heap.heapCursor ∧
        markPersistent a.host.runtime.heap (Word32.ofUInt32 bits) a.host.closureDescriptors = .ok t ∧ Marks tables u (Word32.ofUInt32 bits) t' ∧
        Spares start a.host.runtime.heap.released a.host.runtime.heap t ∧ Spares start a.host.runtime.heap.released u t' ∧
        Shares (Mine start a.host.runtime.heap) t.memory t'.memory ∧ t'.FrontierInvariant := by
    obtain ⟨tables, h, am, mem, same, c, v, h', rfl, val, step, plain⟩ := ok
    have eq : ds = tables.descriptors := (descriptors rel).symm.trans same
    obtain ⟨u, res, mirrors⟩ := (writing.store rel).memory
    have plain := plain object
    obtain ⟨w, rfl⟩ : ∃ w, c = .word32 w := by cases val <;> first | exact ⟨_, rfl⟩ | exact absurd rfl (plain _)
    have obj := objectRel_of_value val plain
    have word := Word32.ofUInt32_ofNat_value w
    obtain ⟨t, t', ok, ok', _, spares, spares', shares, valid⟩ := mirrors.persist mem.1 mem.2.blocks obj step
    have rel' := mirrors.heapRel mem.1 mem.2.blocks
    have plain' := Mirrors.canonical mirrors mem.1 mem.2.blocks mem.2.headers
    have canonical : CanonicalHeaders h u am := by
      refine ⟨by rw [mirrors.cursor]; exact low rel, fun l c a hdr cell live map read => ⟨?_, (plain'.header l c a hdr cell live map read).2⟩⟩
      obtain ⟨old, readOld, _⟩ := mem.1.at_live cell live map
      exact Nat.le_trans writing.base (mirrors.above readOld)
    obtain ⟨_, again, marks, _⟩ := rel'.persist_marks canonical obj step
    cases ok'.symm.trans again
    refine ⟨UInt32.ofNat w.value, tables, u, t, t', rfl, eq, ?_, res, mirrors, mem.1.cursorPos, by rw [word, same]; exact ok, by rw [word]; exact marks,
      spares, spares', shares, valid⟩
    cases kind <;> first | rfl | cases object
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail rel ran
    obtain ⟨ok, raw⟩ := strict_return ran
    obtain ⟨bits, tables, u, t, t', rfl, eq, decoded, res, mirrors, pos, marked, marks, spares, spares', shares, valid⟩ := call rel ok
    refine .inl ?_
    change cacheSetStep name kind a [.i32 bits] = _ at raw
    unfold cacheSetStep at raw
    simp only [decoded, clearFailure] at raw
    rw [writeGlobal_object object marked] at raw
    cases wrote : a.host.runtime.globals.write name kind (.word32 (Word32.ofUInt32 bits)) with
    | error e => rw [wrote] at raw; cases raw
    | ok gs =>
      rw [wrote] at raw
      cases raw
      have store := writing.store rel
      have front := mirrors.cursor
      have run := helper eq (tail := tail) store.frontier (front ▸ validAlignedFrontier_of_frontierInvariant mirrors.frontier)
        (fun x is => floating.1 x is rel) res marks
      obtain ⟨N, run⟩ := run
      refine ⟨N, fun fuel le => ?_⟩
      obtain ⟨out, b', ran, rfl, mem, rfl, held⟩ := run fuel le
      refine ⟨_, _, ran, by simp [one], ?_⟩
      have view' := store.spared res mirrors pos spares spares' shares held.toResidentMemoryRel valid writing.base
      have next := writing.replace rel (spares.quiet spares' res held.toResidentMemoryRel held.tail) view'
      exact floating.2 _ (recording gs next)
  · intro a a' b args tail msg rel ran ended
    exfalso
    rcases strict_trap ran with rfl | ⟨ok, raw⟩
    · exact hostedExhausted_not_refused _ ended
    obtain ⟨bits, tables, u, t, t', rfl, eq, decoded, _, _, _, marked, _⟩ := call rel ok
    change cacheSetStep name kind a [.i32 bits] = _ at raw
    unfold cacheSetStep at raw
    simp only [decoded, clearFailure] at raw
    rw [writeGlobal_object object marked] at raw
    cases wrote : a.host.runtime.globals.write name kind (.word32 (Word32.ofUInt32 bits)) with
    | ok gs => rw [wrote] at raw; cases raw
    | error e =>
      obtain ⟨x, rfl⟩ := record_fails wrote
      rw [wrote] at raw
      cases raw
      rcases ended with ⟨_, eq⟩ | ⟨_, eq⟩ <;> simp [ConcreteError.toTrap] at eq

open Fir.Wasm.Emit.ResidentCache (cacheSetFunction markPersistentFunction markPersistentName)
open Fir.Wasm.Emit.ResidentAllocator (frontierName frontierFunction)

/-- The generated helper does what `Stores` asks for, with and without a floor. -/
theorem stores_of_emitted {sm : Fir.Wasm.Module} {tables : ClosureTables} {ordinal mark front : Nat} {f fMark : Fir.Wasm.Function}
    {gf gMark gFront : Wasm.Function} (object : kind.isObjectLike = true) (made : cacheSetFunction ordinal (.cacheSet name kind) floor = .ok f)
    (adapted : FirTalos.function sm f = .ok gf) (found : n.funcs[i]? = some gf) (closed : n.imports = [])
    (callMark : FirTalos.callIndex? sm (.declaration markPersistentName) = some mark) (madeMark : markPersistentFunction tables.descriptors = .ok fMark)
    (adaptedMark : FirTalos.function sm fMark = .ok gMark) (foundMark : n.funcs[mark]? = some gMark)
    (moves : floor ≠ none → FirTalos.callIndex? sm (.declaration frontierName) = some front ∧
      FirTalos.function sm (frontierFunction g) = .ok gFront ∧ n.funcs[front]? = some gFront) :
    Stores tables n i g floor := by
  intro s t b bits word tail at_ valid old res marks
  cases floor with
  | none =>
    exact cacheSet_object_runs object made adapted callMark madeMark adaptedMark (by rw [closed]; rfl) (by rw [closed]; exact found)
      (by rw [closed]; rfl) (by rw [closed]; exact foundMark) res marks
  | some x =>
    obtain ⟨callFront, adaptedFront, foundFront⟩ := moves (by simp)
    obtain ⟨old, there⟩ := old x rfl
    exact cacheSet_object_floor_runs object made adapted callMark callFront madeMark adaptedMark adaptedFront (by rw [closed]; rfl)
      (by rw [closed]; exact found) (by rw [closed]; rfl) (by rw [closed]; exact foundMark) (by rw [closed]; rfl) (by rw [closed]; exact foundFront)
      at_ valid there res marks

end FirTalos.Linking

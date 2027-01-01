module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.ResidentReferenceCount
public import FirTalos.ResidentArrayReads
import all Fir.Wasm.Emit.ResidentReferenceCount

@[expose] public section

set_option autoImplicit false

/-!
# The emitted increment does what the memory model does

FIR emits one function per increment operation and one more, `fir_inc_once`,
for the helpers. Here both are run. Whenever `incrementReference` succeeds the
function returns, and the two memories are again related.

The model writes back a whole header and the code only the count, so the
header words must be exact.
-/

namespace FirTalos.ResidentIncrement

open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ResidentArrayReads
open private u32 equalsConst incrementBody persistentBody liveHeapBody alignedHeapBody
  from Fir.Wasm.Emit.ResidentReferenceCount
open Fir.Wasm.Emit.ResidentReferenceCount (objectParam oldCountLocal checkedImmediateBody heapBody
  incrementOnceFunction)

variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
  {Q : Wasm.Assertion host} {st : Wasm.Store host} {amount : Nat} {check : Bool}

/-! ## The program -/

/-- Values without a count. -/
def leave (check : Bool) : Wasm.Program := if check then [.ret] else [.unreachable]

def store (count : Wasm.Program) : Wasm.Program :=
  [.localGet 0, .const 0, .add] ++ count ++ [.store32 (UInt32.ofNat headerRefCountOffset), .ret]

def update (amount : Nat) : Wasm.Program :=
  if amount ≤ stickyRefCountThreshold then
    [.const stickyRefCountThresholdU32, .localGet 1, .sub, .const (UInt32.ofNat amount), .ltU,
      .iff 0 0 (store [.const frozenRefCount]) (store [.localGet 1, .const (UInt32.ofNat amount), .add])]
  else store [.const frozenRefCount]

def ordinary (amount : Nat) : Wasm.Program :=
  [.localGet 0, .load32 (UInt32.ofNat (4 * 2)), .localSet 1, .const stickyRefCountThresholdU32, .localGet 1,
    .ltU, .iff 0 0 [.ret] (update amount)]

def permanent (check : Bool) : Wasm.Program :=
  [.localGet 0, .load32 (UInt32.ofNat (4 * 0)), .const Fir.Wasm.Concrete.ObjectKind.natural.code, .eq,
    .iff 0 0 [.localGet 0, .load32 (UInt32.ofNat (4 * 4)), .const promotedTagMarker, .eq,
      .iff 0 0 (leave check) [.ret]] [.ret]]

def alive (amount : Nat) (check : Bool) : Wasm.Program :=
  [.localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const persistentFlag, .and, .const persistentFlag, .eq,
    .iff 0 0 (permanent check) (ordinary amount)]

def aligned (amount : Nat) (check : Bool) : Wasm.Program :=
  [.localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and, .const liveFlag, .eq,
    .iff 0 0 (alive amount check) [.unreachable]]

def heap (amount : Nat) (check : Bool) : Wasm.Program :=
  [.localGet 0, .const 0, .eq, .iff 0 0 (leave check)
    [.localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and, .const 0, .eq,
      .iff 0 0 (aligned amount check) [.unreachable]]]

def program (amount : Nat) (check : Bool) : Wasm.Program :=
  [.localGet 0, .const 1, .and, .iff 0 0 (leave check) (heap amount check)]

set_option maxRecDepth 4000 in
theorem body_adapted {sm : Fir.Wasm.Module} {f : Function} {labels : List (Option Lean.FVarId)}
    (object : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0)
    (count : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) oldCountLocal = some 1) :
    FirTalos.instructions sm f labels
      [.localGet objectParam, .i32Const .uint32 1, .i32And,
        .ifElse (checkedImmediateBody check) (heapBody amount check)] = .ok (program amount check) := by
  by_cases small : amount ≤ 2147483647 <;> cases check <;>
    simp [small, program, heap, aligned, alive, permanent, ordinary, update, store, leave,
      checkedImmediateBody, heapBody, alignedHeapBody, liveHeapBody, persistentBody, incrementBody, equalsConst, u32,
      FirTalos.instructions, FirTalos.instruction, object, count, Bind.bind, Except.bind, pure, Except.pure,
      headerFlagsOffset, headerRefCountOffset, headerKindOffset, headerAux0Offset]

/-! ## Running it -/

/-- Every path ends in a return, so the enclosing blocks do not matter. -/
theorem wp_choose {c : UInt32} {vs : List Wasm.Value} {locals : Wasm.Locals} {yes no rest : Wasm.Program}
    {st' : Wasm.Store host} {out : List Wasm.Value} (done : Q (.Return st' out))
    (body : ∀ R : Wasm.Assertion host, R (.Return st' out) →
      Wasm.wp module (if c ≠ 0 then yes else no) R st { locals with values := vs } env) :
    Wasm.wp module (.iff 0 0 yes no :: rest) Q st { locals with values := .i32 c :: vs } env := by
  apply Wasm.wp_iff_cons rfl
  exact body _ done

/-- The store after an increment or a freeze. -/
theorem wp_store {hdr : Header} {a old new : UInt32} {count : Wasm.Program} (at_ : HeaderAt st.mem a hdr)
    (value : ∀ (R : Wasm.Assertion host) (vs : List Wasm.Value) (rest : Wasm.Program),
      Wasm.wp module rest R st ⟨[.i32 a], [.i32 old], .i32 new :: vs⟩ env →
      Wasm.wp module (count ++ rest) R st ⟨[.i32 a], [.i32 old], vs⟩ env)
    (done : Q (.Return { st with mem := st.mem.write32 (a + UInt32.ofNat headerRefCountOffset) new } [])) :
    Wasm.wp module (store count) Q st ⟨[.i32 a], [.i32 old], []⟩ env := by
  have bound := at_.bound
  unfold store
  rw [List.append_assoc]
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
    Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_add_cons]
  refine value _ _ _ ?_
  have small : (UInt32.ofNat headerRefCountOffset).toNat = 8 := rfl
  simp only [Wasm.wp_store32_cons, UInt32.zero_add, small]
  rw [ite_eq_right (by unfold headerBytes wasmPageBytes at bound; omega), Wasm.wp_ret_cons]
  exact done

/-- The count after an increment of an ordinary object. -/
def bumped (old : UInt32) (amount : Nat) : UInt32 :=
  if old.toNat + amount ≤ stickyRefCountThreshold then UInt32.ofNat (old.toNat + amount) else frozenRefCount

theorem wp_update {hdr : Header} {a old : UInt32} (at_ : HeaderAt st.mem a hdr)
    (counted : old.toNat ≤ stickyRefCountThreshold)
    (done : Q (.Return { st with
      mem := st.mem.write32 (a + UInt32.ofNat headerRefCountOffset) (bumped old amount) } [])) :
    Wasm.wp module (update amount) Q st ⟨[.i32 a], [.i32 old], []⟩ env := by
  have most : stickyRefCountThreshold = 2147483647 := rfl
  have mostWord : stickyRefCountThresholdU32.toNat = 2147483647 := rfl
  have frozen (R : Wasm.Assertion host) (big : ¬ old.toNat + amount ≤ stickyRefCountThreshold)
      (done : R (.Return { st with
        mem := st.mem.write32 (a + UInt32.ofNat headerRefCountOffset) (bumped old amount) } [])) :
      Wasm.wp module (store [.const frozenRefCount]) R st ⟨[.i32 a], [.i32 old], []⟩ env := by
    unfold bumped at done
    rw [ite_eq_right big] at done
    refine wp_store at_ (fun R vs rest next => ?_) done
    simpa using next
  unfold update
  by_cases small : amount ≤ stickyRefCountThreshold
  · have word : (UInt32.ofNat amount).toNat = amount :=
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
    rw [ite_eq_left small]
    have left : (stickyRefCountThresholdU32 - old).toNat = stickyRefCountThreshold - old.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, mostWord]; omega), mostWord, most]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.lt_irrefl,
      ite_false, Nat.sub_self, List.getElem?_cons_zero, Wasm.wp_sub_cons, Wasm.wp_ltU_cons]
    refine wp_choose (locals := ⟨[.i32 a], [.i32 old], []⟩) done fun R done => ?_
    by_cases big : old.toNat + amount ≤ stickyRefCountThreshold
    · rw [ite_eq_right (c := _ < _) (by rw [UInt32.lt_iff_toNat_lt, left, word]; omega), ite_eq_right (by decide)]
      unfold bumped at done
      rw [ite_eq_left big] at done
      refine wp_store at_ (fun R vs rest next => ?_) done
      have sum : UInt32.ofNat amount + old = UInt32.ofNat (old.toNat + amount) := by
        rw [UInt32.ofNat_add, UInt32.ofNat_toNat, UInt32.add_comm]
      simpa [Wasm.Locals.get, sum, UInt32.add_comm] using next
    · rw [ite_eq_left (c := _ < _) (by rw [UInt32.lt_iff_toNat_lt, left, word]; omega), ite_eq_left (by decide)]
      exact frozen R big done
  · rw [ite_eq_right small]
    exact frozen Q (by omega) done

/-- The store on the way out: only the count of an ordinary object changes. -/
def after (mem : Wasm.Mem) (a : UInt32) (hdr : Header) (amount : Nat) : Wasm.Mem :=
  if hdr.persistent || hdr.isFrozen then mem
  else mem.write32 (a + UInt32.ofNat headerRefCountOffset) (bumped hdr.refCount amount)

theorem wp_leave {locals : Wasm.Locals} (yes : check = true)
    (done : Q (.Return st locals.values)) : Wasm.wp module (leave check) Q st locals env := by
  rw [leave, ite_eq_left yes, Wasm.wp_ret_cons]
  exact done

/-- An aligned address with a live header. -/
theorem wp_heap {hdr : Header} {a : UInt32} (at_ : HeaderAt st.mem a hdr) (live : hdr.live = true)
    (nonzero : a ≠ 0) (even : a &&& UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) = 0)
    (plain : hdr.isPromotedTag = true → check = true)
    (done : Q (.Return { st with mem := after st.mem a hdr amount } [])) :
    Wasm.wp module (heap amount check) Q st ⟨[.i32 a], [.i32 0], []⟩ env := by
  have get (l : List Wasm.Value) : (⟨[.i32 a], [.i32 0], l⟩ : Wasm.Locals).get 0 = some (.i32 a) := rfl
  have flags : hdr.words[1]? = some hdr.flags := rfl
  have flagsLive : hdr.flags &&& liveFlag = liveFlag := by
    unfold Header.flags; rw [live]; cases hdr.persistent <;> decide
  unfold heap
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  refine wp_choose (locals := ⟨[.i32 a], [.i32 0], []⟩) done fun R done => ?_
  rw [ite_eq_right (c := a = 0) nonzero, ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, even]
  simp only [Wasm.wp_eq_cons, ite_true]
  refine wp_choose (locals := ⟨[.i32 a], [.i32 0], []⟩) done fun R done => ?_
  rw [ite_eq_left (by decide)]
  unfold aligned
  refine wp_field (locals := ⟨[.i32 a], [.i32 0], []⟩) (vs := []) at_ rfl flags ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, flagsLive]
  simp only [Wasm.wp_eq_cons, ite_true]
  refine wp_choose (locals := ⟨[.i32 a], [.i32 0], []⟩) done fun R done => ?_
  rw [ite_eq_left (by decide)]
  unfold alive
  refine wp_field (locals := ⟨[.i32 a], [.i32 0], []⟩) (vs := []) at_ rfl flags ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases per : hdr.persistent with
  | true =>
    have flagsPer : persistentFlag &&& hdr.flags = persistentFlag := by
      unfold Header.flags; rw [live, per]; decide
    have same : after st.mem a hdr amount = st.mem := by simp [after, per]
    rw [same] at done
    rw [flagsPer]
    simp only [Wasm.wp_eq_cons, ite_true]
    refine wp_choose (locals := ⟨[.i32 a], [.i32 0], []⟩) done fun R done => ?_
    rw [ite_eq_left (by decide)]
    unfold permanent
    refine wp_field (i := 0) (locals := ⟨[.i32 a], [.i32 0], []⟩) (vs := []) at_ rfl rfl ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
    refine wp_choose (locals := ⟨[.i32 a], [.i32 0], []⟩) done fun R done => ?_
    by_cases natural : hdr.kind.code = Fir.Wasm.Concrete.ObjectKind.natural.code
    · rw [ite_eq_left (c := _ = _) natural, ite_eq_left (by decide)]
      refine wp_field (i := 4) (locals := ⟨[.i32 a], [.i32 0], []⟩) (vs := []) at_ rfl rfl ?_
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
      refine wp_choose (locals := ⟨[.i32 a], [.i32 0], []⟩) done fun R done => ?_
      by_cases marker : hdr.aux0 = promotedTagMarker
      · rw [ite_eq_left (c := _ = _) marker, ite_eq_left (by decide)]
        refine wp_leave (plain ?_) done
        have kind : hdr.kind = .natural := by
          cases k : hdr.kind <;> rw [k] at natural
          all_goals exact absurd natural (by decide)
        simp only [Header.isPromotedTag, kind, per, marker]
        decide
      · rw [ite_eq_right (c := _ = _) marker, ite_eq_right (by decide), Wasm.wp_ret_cons]
        exact done
    · rw [ite_eq_right (c := _ = _) natural, ite_eq_right (by decide), Wasm.wp_ret_cons]
      exact done
  | false =>
    have flagsPer : persistentFlag &&& hdr.flags = 0 := by
      unfold Header.flags; rw [live, per]; decide
    rw [flagsPer]
    simp only [Wasm.wp_eq_cons]
    rw [ite_eq_right (c := (0 : UInt32) = persistentFlag) (by decide)]
    refine wp_choose (locals := ⟨[.i32 a], [.i32 0], []⟩) done fun R done => ?_
    rw [ite_eq_right (by decide)]
    unfold ordinary
    refine wp_field (i := 2) (locals := ⟨[.i32 a], [.i32 0], []⟩) (vs := []) at_ rfl rfl ?_
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton, Nat.lt_irrefl, ite_false,
      Nat.sub_self, List.set_cons_zero, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.getElem?_cons_zero, Wasm.wp_ltU_cons, Nat.reduceAdd, Nat.reduceLT, ite_true]
    refine wp_choose (locals := ⟨[.i32 a], [.i32 hdr.refCount], []⟩) done fun R done => ?_
    have mostWord : stickyRefCountThresholdU32.toNat = stickyRefCountThreshold := rfl
    by_cases frozen : stickyRefCountThreshold < hdr.refCount.toNat
    · rw [ite_eq_left (c := _ < _) (by rw [UInt32.lt_iff_toNat_lt, mostWord]; exact frozen),
        ite_eq_left (by decide), Wasm.wp_ret_cons]
      have same : after st.mem a hdr amount = st.mem := by
        rw [after, (Header.isFrozen_iff hdr).mpr frozen, Bool.or_true, ite_eq_left rfl]
      rw [same] at done
      exact done
    · rw [ite_eq_right (c := _ < _) (by rw [UInt32.lt_iff_toNat_lt, mostWord]; exact frozen),
        ite_eq_right (by decide)]
      refine wp_update at_ (by omega) ?_
      have thawed : hdr.isFrozen = false := Bool.eq_false_iff.mpr fun f => frozen ((Header.isFrozen_iff hdr).mp f)
      rw [after, per, thawed, Bool.or_false, ite_eq_right (by decide)] at done
      exact done

/-! ## The model's answer -/

/-- What the model does to a heap object, in one line. -/
theorem model_heap {s t : MemoryState} {a : Word32} {hdr : Header} (read : s.readLiveHeader a = .ok hdr)
    (run : incrementReference s a amount check = .ok t) :
    (hdr.isPromotedTag = true → check = true) ∧
    ((hdr.persistent || hdr.isFrozen) = true ∧ t = s ∨
      (hdr.persistent || hdr.isFrozen) = false ∧
        writeLiveHeader s a { hdr with refCount := bumped hdr.refCount amount } = .ok t) := by
  have heap := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).1
  unfold incrementReference at run
  simp only [heap, read, liftMemory, Bind.bind, Except.bind] at run
  by_cases tag : hdr.isPromotedTag = true
  · have per : hdr.persistent = true := by simp [Header.isPromotedTag] at tag; exact tag.1.2
    rw [ite_eq_left tag] at run
    cases check with
    | true => cases run; exact ⟨fun _ => rfl, .inl ⟨by simp [per], rfl⟩⟩
    | false => cases run
  · rw [ite_eq_right tag] at run
    refine ⟨fun yes => absurd yes tag, ?_⟩
    by_cases still : (hdr.persistent || hdr.isFrozen) = true
    · rw [ite_eq_left still] at run
      cases run
      exact .inl ⟨still, rfl⟩
    · rw [ite_eq_right still] at run
      refine .inr ⟨by simpa using still, ?_⟩
      unfold bumped
      split at run
      · next fits => rw [ite_eq_left fits]; exact run
      · next big => rw [ite_eq_right big]; exact run

/-- The pages, and the bytes behind them, are the same. No load sees them before the memory grows. -/
structure SameTail (mem mem' : Wasm.Mem) : Prop where
  pages : mem'.pages = mem.pages
  bytes : ∀ x, mem.pages * wasmPageBytes ≤ x → mem'.bytes x = mem.bytes x

theorem SameTail.refl (mem : Wasm.Mem) : SameTail mem mem := ⟨rfl, fun _ _ => rfl⟩

theorem SameTail.write32 {mem : Wasm.Mem} {p v : UInt32} (inside : p.toNat + 4 ≤ mem.pages * wasmPageBytes) :
    SameTail mem (mem.write32 p v) := ⟨rfl, fun x out =>
  ResidentMemoryRel.bytes_write32_of_disjoint _ _ _ _ (.inr (by omega))⟩

theorem SameTail.trans {a b c : Wasm.Mem} (one : SameTail a b) (two : SameTail b c) : SameTail a c :=
  ⟨two.pages.trans one.pages, fun x out => (two.bytes x (by rw [one.pages]; exact out)).trans (one.bytes x out)⟩

theorem tail_after {s : MemoryState} {a : Word32} {hdr : Header} {mem : Wasm.Mem} (memory : ResidentMemoryRel s mem)
    (inside : a.value + headerBytes ≤ s.memory.size) (amount : Nat) : SameTail mem (after mem (UInt32.ofNat a.value) hdr amount) := by
  unfold after
  split
  · exact .refl _
  · refine .write32 ?_
    have small := memory.size_le
    have : headerBytes = 32 := rfl
    rw [← memory.size_eq, ← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' (by simp only [headerRefCountOffset]; omega)]
    simp only [headerRefCountOffset]; omega

theorem related_after {s t : MemoryState} {a : Word32} {hdr : Header} {mem : Wasm.Mem}
    (memory : ResidentMemoryRel s mem) (read : s.readLiveHeader a = .ok hdr)
    (exact_ : hdr.ExactWords s.memory a) (run : incrementReference s a amount check = .ok t) :
    ResidentMemoryRel t (after mem (UInt32.ofNat a.value) hdr amount) := by
  obtain ⟨_, _, _, minimum, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  rcases (model_heap read run).2 with ⟨still, rfl⟩ | ⟨moves, write⟩
  · simpa only [after, still, ite_true] using memory
  · simp only [after, moves, Bool.false_eq_true, ite_false]
    unfold writeLiveHeader at write
    cases w : ({ hdr with refCount := bumped hdr.refCount amount } : Header).write s.memory a with
    | error e => simp [w, liftMemory, Bind.bind, Except.bind] at write
    | ok result =>
      simp only [w, liftMemory, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at write
      subst write
      exact ResidentRelease.ResidentMemoryRel.writeHeaderRefCount memory exact_ (by omega) w

/-- A successful increment reads only its own live header. In particular
the other bytes of the input may belong to a payload that is still being
copied. The same branch proof serves both a whole related memory and this
partially initialized one. -/
theorem body_runs_of_header {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx : Nat} {s t : MemoryState}
    {a : Word32} {tail : List Wasm.Value}
    (shape : f.body = [.localGet objectParam, .i32Const .uint32 1, .i32And,
      .ifElse (checkedImmediateBody check) (heapBody amount check)])
    (signature : f.params = #[(objectParam, .tobject)] ∧ f.results = #[] ∧
      f.locals.toList.map (fun x => (x.1, x.2.valueType)) = [(oldCountLocal, .i32)])
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (run : incrementReference s a amount check = .ok t)
    {Post : Wasm.Mem → Prop}
    (unchanged : a.classify ≠ .heap → t = s → Post st.mem)
    (atHeap : ∀ hdr, s.readLiveHeader a = .ok hdr →
      HeaderAt st.mem (UInt32.ofNat a.value) hdr ∧
        Post (after st.mem (UInt32.ofNat a.value) hdr amount)) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => values = tail ∧ ∃ mem, final = { st with mem := mem } ∧ Post mem) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  obtain ⟨p, r, l⟩ := signature
  obtain ⟨kind, l, i32⟩ : ∃ kind, f.locals = #[(oldCountLocal, kind)] ∧ kind.valueType = .i32 := by
    obtain ⟨⟨v, kind⟩, one, eq⟩ := List.map_eq_singleton_iff.mp l
    obtain ⟨rfl, i32⟩ := Prod.mk.inj eq
    exact ⟨kind, Array.toList_inj.mp one, i32⟩
  have body : tf.body = program amount check ++ FirTalos.functionTerminal sm f := by
    refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
    rw [shape]
    exact body_adapted (by rw [p, l]; simp [FirTalos.findFVar?]) (by rw [p, l]; simp [FirTalos.findFVar?, objectParam, oldCountLocal])
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  have params : tf.params.length = 1 := by rw [paramsEq, p]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0] := by
    rw [localsEq, l]; simp [FirTalos.abiKind, i32, FirTalos.valueType, Wasm.ValueType.zero]
  have results : tf.results.length = 0 := by rw [resultsEq, r]; rfl
  have word : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  have finish (mem : Wasm.Mem) (post : Post mem) :
      FirTalos.Correctness.FunctionBodyPost tf (.i32 (UInt32.ofNat a.value) :: tail)
        (fun final values => values = tail ∧ ∃ mem, final = { st with mem := mem } ∧ Post mem)
        (.Return { st with mem := mem } []) := by
    simp only [FirTalos.Correctness.FunctionBodyPost, results, Wasm.Function.numParams, params, List.take_zero,
      List.nil_append, List.drop_succ_cons, List.drop_zero]
    exact ⟨trivial, mem, rfl, post⟩
  rw [body]
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [program, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
    Wasm.wp_and_cons]
  have odd : ((1 : UInt32) &&& UInt32.ofNat a.value) = if a.value % 2 = 1 then 1 else 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, word, Nat.and_comm]
    have : a.value &&& (1 : UInt32).toNat = a.value % 2 := Nat.and_two_pow_sub_one_eq_mod a.value 1
    rw [this]
    split <;> simp <;> omega
  have unfolded := run
  unfold incrementReference at unfolded
  cases class_ : a.classify with
  | immediate =>
    simp only [class_] at unfolded
    have is : a.value % 2 = 1 := by
      unfold Word32.classify at class_; split at class_ <;> try cases class_
      split at class_
      · assumption
      · split at class_ <;> cases class_
    cases c : check with
    | false => rw [c] at unfolded; cases unfolded
    | true =>
      rw [c] at unfolded; cases unfolded
      refine wp_choose (locals := ⟨[.i32 (UInt32.ofNat a.value)], [.i32 0], []⟩)
        (finish st.mem (unchanged (by rw [class_]; decide) rfl)) fun R done => ?_
      rw [odd, ite_eq_left (c := a.value % 2 = 1) is, ite_eq_left (by decide)]
      exact wp_leave rfl done
  | sentinel =>
    simp only [class_] at unfolded
    have is : a.value = 0 := by
      unfold Word32.classify at class_; split at class_
      · assumption
      · split at class_ <;> try cases class_
        split at class_ <;> cases class_
    cases c : check with
    | false => rw [c] at unfolded; cases unfolded
    | true =>
      rw [c] at unfolded; cases unfolded
      refine wp_choose (locals := ⟨[.i32 (UInt32.ofNat a.value)], [.i32 0], []⟩)
        (finish st.mem (unchanged (by rw [class_]; decide) rfl)) fun R done => ?_
      rw [odd, ite_eq_right (c := a.value % 2 = 1) (by omega), ite_eq_right (by decide), is]
      simp only [heap, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
        List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      refine wp_choose (locals := ⟨[.i32 (UInt32.ofNat 0)], [.i32 0], []⟩) done fun R done => ?_
      rw [ite_eq_left (by decide)]
      exact wp_leave rfl done
  | invalid => simp only [class_] at unfolded; cases unfolded
  | heap =>
    simp only [class_] at unfolded
    cases read : s.readLiveHeader a with
    | error e => simp [read, liftMemory, Bind.bind, Except.bind] at unfolded
    | ok hdr =>
      have live := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).2.2.1
      have shape : a.value ≠ 0 ∧ a.value % 2 ≠ 1 ∧ a.value % 8 = 0 := by
        unfold Word32.classify at class_
        split at class_ <;> try cases class_
        split at class_ <;> try cases class_
        split at class_
        case isFalse => cases class_
        exact ⟨by assumption, by assumption, by assumption⟩
      refine wp_choose (locals := ⟨[.i32 (UInt32.ofNat a.value)], [.i32 0], []⟩)
        (finish _ (atHeap hdr read).2) fun R done => ?_
      rw [odd, ite_eq_right (c := a.value % 2 = 1) shape.2.1, ite_eq_right (by decide)]
      refine wp_heap (atHeap hdr read).1 live ?_ ?_ (model_heap read run).1 done
      · intro zero
        exact shape.1 (by rw [← word, zero]; rfl)
      · apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_and, word]
        exact (Nat.and_two_pow_sub_one_eq_mod a.value 3).trans shape.2.2

/-- Whenever the model's increment succeeds, a function with the increment
body returns nothing, and memory and model are related again. -/
theorem body_runs {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx : Nat} {s t : MemoryState}
    {a : Word32} {tail : List Wasm.Value}
    (shape : f.body = [.localGet objectParam, .i32Const .uint32 1, .i32And,
      .ifElse (checkedImmediateBody check) (heapBody amount check)])
    (signature : f.params = #[(objectParam, .tobject)] ∧ f.results = #[] ∧
      f.locals.toList.map (fun x => (x.1, x.2.valueType)) = [(oldCountLocal, .i32)])
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (canonical : ∀ hdr, s.readLiveHeader a = .ok hdr → hdr.ExactWords s.memory a)
    (run : incrementReference s a amount check = .ok t) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => values = tail ∧ ∃ mem, final = { st with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail st.mem mem) := by
  refine body_runs_of_header (Post := fun mem => ResidentMemoryRel t mem ∧ SameTail st.mem mem)
    shape signature adapted notImport found run ?_ ?_
  · rintro _ rfl
    exact ⟨memory, .refl _⟩
  · intro hdr read
    obtain ⟨_, _, _, minimum, _, inside⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
    exact ⟨headerAt memory (canonical hdr read) (by omega),
      related_after memory read (canonical hdr read) run,
      tail_after memory (by omega) amount⟩

/-- The function that FIR emits for one increment operation. -/
theorem increment_runs {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx ordinal : Nat}
    {s t : MemoryState} {a : Word32} {tail : List Wasm.Value}
    (emitted : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal amount check = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (canonical : ∀ hdr, s.readLiveHeader a = .ok hdr → hdr.ExactWords s.memory a)
    (run : incrementReference s a amount check = .ok t) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => values = tail ∧ ∃ mem, final = { st with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail st.mem mem) := by
  cases emitted
  exact body_runs rfl ⟨rfl, rfl, rfl⟩ adapted notImport found memory canonical run

/-- The same for a copy of the function in which the scratch local has another kind of the same machine type. -/
theorem increment_copy_runs {sm : Fir.Wasm.Module} {f e : Function} {tf : Wasm.Function} {idx ordinal : Nat}
    {s t : MemoryState} {a : Word32} {tail : List Wasm.Value}
    (emitted : Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction ordinal amount check = .ok f)
    (params : e.params = f.params) (results : e.results = f.results)
    (locals_ : e.locals.toList.map (fun x => (x.1, x.2.valueType)) = f.locals.toList.map fun x => (x.1, x.2.valueType)) (body : e.body = f.body)
    (adapted : FirTalos.function sm e = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (canonical : ∀ hdr, s.readLiveHeader a = .ok hdr → hdr.ExactWords s.memory a)
    (run : incrementReference s a amount check = .ok t) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => values = tail ∧ ∃ mem, final = { st with mem := mem } ∧ ResidentMemoryRel t mem ∧ SameTail st.mem mem) := by
  cases emitted
  exact body_runs body ⟨params, results, locals_⟩ adapted notImport found memory canonical run

/-- `fir_inc_once`, which the array helpers call. -/
abbrev once : Function := incrementOnceFunction

/-- Running it. -/
theorem incrementOnce_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {s t : MemoryState} {a : Word32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm once = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (canonical : ∀ hdr, s.readLiveHeader a = .ok hdr → hdr.ExactWords s.memory a)
    (run : incrementReference s a 1 true = .ok t) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => values = tail ∧ ∃ mem, final = { st with mem := mem } ∧ ResidentMemoryRel t mem) :=
  let ⟨N, runs⟩ := body_runs rfl ⟨rfl, rfl, rfl⟩ adapted notImport found memory canonical run
  ⟨N, fun fuel le =>
    let ⟨out, final, ran, same, mem, eq, rel, _⟩ := runs fuel le
    ⟨out, final, ran, same, mem, eq, rel⟩⟩

end FirTalos.ResidentIncrement

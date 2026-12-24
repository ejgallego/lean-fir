import Fir.Compiler.ArrayHost
import FirTalos.ConcreteResidentArray

set_option autoImplicit false

/-!
# The emitted array reads compute the host's answers

`table_hosts` is about a host written in Lean. Here the Wasm function that FIR
emits for an array read is run, and returns the same word as that host. The
memory is unchanged.
-/

namespace FirTalos.ResidentArrayReads

open Lean (FVarId)
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete
open Fir.Wasm.Emit (ResidentArray.usizeFunction)

variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
  {Q : Wasm.Assertion host} {st : Wasm.Store host} {locals : Wasm.Locals}
  {rest : Wasm.Program} {vs : List Wasm.Value}

/-! ## Adaptation in pieces -/

theorem instructions_append {sm : Fir.Wasm.Module} {f : Function} {labels : FirTalos.LabelContext}
    {xs ys : List Instruction} {a b : Wasm.Program}
    (left : FirTalos.instructions sm f labels xs = .ok a) (right : FirTalos.instructions sm f labels ys = .ok b) :
    FirTalos.instructions sm f labels (xs ++ ys) = .ok (a ++ b) := by
  induction xs generalizing a with
  | nil => simp [FirTalos.instructions, pure, Except.pure] at left; subst left; exact right
  | cons x xs ih =>
    simp only [FirTalos.instructions, List.cons_append, Bind.bind, Except.bind, pure, Except.pure] at left ⊢
    cases one : FirTalos.instruction sm f labels x with
    | error e => simp [one] at left
    | ok i =>
      cases more : FirTalos.instructions sm f labels xs with
      | error e => simp [one, more] at left
      | ok is =>
        simp only [one, more, Except.ok.injEq] at left ⊢
        subst left
        rw [ih more]
        rfl

/-! ## Checks -/

/-- The eight header words in linear memory. -/
structure HeaderAt (mem : Wasm.Mem) (a : UInt32) (hdr : Header) : Prop where
  bound : a.toNat + headerBytes ≤ mem.pages * wasmPageBytes
  word : ∀ (i : Nat) w, hdr.words[i]? = some w → mem.read32 (a + UInt32.ofNat (4 * i)) = w

theorem headerAt {s : MemoryState} {mem : Wasm.Mem} {a : Word32} {hdr : Header}
    (rel : ResidentMemoryRel s mem) (exact : hdr.ExactWords s.memory a)
    (bound : a.value + headerBytes ≤ s.memory.size) :
    HeaderAt mem (UInt32.ofNat a.value) hdr where
  bound := by
    rw [UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt), ← rel.size_eq]
    exact bound
  word i w at_ := by
    have lt : i < 8 := by simpa [Header.words] using (List.getElem?_eq_some_iff.mp at_).1
    have inside : a.value + 4 * i + 3 < s.memory.size := by
      unfold headerBytes at bound; omega
    have read := exact.wordAt i w at_
    rw [rel.readUInt32_eq_read32 inside] at read
    rw [← UInt32.ofNat_add]
    exact Except.ok.inj read

theorem wp_field {hdr : Header} {a w : UInt32} {x i : Nat} (at_ : HeaderAt st.mem a hdr)
    (local_ : locals.get x = some (.i32 a)) (word : hdr.words[i]? = some w)
    (next : Wasm.wp module rest Q st { locals with values := .i32 w :: vs } env) :
    Wasm.wp module (.localGet x :: .load32 (UInt32.ofNat (4 * i)) :: rest) Q st
      { locals with values := vs } env := by
  have lt : i < 8 := by simpa [Header.words] using (List.getElem?_eq_some_iff.mp word).1
  have small : (UInt32.ofNat (4 * i)).toNat = 4 * i :=
    UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
  have bound := at_.bound
  have get (l : List Wasm.Value) : ({ locals with values := l } : Wasm.Locals).get x = some (.i32 a) := by
    simpa using local_
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_load32_cons]
  rw [ite_eq_right (by rw [small]; unfold headerBytes wasmPageBytes at bound; omega), at_.word i w word]
  exact next

/-- `trapUnless` with a true condition. -/
theorem wp_unless {c : UInt32} (yes : c ≠ 0)
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module (.iff 0 0 [] [.unreachable] :: rest) Q st
      { locals with values := .i32 c :: vs } env := by
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left yes]
  simpa using next

/-- `trapWhenTrue` with a false condition. -/
theorem wp_when (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module (.iff 0 0 [.unreachable] [] :: rest) Q st
      { locals with values := .i32 0 :: vs } env := by
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simpa using next

/-! ## `requireArray` -/

def requireArraySource (a : FVarId) : List Instruction := [
  .localGet a, .i32Const .uint32 (UInt32.ofNat heapBase), .i32LtU,
  .i32Const .uint32 0, .i32Eq, .ifElse [] [.unreachable],
  .localGet a, .i32Const .uint32 (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .i32And,
  .i32Const .uint32 0, .i32Eq, .ifElse [] [.unreachable],
  .localGet a, .i32Load .uint32 (UInt32.ofNat headerFlagsOffset), .i32Const .uint32 liveFlag, .i32Eq,
  .ifElse
    [.localGet a, .i32Load .uint32 (UInt32.ofNat headerRefCountOffset), .i32Const .uint32 0, .i32Eq,
      .ifElse [.unreachable] []]
    [.localGet a, .i32Load .uint32 (UInt32.ofNat headerFlagsOffset),
      .i32Const .uint32 (persistentFlag + liveFlag), .i32Eq, .ifElse [] [.unreachable],
      .localGet a, .i32Load .uint32 (UInt32.ofNat headerRefCountOffset), .ifElse [.unreachable] []],
  .localGet a, .i32Load .uint32 (UInt32.ofNat headerKindOffset),
  .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.opaque.code, .i32Eq, .ifElse [] [.unreachable],
  .localGet a, .i32Load .uint32 (UInt32.ofNat headerAux0Offset),
  .i32Const .uint32 residentArrayMarker, .i32Eq, .ifElse [] [.unreachable],
  .localGet a, .i32Load .uint32 (UInt32.ofNat headerAux3Offset), .ifElse [.unreachable] [],
  .localGet a, .i32Load .uint32 (UInt32.ofNat headerAux2Offset),
  .localGet a, .i32Load .uint32 (UInt32.ofNat headerAux1Offset), .i32LtU, .ifElse [.unreachable] []]

def requireArrayProgram (x : Nat) : Wasm.Program := [
  .localGet x, .const (UInt32.ofNat heapBase), .ltU, .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet x, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and, .const 0, .eq,
  .iff 0 0 [] [.unreachable],
  .localGet x, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .eq,
  .iff 0 0
    [.localGet x, .load32 (UInt32.ofNat (4 * 2)), .const 0, .eq, .iff 0 0 [.unreachable] []]
    [.localGet x, .load32 (UInt32.ofNat (4 * 1)), .const (persistentFlag + liveFlag), .eq,
      .iff 0 0 [] [.unreachable],
      .localGet x, .load32 (UInt32.ofNat (4 * 2)), .iff 0 0 [.unreachable] []],
  .localGet x, .load32 (UInt32.ofNat (4 * 0)), .const Fir.Wasm.Concrete.ObjectKind.opaque.code, .eq,
  .iff 0 0 [] [.unreachable],
  .localGet x, .load32 (UInt32.ofNat (4 * 4)), .const residentArrayMarker, .eq, .iff 0 0 [] [.unreachable],
  .localGet x, .load32 (UInt32.ofNat (4 * 7)), .iff 0 0 [.unreachable] [],
  .localGet x, .load32 (UInt32.ofNat (4 * 6)), .localGet x, .load32 (UInt32.ofNat (4 * 5)), .ltU,
  .iff 0 0 [.unreachable] []]

theorem usize_shape : ResidentArray.usizeFunction.body =
    requireArraySource ResidentArray.usizeFunction.params[1]!.1 ++
      ResidentArray.loadArraySizeSourceProgram ResidentArray.usizeFunction.params[1]!.1
        ResidentArray.usizeFunction.locals[0]!.1 ++
      [.localGet ResidentArray.usizeFunction.locals[0]!.1, .i64ExtendI32U .uint64, .i32WrapI64 .usize, .ret] := by
  rfl

theorem array_adapted {sm : Fir.Wasm.Module} {f : Function} {labels : List (Option FVarId)} {a : FVarId} {x : Nat}
    (found : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) a = some x) :
    FirTalos.instructions sm f labels (requireArraySource a) = .ok (requireArrayProgram x) := by
  simp [requireArraySource, requireArrayProgram, FirTalos.instructions, FirTalos.instruction, found,
    Bind.bind, Except.bind, pure, Except.pure, headerFlagsOffset, headerRefCountOffset, headerKindOffset,
    headerAux0Offset, headerAux1Offset, headerAux2Offset, headerAux3Offset]

/-- What the checks accept. -/
structure ArrayHeader (a : UInt32) (hdr : Header) : Prop where
  base : heapBase ≤ a.toNat
  aligned : a &&& UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) = 0
  live : hdr.live = true
  count : hdr.persistent = true ↔ hdr.refCount = 0
  kind : hdr.kind = .opaque
  marker : hdr.aux0 = residentArrayMarker
  spare : hdr.aux3 = 0
  size : hdr.aux1.toNat ≤ hdr.aux2.toNat

/-- The two arms that check the count of an ordinary and of a persistent object. -/
theorem wp_branch {hdr : Header} {a : UInt32} {x : Nat} (at_ : HeaderAt st.mem a hdr)
    (ok : ArrayHeader a hdr) (local_ : locals.get x = some (.i32 a))
    (next : Q (.Fallthrough st { locals with values := vs })) :
    Wasm.wp module (if (if hdr.flags = liveFlag then (1 : UInt32) else 0) ≠ 0 then
        [.localGet x, .load32 (UInt32.ofNat (4 * 2)), .const 0, .eq, .iff 0 0 [.unreachable] []]
      else [.localGet x, .load32 (UInt32.ofNat (4 * 1)), .const (persistentFlag + liveFlag), .eq,
        .iff 0 0 [] [.unreachable],
        .localGet x, .load32 (UInt32.ofNat (4 * 2)), .iff 0 0 [.unreachable] []])
      Q st { locals with values := vs } env := by
  have flags : hdr.words[1]? = some hdr.flags := rfl
  have count : hdr.words[2]? = some hdr.refCount := rfl
  cases per : hdr.persistent with
  | true =>
    have eq : hdr.flags = persistentFlag + liveFlag := by
      unfold Header.flags; rw [ok.live, per]; decide
    rw [ok.count.mp per] at count
    rw [eq] at flags ⊢
    rw [ite_eq_right (c := (if persistentFlag + liveFlag = liveFlag then (1 : UInt32) else 0) ≠ 0) (by decide)]
    refine wp_field at_ local_ flags ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
    refine wp_unless (by decide) (wp_field at_ local_ count (wp_when ?_))
    rw [Wasm.wp_nil]
    exact next
  | false =>
    have eq : hdr.flags = liveFlag := by
      unfold Header.flags; rw [ok.live, per]; decide
    have nonzero : hdr.refCount ≠ 0 := fun z => by simp [ok.count.mpr z] at per
    rw [eq, ite_eq_left (c := (if liveFlag = liveFlag then (1 : UInt32) else 0) ≠ 0) (by decide)]
    refine wp_field at_ local_ count ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, nonzero, ite_false]
    refine wp_when ?_
    rw [Wasm.wp_nil]
    exact next

theorem wp_requireArray {hdr : Header} {a : UInt32} {x : Nat} (at_ : HeaderAt st.mem a hdr)
    (ok : ArrayHeader a hdr) (local_ : locals.get x = some (.i32 a))
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module (requireArrayProgram x ++ rest) Q st { locals with values := vs } env := by
  have get (l : List Wasm.Value) : ({ locals with values := l } : Wasm.Locals).get x = some (.i32 a) := by
    simpa using local_
  have base : ¬ a < UInt32.ofNat heapBase := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by decide)]
    exact Nat.not_lt.mpr ok.base
  have flags : hdr.words[1]? = some hdr.flags := rfl
  simp only [requireArrayProgram, List.cons_append, List.nil_append]
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_ltU_cons, base, ite_false,
    Wasm.wp_eq_cons, ite_true]
  refine wp_unless (by decide) ?_
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, ok.aligned]
  simp only [Wasm.wp_eq_cons, ite_true]
  refine wp_unless (by decide) (wp_field at_ local_ flags ?_)
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  refine wp_branch (hdr := hdr) at_ ok local_ ?_
  refine wp_field at_ local_ (i := 0) rfl ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ok.kind, ite_true]
  refine wp_unless (by decide) (wp_field at_ local_ (i := 4) rfl ?_)
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ok.marker, ite_true]
  refine wp_unless (by decide) (wp_field at_ local_ (i := 7) rfl ?_)
  rw [ok.spare]
  refine wp_when (wp_field at_ local_ (i := 6) rfl (wp_field at_ local_ (i := 5) rfl ?_))
  have fits : ¬ hdr.aux2 < hdr.aux1 := by
    rw [UInt32.lt_iff_toNat_lt]; exact Nat.not_lt.mpr ok.size
  simp only [Wasm.wp_ltU_cons, fits, ite_false]
  exact wp_when next

/-! ## `Array.usize` -/

def usizeProgram : Wasm.Program :=
  requireArrayProgram 1 ++ (ResidentArray.loadArraySizeProgram 1 2 ++
    ([.localGet 2] ++ (ResidentPrimitives.unsignedI32RoundTrip ++ [.ret])))

theorem usize_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentArray.usizeFunction = .ok tf) :
    tf.body = usizeProgram ++ FirTalos.functionTerminal sm ResidentArray.usizeFunction := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have array : FirTalos.findFVar? (ResidentArray.usizeFunction.params.toList ++
      ResidentArray.usizeFunction.locals.toList) ResidentArray.usizeFunction.params[1]!.1 = some 1 := by decide
  have size : FirTalos.findFVar? (ResidentArray.usizeFunction.params.toList ++
      ResidentArray.usizeFunction.locals.toList) ResidentArray.usizeFunction.locals[0]!.1 = some 2 := by decide
  rw [usize_shape]
  simp [requireArraySource, requireArrayProgram, ResidentArray.loadArraySizeSourceProgram,
    ResidentArray.loadArraySizeProgram, usizeProgram, ResidentPrimitives.unsignedI32RoundTrip,
    FirTalos.instructions, FirTalos.instruction, array, size, Bind.bind, Except.bind, pure, Except.pure,
    headerFlagsOffset, headerRefCountOffset, headerKindOffset, headerAux0Offset, headerAux1Offset,
    headerAux2Offset, headerAux3Offset]

/-- The emitted function returns the size word and leaves the store alone. -/
theorem usize_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat} {hdr : Header} {a : UInt32}
    {erased : Wasm.Value} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentArray.usizeFunction = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (at_ : HeaderAt st.mem a hdr) (ok : ArrayHeader a hdr) :
    Wasm.TerminatesWith env module idx st (.i32 a :: erased :: tail)
      (fun final values => final = st ∧ values = .i32 hdr.aux1 :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [usize_adapted adapted]
  have params : tf.params.length = 2 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold usizeProgram
  rw [List.append_assoc]
  refine wp_requireArray (locals := ⟨[erased, .i32 a], [.i32 0], []⟩) (vs := []) at_ ok rfl ?_
  rw [List.append_assoc]
  refine wp_field (i := 5) (locals := ⟨[erased, .i32 a], [.i32 0], []⟩) (vs := []) at_ rfl rfl ?_
  simp [ResidentPrimitives.unsignedI32RoundTrip, Wasm.Locals.set?,FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

/-! ## The host's answer -/

open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete.SpecHeap

/-- `HeapRel` reads the flags bit by bit and ignores the count of a persistent
object. The emitted checks compare whole words, so they need the words that the
allocator and the reference count operations write. -/
def CanonicalHeaders (s : MemoryState) (am : AddrMap) : Prop :=
  ∀ l a hdr, am l = some a → s.readLiveHeader a = .ok hdr →
    heapBase ≤ a.value ∧ hdr.ExactWords s.memory a ∧ (hdr.persistent = true → hdr.refCount = 0)

theorem arrayHeader {tables : ClosureTables} {s : MemoryState} {am : AddrMap} {h : Heap .bits32}
    {l : Location} {a : Word32} {n : Nat} {f : Nat → Option ConcreteValue}
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders s am) (map : am l = some a)
    (block : arrayBlock s a = some (n, f)) :
    ∃ hdr, s.readLiveHeader a = .ok hdr ∧ hdr.aux1.toNat = n ∧ hdr.ExactWords s.memory a ∧
      a.value + headerBytes ≤ s.memory.size ∧ ArrayHeader (UInt32.ofNat a.value) hdr := by
  obtain ⟨c, cell, live⟩ := rel.2 l a map
  obtain ⟨hdr, read, _, count, obj⟩ := rel.1.at_live cell live map
  obtain ⟨base, exact, zero⟩ := canonical l a hdr map read
  obtain ⟨heap, _, alive, minimum, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have word : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  unfold arrayBlock at block
  rw [read] at block
  have isOpaque : hdr.kind = .opaque ∧ hdr.aux1.toNat = n := by
    cases kind : hdr.kind <;> simp [kind] at block
    exact ⟨rfl, block.1⟩
  refine ⟨hdr, read, isOpaque.2, exact, Nat.le_trans (Nat.add_le_add_left minimum _) inside, ?_⟩
  cases o : c.object with
  | array xs =>
    simp only [ObjectRel, o] at obj
    obtain ⟨kind, marker, size, capacity, spare, _⟩ := obj
    refine ⟨by rw [word]; exact base, ?_, alive, ⟨zero, fun z => ?_⟩, kind, marker, spare, size ▸ capacity⟩
    · have aligned : a.value % 8 = 0 := by
        unfold Word32.classify at heap
        split at heap <;> try cases heap
        split at heap <;> try cases heap
        split at heap
        · assumption
        · cases heap
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, word]
      exact (Nat.and_two_pow_sub_one_eq_mod a.value 3).trans aligned
    · obtain ⟨persistent, frozen, cases_⟩ := count
      rcases cases_ with ⟨p, _⟩ | ⟨_, fr⟩ | ⟨_, _, one, _, eq⟩
      · rw [persistent, p]
      · rw [fr, Header.isFrozen_iff, z] at frozen
        exact absurd frozen (by decide)
      · rw [z] at eq
        simp at eq
        omega
  | ctor x =>
    simp only [ObjectRel, o] at obj
    obtain ⟨hdr', read', kind, _⟩ := obj.header
    cases read.symm.trans read'
    rw [isOpaque.1] at kind; cases kind
  | «opaque» => simp only [ObjectRel, o] at obj
  | _ =>
    simp only [ObjectRel, o] at obj
    rw [isOpaque.1] at obj
    cases obj.1

/-- An address with an array block is the address of an object. -/
theorem blockMapped {s : MemoryState} {am : AddrMap} {a : Word32} {v : Value .bits32}
    {b : Nat × (Nat → Option ConcreteValue)} (val : SpecValueRel am (.word32 a) v)
    (word : ∀ x, v ≠ .scalar x)     (block : arrayBlock s a = some b) : ∃ l, am l = some a := by
  have heap : a.classify = .heap := by
    unfold arrayBlock at block
    split at block
    · cases block
    · next hdr read => exact (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read).1
  cases val with
  | heap l _ map _ => exact ⟨l, map⟩
  | tagged n p => simp at heap
  | erased => simp at heap
  | _ => exact absurd rfl (word _)

/-- Whenever the host answers `Array.usize`, the emitted function runs, returns
the same word, and leaves the memory as the host does. -/
theorem usize_implements {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {tail : List Wasm.Value}
    (name : q.name = `Array.usize) (wf : q.wellFormed m)
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders s am)
    (memory : ResidentMemoryRel s st.mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (answer : arrayHost m q.name args s w = .ok x t z event)
    (adapted : FirTalos.function sm ResidentArray.usizeFunction = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf) :
    t = s ∧ z = w ∧ event = none ∧ ∃ e a size,
      args.toList = [e, .word32 a] ∧ x = lane (.usize size) ∧
      ∀ erased, Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: erased :: tail)
        (fun final values => final = st ∧ values = .i32 (UInt32.ofBitVec size) :: tail) := by
  obtain ⟨_, d, declared, _, params, _, _, _, _, typed⟩ := wf
  have pairs := typed_pairs typed vals
  unfold arrayHost at answer
  rw [declared, name] at answer
  simp only [readOp, Option.bind_some, ← params] at answer
  split at answer
  case isFalse => cases answer
  split at answer
  · cases answer
  next r result =>
  split at answer
  case isFalse => cases answer
  have whole : args.toList = (q.params.toList.zip args.toList).map Prod.snd := by
    have sizes := (RC.bindParams_typed typed).1
    have sizes' := vals.1
    exact (List.map_snd_zip (by simp only [Array.length_toList]; omega)).symm
  generalize q.params.toList.zip args.toList = l at result pairs whole
  generalize q.params.toList.zip q.args.toList = l' at pairs
  unfold find at result
  split at result <;> try contradiction
  next e p c =>
  cases pairs with
  | cons _ pairs =>
  cases pairs with
  | cons both _ =>
  obtain ⟨val, v, ok⟩ := both
  obtain ⟨⟨n, f⟩, block, rfl⟩ := Option.map_eq_some_iff.mp result
  simp only [arrayAnswer, TargetReply.ok.injEq] at answer
  obtain ⟨rfl, rfl, rfl, rfl⟩ := answer
  simp only [hostReader] at block
  split at block <;> try cases block
  next a plain =>
  have word := checked_word (fun t e => plain t e) ok
  obtain ⟨l, map⟩ := blockMapped val word block
  obtain ⟨hdr, _, size, exact, bound, header⟩ := arrayHeader rel canonical map block
  refine ⟨rfl, rfl, rfl, _, a, _, whole, rfl, fun erased => ?_⟩
  have eq : UInt32.ofBitVec (BitVec.ofNat 32 n) = hdr.aux1 := by
    rw [← size]; apply UInt32.toNat_inj.mp; simp
  rw [eq]
  exact usize_runs adapted notImport found (headerAt memory exact bound) header

/-! ## `Array.ugetBorrowed` -/

/-- The emitted function, under a short name. -/
abbrev borrowed : Function := Fir.Wasm.Emit.ResidentArray.ugetBorrowedFunction

theorem uget_shape : borrowed.body =
    requireArraySource borrowed.params[1]!.1 ++
      ResidentArray.loadArraySizeSourceProgram borrowed.params[1]!.1 borrowed.locals[0]!.1 ++
      [.localGet borrowed.params[2]!.1, .i64ExtendI32U .uint64, .i32WrapI64 .uint32, .localSet borrowed.locals[1]!.1,
        .localGet borrowed.locals[1]!.1, .localGet borrowed.locals[0]!.1, .i32LtU, .ifElse [] [.unreachable]] ++
      ResidentArray.elementAddressSourceProgram borrowed.params[1]!.1 borrowed.locals[1]!.1 borrowed.locals[3]!.1 ++
      [.localGet borrowed.locals[3]!.1, .i32Load .tobject 0, .ret] := by
  rfl

def ugetProgram : Wasm.Program :=
  requireArrayProgram 1 ++ (ResidentArray.loadArraySizeProgram 1 4 ++
    ([.localGet 2] ++ (ResidentPrimitives.unsignedI32RoundTrip ++
      ([.localSet 5, .localGet 5, .localGet 4, .ltU, .iff 0 0 [] [.unreachable]] ++
        (ResidentArray.elementAddressProgram 1 5 7 ++ [.localGet 7, .load32 0, .ret])))))

theorem uget_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm borrowed = .ok tf) :
    tf.body = ugetProgram ++ FirTalos.functionTerminal sm borrowed := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have p1 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.params[1]!.1 = some 1 := by decide
  have p2 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.params[2]!.1 = some 2 := by decide
  have l0 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.locals[0]!.1 = some 4 := by decide
  have l1 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.locals[1]!.1 = some 5 := by decide
  have l3 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.locals[3]!.1 = some 7 := by decide
  rw [uget_shape, List.append_assoc, List.append_assoc, List.append_assoc]
  refine instructions_append (array_adapted p1) (instructions_append (b := _ ++ (_ ++ _)) ?_
    (instructions_append (a := [.localGet 2] ++ (ResidentPrimitives.unsignedI32RoundTrip ++
      [.localSet 5, .localGet 5, .localGet 4, .ltU, .iff 0 0 [] [.unreachable]])) ?_
      (instructions_append (a := ResidentArray.elementAddressProgram 1 5 7) (b := [.localGet 7, .load32 0, .ret]) ?_ ?_)))
  · simp [ResidentArray.loadArraySizeSourceProgram, ResidentArray.loadArraySizeProgram,
      FirTalos.instructions, FirTalos.instruction, p1, l0, Bind.bind, Except.bind, pure, Except.pure]
  · simp [ResidentPrimitives.unsignedI32RoundTrip, FirTalos.instructions, FirTalos.instruction, p2, l0, l1,
      Bind.bind, Except.bind, pure, Except.pure]
  · simp [ResidentArray.elementAddressSourceProgram, ResidentArray.elementAddressProgram,
      ResidentPrimitives.scale4Source, ResidentPrimitives.scale4Program, FirTalos.instructions,
      FirTalos.instruction, p1, l1, l3,
      Bind.bind, Except.bind, pure, Except.pure]
  · simp [FirTalos.instructions, FirTalos.instruction, l3, Bind.bind, Except.bind, pure, Except.pure]

theorem uget_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat} {hdr : Header} {a i : UInt32}
    {erased proof : Wasm.Value} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm borrowed = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (at_ : HeaderAt st.mem a hdr) (ok : ArrayHeader a hdr) (inside : i < hdr.aux1)
    (bound : (ResidentArray.elementAddressWord a i).toNat + 4 ≤ st.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith env module idx st (proof :: .i32 i :: .i32 a :: erased :: tail)
      (fun final values => final = st ∧
        values = .i32 (st.mem.read32 (ResidentArray.elementAddressWord a i)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [uget_adapted adapted]
  have params : tf.params.length = 4 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold ugetProgram
  rw [List.append_assoc]
  refine wp_requireArray
    (locals := ⟨[erased, .i32 a, .i32 i, proof], [.i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) at_ ok rfl ?_
  rw [List.append_assoc]
  refine wp_field (i := 5)
    (locals := ⟨[erased, .i32 a, .i32 i, proof], [.i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := []) at_ rfl rfl ?_
  have load : ¬ st.mem.pages * 65536 < (ResidentArray.elementAddressWord a i).toNat + 4 := by
    unfold wasmPageBytes at bound; omega
  simp [ResidentPrimitives.unsignedI32RoundTrip, Wasm.Locals.set?, inside]
  apply Wasm.wp_iff_cons rfl
  simp [ResidentArray.elementAddressProgram, ResidentPrimitives.scale4Program, Wasm.Locals.set?]
  have same : i + i + (i + i) + (UInt32.ofNat headerBytes + a) = ResidentArray.elementAddressWord a i := by
    unfold ResidentArray.elementAddressWord ResidentPrimitives.scale4Word
    simp only
    ac_rfl
  have nat : (i.toNat + i.toNat + (i.toNat + i.toNat) + (headerBytes + a.toNat)) % 4294967296 =
      (ResidentArray.elementAddressWord a i).toNat := by
    rw [← same]
    simp [UInt32.toNat_add, headerBytes]
  rw [nat, ite_eq_right load, same]
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

/-- Reading a word needs all four bytes. -/
theorem read_inside {mem : LinearMemory} {n : Nat} {w : Word32} (read : mem.readWord32 n = .ok w) :
    n + 3 < mem.size := by
  unfold LinearMemory.readWord32 LinearMemory.readUInt32 at read
  simp only [Bind.bind, Except.bind] at read
  cases last : mem.readByte (n + 3) with
  | error e =>
    simp only [last] at read
    cases first : mem.readByte n <;> cases second : mem.readByte (n + 1) <;>
      cases third : mem.readByte (n + 2) <;> simp [first, second, third] at read
  | ok b =>
    unfold LinearMemory.readByte at last
    split at last
    · next at_ => exact (Array.getElem?_eq_some_iff.mp at_).1
    · cases last

/-- Whenever the host answers `Array.ugetBorrowed` on an index of type `USize`,
the emitted function runs and returns the same word. It is a loan, so the
memory is unchanged on both sides. -/
theorem uget_implements {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {tables : ClosureTables} {m : Spec.Module} {q : Request .bits32} {h : Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {args : Array ConcreteValue} {x : ConcreteValue}
    {w z : Nat} {event : Option Observed} {tail : List Wasm.Value}
    (name : q.name = `Array.ugetBorrowed)
    (index : q.params.toList[2]?.map paramType = some (.scalar .usize)) (wf : q.wellFormed m)
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders s am)
    (memory : ResidentMemoryRel s st.mem) (vals : TraceRel (SpecValueRel am) args q.args)
    (answer : arrayHost m q.name args s w = .ok x t z event)
    (adapted : FirTalos.function sm borrowed = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf) :
    t = s ∧ z = w ∧ event = none ∧ ∃ e a i p v,
      args.toList = [e, .word32 a, .word32 i, p] ∧ x = .word32 v ∧
      ∀ erased proof, Wasm.TerminatesWith env module idx st
        (proof :: .i32 (UInt32.ofNat i.value) :: .i32 (UInt32.ofNat a.value) :: erased :: tail)
        (fun final values => final = st ∧ values = .i32 (UInt32.ofNat v.value) :: tail) := by
  obtain ⟨_, d, declared, _, params, _, _, _, _, typed⟩ := wf
  have pairs := typed_pairs typed vals
  unfold arrayHost at answer
  rw [declared, name] at answer
  simp only [readOp, Option.bind_some, ← params] at answer
  split at answer
  case isFalse => cases answer
  split at answer
  · cases answer
  next r result =>
  split at answer
  case isFalse => cases answer
  have sizes := (RC.bindParams_typed typed).1
  have sizes' := vals.1
  have whole : args.toList = (q.params.toList.zip args.toList).map Prod.snd :=
    (List.map_snd_zip (by simp only [Array.length_toList]; omega)).symm
  have kinds : q.params.toList = (q.params.toList.zip args.toList).map Prod.fst :=
    (List.map_fst_zip (by simp only [Array.length_toList]; omega)).symm
  rw [kinds] at index
  generalize q.params.toList.zip args.toList = l at result pairs whole index
  generalize q.params.toList.zip q.args.toList = l' at pairs
  unfold find at result
  split at result <;> try contradiction
  next loan e p c pi ci last eq =>
  cases eq
  split at result
  case isFalse => cases result
  cases pairs with
  | cons _ pairs =>
  cases pairs with
  | cons both _ =>
  obtain ⟨val, v, ok⟩ := both
  split at result
  case h_2 => cases result
  next b k block position_ =>
  obtain ⟨y, element, rfl⟩ := Option.map_eq_some_iff.mp result
  simp only [arrayAnswer, TargetReply.ok.injEq] at answer
  obtain ⟨rfl, rfl, rfl, rfl⟩ := answer
  obtain ⟨n, f⟩ := b
  simp only [hostReader] at block position_
  split at block <;> try cases block
  next a plain =>
  have word := checked_word (fun t e => plain t e) ok
  obtain ⟨l, map⟩ := blockMapped val word block
  obtain ⟨hdr, read, size, exact, bound, header⟩ := arrayHeader rel canonical map block
  simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq] at index
  rw [index] at position_
  cases ci with
  | word32 i =>
    simp only [decode, position, Option.bind_some, Option.some.injEq] at position_
    have small := i.isLt
    unfold wordModulus at small
    have at_ : k = i.value := by
      rw [← position_]; exact Nat.mod_eq_of_lt small
    subst at_
    simp only [arrayBlock, read] at block
    split at block <;> cases block
    simp only at element
    split at element
    case isFalse => cases element
    next lt =>
    cases slot : s.memory.readWord32
        (a.value + headerBytes + Fir.Wasm.Concrete.target.semanticSlotBytes * i.value) with
    | error e => rw [slot] at element; cases element
    | ok v =>
      rw [slot] at element
      cases element
      have inside := read_inside slot
      have address := ResidentArray.elementAddressWord_ofNat a.value i.value
      refine ⟨rfl, rfl, rfl, _, a, i, _, v, whole, rfl, fun erased proof => ?_⟩
      rw [← memory.readWord32_eq_read32 inside slot, ← address]
      refine uget_runs adapted notImport found (headerAt memory exact bound) header ?_ ?_
      · rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using small)]
        exact lt
      · rw [address, memory.address_roundtrip inside, ← memory.size_eq]
        omega
  | _ => simp [decode] at position_

end FirTalos.ResidentArrayReads

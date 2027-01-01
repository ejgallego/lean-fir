module

public import Fir.Compiler.ArrayHost
public import Fir.Wasm.Concrete.SpecHeapCanonical
public import FirTalos.ConcreteResidentArray
public import FirTalos.ConcreteResidentNat
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentNumeric

@[expose] public section

set_option autoImplicit false

/-!
# The emitted array reads compute the host's answers

`table_hosts` is about a host written in Lean. Here the Wasm function that FIR
emits for an array read is run, and returns the same word as that host. The
memory is unchanged.
-/

namespace FirTalos.ResidentArrayReads

/-- Finds a local of an emitted function by computing with its concrete names. -/
local macro "find_emitted_local" : tactic => `(tactic|
  simp [FirTalos.findFVar?,
    Fir.Wasm.Emit.ResidentArray.usizeFunction,
    Fir.Wasm.Emit.ResidentArray.usizeFunctionFor,
    Fir.Wasm.Emit.ResidentArray.erasedParam,
    Fir.Wasm.Emit.ResidentArray.arrayParam,
    Fir.Wasm.Emit.ResidentArray.sizeLocal,
    Fir.Wasm.Emit.ResidentArray.sizeFunction,
    Fir.Wasm.Emit.ResidentArray.sizeFunctionFor,
    Fir.Wasm.Emit.ResidentArray.rawLocal,
    Fir.Wasm.Emit.ResidentArray.savedScratchLocal,
    Fir.Wasm.Emit.ResidentArray.taggedResultLocal,
    Fir.Wasm.Emit.ResidentArray.ugetBorrowedFunction,
    Fir.Wasm.Emit.ResidentArray.ugetBorrowedFunctionFor,
    Fir.Wasm.Emit.ResidentArray.indexParam,
    Fir.Wasm.Emit.ResidentArray.proofParam,
    Fir.Wasm.Emit.ResidentArray.indexLocal,
    Fir.Wasm.Emit.ResidentArray.countLocal,
    Fir.Wasm.Emit.ResidentArray.sourceCursorLocal,
    Fir.Wasm.Emit.ResidentNumeric.validateNaturalFunction,
    Fir.Wasm.Emit.ResidentNumeric.valueParam,
    Fir.Wasm.Emit.ResidentNumeric.naturalHighFunction,
    Fir.Wasm.Emit.ResidentNumeric.naturalLowFunction])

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

/-- The header of a live object, as the emitted checks accept it. -/
structure LiveHeader (a : UInt32) (hdr : Header) : Prop where
  base : heapBase ≤ a.toNat
  aligned : a &&& UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) = 0
  live : hdr.live = true
  count : hdr.persistent = true ↔ hdr.refCount = 0

/-- The header of a live array. -/
structure ArrayHeader (a : UInt32) (hdr : Header) : Prop extends LiveHeader a hdr where
  most : hdr.aux1.toNat < 1073741824
  kind : hdr.kind = .opaque
  marker : hdr.aux0 = residentArrayMarker
  spare : hdr.aux3 = 0
  size : hdr.aux1.toNat ≤ hdr.aux2.toNat

/-- The two arms that check the count of an ordinary and of a persistent object. -/
theorem wp_branch {hdr : Header} {a : UInt32} {x : Nat} (at_ : HeaderAt st.mem a hdr)
    (ok : LiveHeader a hdr) (local_ : locals.get x = some (.i32 a))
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

/-- The checks that an address holds a live object. -/
def requireLiveProgram (x : Nat) : Wasm.Program := [
  .localGet x, .const (UInt32.ofNat heapBase), .ltU, .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet x, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and, .const 0, .eq,
  .iff 0 0 [] [.unreachable],
  .localGet x, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .eq,
  .iff 0 0
    [.localGet x, .load32 (UInt32.ofNat (4 * 2)), .const 0, .eq, .iff 0 0 [.unreachable] []]
    [.localGet x, .load32 (UInt32.ofNat (4 * 1)), .const (persistentFlag + liveFlag), .eq,
      .iff 0 0 [] [.unreachable],
      .localGet x, .load32 (UInt32.ofNat (4 * 2)), .iff 0 0 [.unreachable] []]]

theorem wp_requireLive {hdr : Header} {a : UInt32} {x : Nat} (at_ : HeaderAt st.mem a hdr)
    (ok : LiveHeader a hdr) (local_ : locals.get x = some (.i32 a))
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module (requireLiveProgram x ++ rest) Q st { locals with values := vs } env := by
  have get (l : List Wasm.Value) : ({ locals with values := l } : Wasm.Locals).get x = some (.i32 a) := by
    simpa using local_
  have base : ¬ a < UInt32.ofNat heapBase := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by decide)]
    exact Nat.not_lt.mpr ok.base
  have flags : hdr.words[1]? = some hdr.flags := rfl
  simp only [requireLiveProgram, List.cons_append, List.nil_append]
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_ltU_cons, base, ite_false,
    Wasm.wp_eq_cons, ite_true]
  refine wp_unless (by decide) ?_
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, ok.aligned]
  simp only [Wasm.wp_eq_cons, ite_true]
  refine wp_unless (by decide) (wp_field at_ local_ flags ?_)
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  exact wp_branch (hdr := hdr) at_ ok local_ next

/-- The checks that a live object is an array. -/
def arrayChecks (x : Nat) : Wasm.Program := [
  .localGet x, .load32 (UInt32.ofNat (4 * 0)), .const Fir.Wasm.Concrete.ObjectKind.opaque.code, .eq,
  .iff 0 0 [] [.unreachable],
  .localGet x, .load32 (UInt32.ofNat (4 * 4)), .const residentArrayMarker, .eq, .iff 0 0 [] [.unreachable],
  .localGet x, .load32 (UInt32.ofNat (4 * 7)), .iff 0 0 [.unreachable] [],
  .localGet x, .load32 (UInt32.ofNat (4 * 6)), .localGet x, .load32 (UInt32.ofNat (4 * 5)), .ltU,
  .iff 0 0 [.unreachable] []]

theorem wp_requireArray {hdr : Header} {a : UInt32} {x : Nat} (at_ : HeaderAt st.mem a hdr)
    (ok : ArrayHeader a hdr) (local_ : locals.get x = some (.i32 a))
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module (requireArrayProgram x ++ rest) Q st { locals with values := vs } env := by
  rw [show requireArrayProgram x = requireLiveProgram x ++ arrayChecks x from rfl, List.append_assoc]
  refine wp_requireLive at_ ok.toLiveHeader local_ ?_
  simp only [arrayChecks, List.cons_append, List.nil_append]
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
      ResidentArray.usizeFunction.locals.toList) ResidentArray.usizeFunction.params[1]!.1 = some 1 := by find_emitted_local
  have size : FirTalos.findFVar? (ResidentArray.usizeFunction.params.toList ++
      ResidentArray.usizeFunction.locals.toList) ResidentArray.usizeFunction.locals[0]!.1 = some 2 := by find_emitted_local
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

/-- A mapped live cell has a header that the emitted checks accept. -/
theorem liveHeader {tables : ClosureTables} {s : MemoryState} {am : AddrMap} {h : Heap .bits32}
    {l : Location} {a : Word32} {c : HeapCell .bits32}
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders h s am) (map : am l = some a)
    (cell : h[l]? = some c) (live : c.live = true) :
    ∃ hdr, s.readLiveHeader a = .ok hdr ∧ hdr.ExactWords s.memory a ∧
      a.value + headerBytes ≤ s.memory.size ∧ a.value + hdr.allocationBytes.toNat ≤ s.memory.size ∧
      LiveHeader (UInt32.ofNat a.value) hdr ∧ ObjectRel tables s am a hdr c := by
  obtain ⟨hdr, read, _, count, obj⟩ := rel.1.at_live cell live map
  obtain ⟨base, exact, zero⟩ := canonical.header l c a hdr cell live map read
  obtain ⟨heap, _, alive, minimum, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have word : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  refine ⟨hdr, read, exact, Nat.le_trans (Nat.add_le_add_left minimum _) inside, inside,
    ⟨by rw [word]; exact base, ?_, alive, ⟨zero, fun z => ?_⟩⟩, obj⟩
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

theorem arrayHeader {tables : ClosureTables} {s : MemoryState} {am : AddrMap} {h : Heap .bits32}
    {l : Location} {a : Word32} {n : Nat} {f : Nat → Option ConcreteValue}
    (rel : LiveMappedHeapRel tables h s am) (canonical : CanonicalHeaders h s am) (map : am l = some a)
    (block : arrayBlock s a = some (n, f)) :
    ∃ hdr, s.readLiveHeader a = .ok hdr ∧ hdr.aux1.toNat = n ∧ hdr.ExactWords s.memory a ∧
      a.value + headerBytes ≤ s.memory.size ∧ ArrayHeader (UInt32.ofNat a.value) hdr := by
  obtain ⟨c, cell, live⟩ := rel.2 l a map
  obtain ⟨hdr, read, exact, bound, _, header, obj⟩ := liveHeader rel canonical map cell live
  unfold arrayBlock at block
  rw [read] at block
  have isOpaque : hdr.kind = .opaque ∧ hdr.aux1.toNat = n := by
    cases kind : hdr.kind <;> simp [kind] at block
    exact ⟨rfl, block.1⟩
  refine ⟨hdr, read, isOpaque.2, exact, bound, ?_⟩
  cases o : c.object with
  | array xs =>
    simp only [ObjectRel, o] at obj
    obtain ⟨kind, marker, size, capacity, spare, bytes, _⟩ := obj
    refine { header with most := ?_, kind, marker, spare, size := size ▸ capacity }
    have top := hdr.allocationBytes.toNat_lt
    rw [bytes] at top
    simp only [residentArrayAllocationBytes, align8, headerBytes, Fir.Wasm.Concrete.target] at top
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

/-! ## `Array.size`

The result is an immediate natural. The emitted code returns it through a
scratch word at address 0 and then restores that word. -/

abbrev sizer : Function := Fir.Wasm.Emit.ResidentArray.sizeFunction

theorem size_shape : sizer.body =
    requireArraySource sizer.params[1]!.1 ++
      ResidentArray.loadArraySizeSourceProgram sizer.params[1]!.1 sizer.locals[0]!.1 ++
      [.localGet sizer.locals[0]!.1, .localGet sizer.locals[0]!.1, .i32Add, .i32Const .uint32 1, .i32Add,
        .localSet sizer.locals[1]!.1,
        .i32Const .uint32 0, .i32Load .uint32 0, .localSet sizer.locals[2]!.1,
        .i32Const .uint32 0, .localGet sizer.locals[1]!.1, .i32Store .uint32 0,
        .i32Const .uint32 0, .i32Load .tagged 0, .localSet sizer.locals[3]!.1,
        .i32Const .uint32 0, .localGet sizer.locals[2]!.1, .i32Store .uint32 0,
        .localGet sizer.locals[3]!.1, .ret] := by
  rfl

def sizeProgram : Wasm.Program :=
  requireArrayProgram 1 ++ (ResidentArray.loadArraySizeProgram 1 2 ++
    ([.localGet 2, .localGet 2, .add, .const 1, .add] ++ ResidentNat.retypeRawObjectResultProgram 3 4 5))

set_option maxRecDepth 2000 in
theorem size_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm sizer = .ok tf) :
    tf.body = sizeProgram ++ FirTalos.functionTerminal sm sizer := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have array : FirTalos.findFVar? (sizer.params.toList ++ sizer.locals.toList) sizer.params[1]!.1 = some 1 := by
    simp only [sizer]; find_emitted_local
  have size : FirTalos.findFVar? (sizer.params.toList ++ sizer.locals.toList) sizer.locals[0]!.1 = some 2 := by
    simp only [sizer]; find_emitted_local
  have raw : FirTalos.findFVar? (sizer.params.toList ++ sizer.locals.toList) sizer.locals[1]!.1 = some 3 := by
    simp only [sizer]; find_emitted_local
  have saved : FirTalos.findFVar? (sizer.params.toList ++ sizer.locals.toList) sizer.locals[2]!.1 = some 4 := by
    simp only [sizer]; find_emitted_local
  have result : FirTalos.findFVar? (sizer.params.toList ++ sizer.locals.toList) sizer.locals[3]!.1 = some 5 := by
    simp only [sizer]; find_emitted_local
  rw [size_shape]
  simp [requireArraySource, requireArrayProgram, ResidentArray.loadArraySizeSourceProgram,
    ResidentArray.loadArraySizeProgram, sizeProgram, ResidentNat.retypeRawObjectResultProgram,
    FirTalos.instructions, FirTalos.instruction, array, size, raw, saved, result, Bind.bind, Except.bind, pure,
    Except.pure, headerFlagsOffset, headerRefCountOffset, headerKindOffset, headerAux0Offset, headerAux1Offset,
    headerAux2Offset, headerAux3Offset]

theorem size_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat} {hdr : Header} {a : UInt32}
    {erased : Wasm.Value} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm sizer = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (at_ : HeaderAt st.mem a hdr) (ok : ArrayHeader a hdr) :
    Wasm.TerminatesWith env module idx st (.i32 a :: erased :: tail)
      (fun final values => final = st ∧ values = .i32 (hdr.aux1 + hdr.aux1 + 1) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [size_adapted adapted]
  have params : tf.params.length = 2 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  have pages : 0 < st.mem.pages := by
    apply Nat.pos_of_ne_zero
    intro zero
    have bound := at_.bound
    rw [zero, Nat.zero_mul] at bound
    have : headerBytes = 32 := rfl
    omega
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_, List.take_succ_cons,
    List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold sizeProgram
  rw [List.append_assoc]
  refine wp_requireArray (locals := ⟨[erased, .i32 a], [.i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := [])
    at_ ok rfl ?_
  rw [List.append_assoc]
  refine wp_field (i := 5) (locals := ⟨[erased, .i32 a], [.i32 0, .i32 0, .i32 0, .i32 0], []⟩) (vs := [])
    at_ rfl rfl ?_
  have room : ¬ st.mem.pages * 65536 < 4 := by omega
  simp [ResidentNat.retypeRawObjectResultProgram, Wasm.Locals.set?, room,
    ResidentMemoryRel.read32_write32_self, ResidentMemoryRel.write32_restore,
    FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results, UInt32.add_comm]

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
  have p1 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.params[1]!.1 = some 1 := by (simp only [borrowed]; find_emitted_local)
  have p2 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.params[2]!.1 = some 2 := by (simp only [borrowed]; find_emitted_local)
  have l0 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.locals[0]!.1 = some 4 := by (simp only [borrowed]; find_emitted_local)
  have l1 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.locals[1]!.1 = some 5 := by (simp only [borrowed]; find_emitted_local)
  have l3 : FirTalos.findFVar? (borrowed.params.toList ++ borrowed.locals.toList) borrowed.locals[3]!.1 = some 7 := by (simp only [borrowed]; find_emitted_local)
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

/-- What the host has read when it answers an element read with a proof of the
bound. `x` is the element. -/
structure Slot (s : MemoryState) (mem : Wasm.Mem) (am : AddrMap) (h : Heap .bits32) (args : Array ConcreteValue)
    (index : ImpureType) (x : ConcreteValue) where
  e : ConcreteValue
  a : Word32
  c : ConcreteValue
  p : ConcreteValue
  v : Word32
  k : Nat
  hdr : Header
  args_eq : args.toList = [e, .word32 a, c, p]
  result : x = .word32 v
  decoded : (decode s index c).bind position = some k
  typed : ∃ y w, SpecValueRel am c y ∧ checkedValue y index = .ok w
  header : HeaderAt mem (UInt32.ofNat a.value) hdr
  array : ArrayHeader (UInt32.ofNat a.value) hdr
  lt : k < hdr.aux1.toNat
  small : k < 1073741824
  read : mem.read32 (ResidentArray.elementAddressWord (UInt32.ofNat a.value) (UInt32.ofNat k)) = UInt32.ofNat v.value
  bound : (ResidentArray.elementAddressWord (UInt32.ofNat a.value) (UInt32.ofNat k)).toNat + 4 ≤
    mem.pages * wasmPageBytes

/-! ## `Array.getInternalBorrowed` -/

abbrev getter : Function := Fir.Wasm.Emit.ResidentArray.getBorrowedFunction

/-- What the emitted code asks of the three natural number helpers, for an
immediate word. -/
structure NaturalCalls (env : Wasm.HostEnv host) (module : Wasm.Module) (check high low : Nat)
    (st : Wasm.Store host) (word value : UInt32) : Prop where
  check : ∀ tail, Wasm.TerminatesWith env module check st (.i32 word :: tail)
    (fun final values => final = st ∧ values = tail)
  high : ∀ tail, Wasm.TerminatesWith env module high st (.i32 word :: tail)
    (fun final values => final = st ∧ values = .i32 0 :: tail)
  low : ∀ tail, Wasm.TerminatesWith env module low st (.i32 word :: tail)
    (fun final values => final = st ∧ values = .i32 value :: tail)

/-! ### The helpers on immediate words -/

/-- Each helper returns at once on an odd word. The rest of its body is for
heap naturals and does not run. -/
theorem fast_runs {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx : Nat} {p : FVarId}
    {fast slow : List Instruction} {fast' : Wasm.Program} {word : UInt32} {out tail : List Wasm.Value}
    (shape : f.body = [.localGet p, .i32Const .uint32 1, .i32And, .ifElse fast slow])
    (first : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) p = some 0)
    (one : f.params.size = 1) (outs : f.results.size = out.length)
    (fastOk : FirTalos.instructions sm f [none] fast = .ok fast') (odd : word &&& 1 = 1)
    (run : ∀ (Q : Wasm.Assertion host) (locals : Wasm.Locals), locals.get 0 = some (.i32 word) →
      Q (.Return st out) → Wasm.wp module fast' Q st { locals with values := [] } env)
    (adapted : FirTalos.function sm f = .ok tf) (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf) :
    Wasm.TerminatesWith env module idx st (.i32 word :: tail)
      (fun final values => final = st ∧ values = out ++ tail) := by
  obtain ⟨paramsEq, _, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  obtain ⟨body, bodyOk, bodyEq⟩ := FirTalos.Correctness.function_preserves_body adapted
  have params : tf.params.length = 1 := by rw [paramsEq]; simpa using one
  have results : tf.results.length = out.length := by rw [resultsEq]; simpa using outs
  rw [shape] at bodyOk
  cases other : FirTalos.instructions sm f [none] slow with
  | error e =>
    simp [FirTalos.instructions, FirTalos.instruction, first, fastOk, other, Bind.bind, Except.bind,
      pure, Except.pure] at bodyOk
  | ok slow' =>
    simp only [FirTalos.instructions, FirTalos.instruction, first, fastOk, other, Bind.bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at bodyOk
    subst bodyOk
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
    rw [bodyEq]
    simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, List.take_succ_cons, List.take_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have odd' : (1 : UInt32) &&& word = 1 := by rw [UInt32.and_comm]; exact odd
    simp [odd']
    apply Wasm.wp_iff_cons rfl
    refine run _ ⟨[.i32 word], tf.locals.map Wasm.ValueType.zero, []⟩ rfl ?_
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

open Fir.Wasm.Emit in
/-- The three functions that the linker installs do what the getter asks. -/
theorem naturalCalls {sm : Fir.Wasm.Module} {check high low : Nat} {tc th tl : Wasm.Function}
    {word : UInt32} (odd : word &&& 1 = 1)
    (checkOk : FirTalos.function sm ResidentNumeric.validateNaturalFunction = .ok tc)
    (highOk : FirTalos.function sm ResidentNumeric.naturalHighFunction = .ok th)
    (lowOk : FirTalos.function sm ResidentNumeric.naturalLowFunction = .ok tl)
    (noCheck : module.imports[check]? = none) (noHigh : module.imports[high]? = none)
    (noLow : module.imports[low]? = none)
    (atCheck : module.funcs[check - module.imports.length]? = some tc)
    (atHigh : module.funcs[high - module.imports.length]? = some th)
    (atLow : module.funcs[low - module.imports.length]? = some tl) :
    NaturalCalls env module check high low st word (word >>> 1) where
  check tail := by
    refine fast_runs (out := []) (fast' := [.ret]) (p := ResidentNumeric.validateNaturalFunction.params[0]!.1)
      rfl (by find_emitted_local) rfl rfl ?_ odd ?_ checkOk noCheck atCheck
    · simp [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
    · intro Q locals _ done
      simpa using done
  high tail := by
    refine fast_runs (out := [.i32 0]) (fast' := [.const 0, .ret])
      (p := ResidentNumeric.naturalHighFunction.params[0]!.1)
      rfl (by find_emitted_local) rfl rfl ?_ odd ?_ highOk noHigh atHigh
    · simp [FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
    · intro Q locals _ done
      simpa using done
  low tail := by
    have first : FirTalos.findFVar? (ResidentNumeric.naturalLowFunction.params.toList ++
      ResidentNumeric.naturalLowFunction.locals.toList) ResidentNumeric.naturalLowFunction.params[0]!.1 = some 0 := by
        find_emitted_local
    refine fast_runs (out := [.i32 (word >>> 1)]) (fast' := [.localGet 0, .const 1, .shrU, .ret])
      (p := ResidentNumeric.naturalLowFunction.params[0]!.1)
      (fast := [.localGet ResidentNumeric.naturalLowFunction.params[0]!.1, .i32Const .uint32 1, .i32ShrU, .ret])
      rfl first rfl rfl ?_ odd ?_ lowOk noLow atLow
    · simp [FirTalos.instructions, FirTalos.instruction, first, Bind.bind, Except.bind, pure, Except.pure]
    · intro Q locals local_ done
      have get : ({ locals with values := [] } : Wasm.Locals).get 0 = some (.i32 word) := by simpa using local_
      simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
      exact done

/-! ### The host's answer -/

/-- As `ObjectWF` demands: a natural that fits a tagged word is not an object. -/
def LargeNaturals (h : Heap .bits32) : Prop :=
  ∀ (l : Nat) (c : HeapCell .bits32) (n : Nat), h[l]? = some c → c.live = true → c.object = .natural n →
    WordSize.bits32.maxTaggedPayload < n

theorem largeNaturals {m : Spec.Module} {rt : Runtime .bits32} {roots : Roots} (wf : HeapWF m rt roots) :
    LargeNaturals rt.heap := by
  obtain ⟨o, own⟩ := wf
  intro l c n cell live isNatural
  have obj := (own.coherent l c cell live).1
  rw [isNatural] at obj
  exact obj

end FirTalos.ResidentArrayReads

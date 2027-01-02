import Batteries.Tactic.OpenPrivate
import FirTalos.Adapter
import FirTalos.ConcreteResidentMemory
import FirTalos.Binary.NatDivInterval
import FirTalos.Binary.NatDivInputs

/-! # The overlapping word transfers in divScan and divRestore -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivTransfer

open Wasm Fir.Wasm.Emit.ResidentNatArithmetic
open private divAddrLocal divScan divScanWords divRestore rawLocal divAux64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic

def worker (q : Bool) := if q then divGenericFunction else modGenericFunction

def move (undo : Bool) : List Fir.Wasm.Instruction :=
  [.localGet divAddrLocal, .localGet divAddrLocal,
   .i64Load .uint64 (if undo then 0 else 8), .i64Store .uint64 (if undo then 8 else 0)]

def code (undo : Bool) : Program :=
  [.localGet 14, .localGet 14, .load64 (if undo then 0 else 8), .store64 (if undo then 8 else 0)]

theorem move_adapt (sm : Fir.Wasm.Module) (q undo : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels (move undo) = .ok (code undo) := by
  have addr : findFVar? ((worker q).params.toList ++ (worker q).locals.toList) divAddrLocal =
      some 14 := by cases q <;> decide
  simp only [move, code, instructions, instruction, addr, Bind.bind, Except.bind, pure, Except.pure]

def transfer (m : Mem) (p : UInt32) (undo : Bool) : Mem :=
  if undo then m.write64 (p+8) (m.read64 p) else m.write64 p (m.read64 (p+8))

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {ls : Locals}

/-- The load occurs before the store in both traversal directions. -/
theorem move_wp {p : UInt32} (undo : Bool)
    (addr : ls.get 14 = some (.i32 p))
    (bounds : p.toNat + 16 ≤ st.mem.pages * 65536)
    (k : wp n rest Q {st with mem := transfer st.mem p undo} ls env) :
    wp n (code undo ++ rest) Q st ls env := by
  have next : (Locals.mk ls.params ls.locals (.i32 p :: ls.values)).get 14 =
      some (.i32 p) := addr
  have lo : ¬ (p.toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
    change ¬ (p.toNat + 0 + 8 > _)
    omega
  have hi : ¬ (p.toNat + (8 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
    change ¬ (p.toNat + 8 + 8 > _)
    omega
  cases undo <;>
    simp only [code, List.cons_append, List.nil_append, wp_localGet_cons, addr, next,
      Bool.false_eq_true, ↓reduceIte, wp_load64_cons, wp_store64_cons,
      lo, hi, UInt32.add_zero] <;> exact k

/-- Extract the four instructions at the two overlapping copies, including
the address local, from the emitted loop rather than assuming an index. -/
def emittedMove (undo : Bool) : List Fir.Wasm.Instruction :=
  let loop := if undo then divRestore[(divScanWords true).length + 4]? else divScan[15]?
  match loop with
  | some (.loop _ body) => (body.drop (if undo then 12 else 8)).take 4
  | _ => []

theorem emitted_move_wp {p : UInt32} {sm : Fir.Wasm.Module} {q undo : Bool}
    {labels : LabelContext} {body : Program}
    (adapt : instructions sm (worker q) labels (emittedMove undo) = .ok body)
    (addr : ls.get 14 = some (.i32 p))
    (bounds : p.toNat + 16 ≤ st.mem.pages * 65536)
    (k : wp n rest Q {st with mem := transfer st.mem p undo} ls env) :
    wp n (body ++ rest) Q st ls env := by
  have eq : emittedMove undo = move undo := by cases undo <;> rfl
  rw [eq, move_adapt] at adapt
  cases adapt
  exact move_wp undo addr bounds k

/-- Exit from the undo pass writes back the displaced word saved in
divAux64Local. This store happens before testing whether to allocate. -/
theorem restore_last_wp {p : UInt32} {v : UInt64} {sm : Fir.Wasm.Module} {q : Bool}
    {labels : LabelContext} {body : Program}
    (adapt : instructions sm (worker q) labels
        (divRestore.drop ((divScanWords true).length + 5)) = .ok body)
    (addr : ls.get 12 = some (.i32 p)) (word : ls.get 20 = some (.i64 v))
    (bounds : p.toNat + 40 ≤ st.mem.pages * 65536)
    (k : wp n rest Q {st with mem := st.mem.write64 (p+32) v} ls env) :
    wp n (body ++ rest) Q st ls env := by
  have last : divRestore.drop ((divScanWords true).length + 5) =
      [.localGet rawLocal, .localGet divAux64Local, .i64Store .uint64 32] := by rfl
  have pIdx : findFVar? ((worker q).params.toList ++ (worker q).locals.toList) rawLocal =
      some 12 := by cases q <;> decide
  have vIdx : findFVar? ((worker q).params.toList ++ (worker q).locals.toList) divAux64Local =
      some 20 := by cases q <;> decide
  simp only [last, instructions, instruction, pIdx, vIdx, Bind.bind, Except.bind, pure,
    Except.pure, Except.ok.injEq] at adapt
  have next : (Locals.mk ls.params ls.locals (.i32 p :: ls.values)).get 20 =
      some (.i64 v) := word
  have ok : ¬ (p.toNat + (32 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
    change ¬ (p.toNat + 32 + 8 > _)
    omega
  rw [← adapt]
  simp only [List.cons_append, List.nil_append, wp_localGet_cons, addr, next, wp_store64_cons,
    ok, ↓reduceIte]
  exact k

open Fir.LeanIR Fir.Compiler.Primitives Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Binary.NatDivInputs

/-- At every preload or unload index, derive the two-limb bound from the
original linked heap. This holds during the loop, when the current bytes
need not represent the original number and only the page count is kept. -/
theorem move_at_index {tables : ClosureTables} {s : MemoryState} {am : AddrMap}
    {h : Spec.Heap .bits32} {l r : Spec.Location} {a b : Word32} {c d : Spec.HeapCell .bits32}
    {x y i : Nat} {left right : Header} {initial : Mem}
    (heap : HeapRel tables h s am) (memory : ResidentMemoryRel s initial)
    (pages : initial.pages ≤ st.mem.pages)
    (va : SpecValueRel am (.word32 a) (.object (.heap l)))
    (vb : SpecValueRel am (.word32 b) (.object (.heap r)))
    (la : LiveValue h (.object (.heap l))) (lb : LiveValue h (.object (.heap r)))
    (ca : h[l]? = some c) (cb : h[r]? = some d)
    (xa : c.object = .natural x) (yb : d.object = .natural y)
    (ra : s.readLiveHeader a = .ok left) (rb : s.readLiveHeader b = .ok right)
    (order : y < x) (counts : right.aux1.toNat ≤ left.aux1.toNat)
    (idx : i + 1 < right.aux1.toNat)
    {sm : Fir.Wasm.Module} {q undo : Bool} {labels : LabelContext} {body : Program}
    (adapt : instructions sm (worker q) labels (emittedMove undo) = .ok body) :
    let offset := left.aux1.toNat - right.aux1.toNat + i
    let p := UInt32.ofNat (a.value + 32 + 8 * offset)
    ls.get 14 = some (.i32 p) →
    wp n rest Q {st with mem := transfer st.mem p undo} ls env →
    wp n (body ++ rest) Q st ls env := by
  intro offset p addr k
  apply emitted_move_wp adapt addr _ k
  have room := (dividend_frame heap va vb la lb ca cb xa yb ra rb order).2
    (offset+1) (by unfold offset; omega)
  have last : a.value + 32 + 8 * (offset+1) + 8 ≤ s.memory.size :=
    Nat.le_trans room.1 heap.frontier.cursorInBounds
  have exactAddr : p.toNat = a.value + 32 + 8 * offset :=
    UInt32.toNat_ofNat_of_lt' (by have := memory.size_le; omega)
  have size : s.memory.size = initial.pages * 65536 := memory.size_eq
  omega

end FirTalos.Binary.NatDivTransfer

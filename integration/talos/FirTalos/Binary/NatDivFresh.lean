import FirTalos.Binary.NatDivBuffer

/-! # The fresh left-operand copy for division by one and remainder by zero or a larger divisor -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivFresh
open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Linking FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.NatDivPreload (ptr addr_eq)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open private load_ok from FirTalos.Binary.NatDivRead
open private leftParam leftCountLocal indexLocal divOutLocal divLocal asNaturalObject
  limbAddress allocateNaturalLimbs divReturnFreshLeft from Fir.Wasm.Emit.ResidentNatArithmetic

def step : Program :=
  [.localGet 4, .localGet 2, .eq, .iff 0 0 [.br 2] []] ++ addr 13 ++ addr 0 ++
    [.load64 0, .store64 0, .localGet 4, .const 1, .add, .localSet 4, .br 0]

def copy (id : Nat) : Program :=
  [.localGet 0, .const 1, .and, .iff 0 0 [.localGet 0, .ret]
    ([.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 2,
      .call id, .localSet 13, .const 0, .localSet 4, .block 0 0 [.loop 0 0 step],
      .localGet 13] ++ retype)]

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) {id : Nat}
    (call : callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some id)
    (tag : String) (different : ((divLocal (tag ++ "Loop")).name ==
      (divLocal (tag ++ "Done")).name) = false) :
    instructions sm (worker q) labels (divReturnFreshLeft tag) = .ok (copy id) := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have a : findFVar? loc leftParam = some 0 := by unfold loc; cases q <;> decide
  have b : findFVar? loc leftCountLocal = some 2 := by unfold loc; cases q <;> decide
  have c : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have d : findFVar? loc divOutLocal = some 13 := by unfold loc; cases q <;> decide
  unfold loc at a b c d
  simp only [divReturnFreshLeft, allocateNaturalLimbs, limbAddress, asNaturalObject,
    List.cons_append, List.nil_append, instructions, instruction, a,b,c,d,call,
    findLabel?, different, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {a b : Word32} {x y i : Nat}
  {st : Store Unit} {m : Mem} {t : MemoryState} {Q : Assertion Unit}
  {out : UInt32} {rest : Program} {s : Keep} {w : Vars} {part limb raw aux : Value}

structure Saved where
  rhs : Value
  cmp : Value
  part : Value
  bit : Value
  limb : Value
  len : Value
  high : Value
  low : Value
  raw : Value
  tail : List Value

def loc (a b : Word32) (x : Nat) (s : Saved) (ix v : Value) : Locals :=
  ⟨[index a.value,index b.value], index (limbs x) :: s.rhs :: ix :: s.cmp :: s.part :: s.bit ::
    s.limb :: s.len :: s.high :: s.low :: s.raw :: v :: s.tail, []⟩

variable {f : Saved}

theorem one_wp (op : Operand st.mem a x) (buf : Buffer st.mem out x) (le : i ≤ limbs x)
    (k : if i = limbs x then Q (.Break 1 st (loc a b x f (index i) (.i32 out))) else
        Q (.Break 0 {st with mem := st.mem.write64 (ptr out i) (digit x i)}
          (loc a b x f (index (i+1)) (.i32 out)))) :
    wp n step Q st (loc a b x f (index i) (.i32 out)) {} := by
  have sz := op.size
  have cmp : UInt32.ofNat i = UInt32.ofNat (limbs x) ↔ i = limbs x := by
    rw [← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  simp (disch := omega) only [step, loc, index, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, wp_eq_cons, cmp]
  apply wp_iff_cons rfl
  split at k
  next done =>
    rw [ite_eq_left done, ite_eq_left (by decide : (1:UInt32) ≠ 0), wp_br_cons]
    exact k
  next more =>
    have lt : i < limbs x := by omega
    have cap := buf.size
    have ae := UInt32.toNat_ofNat_of_lt' a.isLt
    have inEq := addr_eq (UInt32.ofNat a.value) i (by omega)
    have outEq := addr_eq out i (by omega)
    have inOk := load_ok (r := UInt32.ofNat a.value) (m := st.mem)
      (by rwa [ae]) (by rw [ae]; exact op.room) lt
    have read : st.mem.read64 (ptr (UInt32.ofNat a.value) i) = digit x i := by
      unfold ptr; rw [ae]; exact op.words _ lt
    have add : 1 + UInt32.ofNat i = UInt32.ofNat (i+1) := by
      rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
    rw [ite_eq_right more, ite_eq_right (not_not.mpr rfl)]
    simp (disch := omega) only [wp_nil, List.take_zero, List.drop_zero, List.nil_append,
      addr, List.cons_append, wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?,
      List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ,
      List.set_cons_zero, wp_const_cons, wp_add_cons, wp_shl_cons, wp_load64_cons, inEq,
      outEq, inOk, load_ok buf.size buf.room lt, UInt32.add_zero, read, wp_store64_cons,
      add, wp_br_cons]
    exact k

theorem loop_wp (buf : Buffer st.mem out x) (keep : Preserved st.mem out x a x)
    (big : 2^31 ≤ x)
    (k : wp n rest Q {st with mem := fill out x st.mem (limbs x)}
      (loc a b x f (index (limbs x)) (.i32 out)) {}) :
    wp n (.block 0 0 [.loop 0 0 step] :: rest) Q st (loc a b x f (index 0) (.i32 out)) {} := by
  let inv : AssertionF Unit := fun cur ls => ∃ j, j ≤ limbs x ∧
    cur = {st with mem := fill out x st.mem j} ∧ ls = loc a b x f (index j) (.i32 out)
  let fuel := fun (_ : Store Unit) (ls : Locals) =>
    match ls.locals[2]? with | some (.i32 v) => limbs x - v.toNat | _ => 0
  apply wp_block_cons
  apply wp_loop_cons inv fuel ⟨0,Nat.zero_le _,rfl,rfl⟩
  rintro _ _ ⟨j,le,rfl,rfl⟩
  have room : Buffer (fill out x st.mem j) out x :=
    ⟨buf.size,by rw [pages]; exact buf.room⟩
  apply one_wp (during_fill buf keep big le) room le
  split
  next done => subst j; exact k
  next more =>
    have := buf.size
    refine ⟨⟨j+1,by omega,rfl,rfl⟩,?_⟩
    change limbs x - (UInt32.ofNat (j+1)).toNat < limbs x - (UInt32.ofNat j).toNat
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

open private naturalRep_heap_lowBit_and_large from FirTalos.Binary.LinkerNatAddSubAlloc

theorem copy_wp {start g : Nat} {host : Store Host} {ix v : Value}
    (H : Allocators sm n g) (sv : StoreView start g host st)
    (base : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (k : Outcome H host st a b x y x Q) :
    wp n (copy H.big ++ rest) Q st (loc a b x f ix v) {} := by
  simp (disch := omega) only [copy, loc, index, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    List.getElem?_cons_zero, wp_const_cons, wp_and_cons]
  apply wp_iff_cons rfl
  cases left with
  | immediate fits eq =>
    rw [NaturalRep.immediate_lowBit fits eq, ite_eq_left (by decide : (1:UInt32) ≠ 0)]
    simp (disch := omega) only [wp_localGet_cons, Locals.get, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, List.getElem?_cons_zero,
      wp_ret_cons]
    have lt : x < 2^31 := by unfold maxImmediatePayload at fits; omega
    rw [Outcome, ite_eq_left lt, Nat.mul_comm 2] at k
    rw [eq]
    exact k
  | heap hdr adm =>
    obtain ⟨low,large⟩ := naturalRep_heap_lowBit_and_large adm
    have big : 2^31 ≤ x := large
    rw [low, ite_eq_right (not_not.mpr rfl)]
    simp (disch := omega) only [wp_localGet_cons, Locals.get, List.length_cons, List.length_nil,
      ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_zero,
      wp_const_cons]
    refine buffer_wp H sv base mem (.heap hdr adm) right big (Nat.le_refl _) ?_ ?_ ?_
    · rfl
    · exact k.weaken (fun _ _ h => h) (fun _ _ h => h)
    intro next out buf keep _ done
    simp (disch := omega) only [wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil,
      ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, wp_const_cons]
    apply loop_wp (f := f) (b := b) buf keep big
    simp (disch := omega) only [loc, wp_localGet_cons, Locals.get, List.length_cons,
      List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine retype_wp (rest := []) (v := out) ?_ ?_
    · rfl
    · exact done

end FirTalos.Binary.NatDivFresh

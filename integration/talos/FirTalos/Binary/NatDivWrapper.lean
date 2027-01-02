import FirTalos.Binary.NatDivRun

/-! # Public division and remainder wrappers -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivGeneric
open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Linking FirTalos.Linking.NatDecision FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open private divSingleLimbBody divMultiLimbBody from Fir.Wasm.Emit.ResidentNatArithmetic
open private naturalRep_heap_lowBit_and_large from FirTalos.Binary.LinkerNatAddSubAlloc

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {g start : Nat} {q : Bool}
  {host : Store Host} {st : Store Unit} {t : MemoryState} {a b : Word32} {x y : Nat}
  {Q : Assertion Unit} {rest : Program}


open FirTalos.Binary.LinkerNatAddSubAlloc FirTalos.Binary.HelperStays
open FirTalos.Correctness FirTalos.Linking.Joint.NatDiv
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Linking.NatMulDiv
open private instructions_divFunction divProgram from FirTalos.Binary.LinkerNatMulDiv
open private immediateMod checkedModFallback callGenericMod leftParam rightParam
  rawLocal savedScratchLocal objectResultLocal retypeRawResult from Fir.Wasm.Emit.ResidentNatArithmetic

variable {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop} {id z : Nat} {fn : Wasm.Function}

def fallback (id : Nat) : Program := [.localGet 0,.localGet 1,.call id,.ret]

def modCode (id make : Nat) : Program :=
  ResidentPrimitives.immediateNaturalPairDispatch 0 1
    (ResidentNat.immediateModProgram make) (fallback id)

theorem mod_adapted (H : Core sm n g)
    (call : callIndex? sm (.declaration ResidentNatArithmetic.modGenericName) = some id) :
    instructions sm ResidentNatArithmetic.modFunction [] ResidentNatArithmetic.modFunction.body =
      .ok (modCode id H.make) := by
  simp only [ResidentNatArithmetic.modFunction, ResidentBigNumeric.withImmediateNaturalPair,
    ResidentBigNumeric.bothImmediateNaturals, immediateMod, ResidentBigNumeric.immediateNaturalPayload,
    retypeRawResult, checkedModFallback, callGenericMod, List.cons_append, List.nil_append,
    instructions, instruction,H.makeAt,call, Bind.bind,Except.bind,pure,Except.pure]
  rfl

theorem fallback_wp {locals : List Value}
    (lt : limbs z < 536870908)
    (h : NatOpOutcome n R view full g host st z
      (Runs n id st (pair a b [])) (Traps n g id st (pair a b [])))
    (k : ∀ c, Returns n R view full g host st z c → Q c) :
    wp n (fallback id) Q st ⟨[index a.value,index b.value],locals,[]⟩ {} := by
  simp only [fallback,index,wp_localGet_cons,Locals.get,List.length_cons,List.length_nil,
    Nat.reduceAdd,Nat.reduceLT,↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero]
  cases h with
  | immediate fits run =>
    unfold Runs at run
    apply wp_call_tw run
    rintro _ _ ⟨rfl,rfl⟩
    rw [wp_ret_cons]
    exact k _ (.immediate fits)
  | allocated large s' rest addr st' placed rel run =>
    unfold Runs at run
    apply wp_call_tw run
    rintro _ _ ⟨rfl,rfl⟩
    rw [wp_ret_cons]
    exact k _ (.allocated large s' rest addr _ placed rel)
  | oom large lack marked same trap =>
    have align : align8 (headerBytes + naturalLimbBytes * (naturalLimbs z).length) = bytes z := by
      unfold bytes align8 headerBytes naturalLimbBytes; omega
    rw [align] at lack
    obtain ⟨miss,no⟩ := lack.resolve_left (Nat.not_le.mpr lt)
    exact wp_call_trap trap (k _ (.exhausted large miss no marked same))

def initMod (a b : Word32) : Locals := ⟨[index a.value,index b.value],[.i32 0,.i32 0,.i32 0],[]⟩

theorem mod_immediate (H : Core sm n g) (hx : x ≤ maxImmediatePayload)
    (hy : y ≤ maxImmediatePayload) (pages : 0 < st.mem.pages)
    (ret : Q (.Return st [index (Word32.encodeImmediate (x%y) ((Nat.mod_le x y).trans hx)).value])) :
    wp n (modCode id H.make ++ rest) Q st
      (initMod (Word32.encodeImmediate x hx) (Word32.encodeImmediate y hy)) {} := by
  have ex := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hx (by decide : maxImmediatePayload < UInt64.size))
  have ey := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hy (by decide : maxImmediatePayload < UInt64.size))
  have rep : ImmediateNaturalPairRel (Word32.encodeImmediate x hx) (Word32.encodeImmediate y hy)
      (.tagged (UInt64.ofNat x)) (.tagged (UInt64.ofNat y)) (UInt64.ofNat x) (UInt64.ofNat y) :=
    ⟨rfl,rfl,by rw [ex]; exact hx,by rw [ey]; exact hy,by simp [ex],by simp [ey]⟩
  let ls := initMod (Word32.encodeImmediate x hx) (Word32.encodeImmediate y hy)
  by_cases zero : y = 0
  · subst y
    refine ResidentNat.wp_immediateModDispatch_zero (locals := ls) (tail := []) rep ey rfl rfl ?_
    simpa only [index,Nat.mod_zero] using ret
  have eq : ResidentNat.immediateRemainderWord rep =
      UInt32.ofNat (Word32.encodeImmediate (x%y) ((Nat.mod_le x y).trans hx)).value := by
    unfold ResidentNat.immediateRemainderWord
    simp [ex,ey]
  have small := (Nat.mod_le x y).trans hx
  have run := ResidentNat.terminatesWith_makeNaturalImmediate_of_adapted (env := ({} : HostEnv Unit))
    (store := st) (tail := []) H.makeAdapted small H.makeLocal H.makeInstalled
  refine ResidentNat.wp_immediateModDispatch_nonzero (locals := ls) (tail := []) rep
    (by rwa [ey]) pages rfl rfl ?_ rfl rfl rfl ?_
  · rw [ex,ey,eq]; exact run
  · rw [eq]; exact ret

theorem pair_test (left : NaturalRep t a x) (right : NaturalRep t b y) :
    (1 &&& UInt32.ofNat b.value) &&& (1 &&& UInt32.ofNat a.value) ≠ 0 ↔
      x ≤ maxImmediatePayload ∧ y ≤ maxImmediatePayload := by
  cases left with
  | immediate f e =>
    rw [NaturalRep.immediate_lowBit f e]
    cases right with
    | immediate g e' =>
      rw [NaturalRep.immediate_lowBit g e']
      exact ⟨fun _ => ⟨f,g⟩,fun _ => by decide⟩
    | heap hdr adm =>
      obtain ⟨h,lt⟩ := naturalRep_heap_lowBit_and_large adm
      rw [h]; simp [Nat.not_le.mpr lt]
  | heap hdr adm =>
    obtain ⟨h,lt⟩ := naturalRep_heap_lowBit_and_large adm
    rw [h]; simp [Nat.not_le.mpr lt]

theorem mod_wp (H : Core sm n g) (mem : ResidentMemoryRel t st.mem)
    (left : NaturalRep t a x) (right : NaturalRep t b y) (pages : 0 < st.mem.pages)
    (go : ¬ (x ≤ maxImmediatePayload ∧ y ≤ maxImmediatePayload) →
      NatOpOutcome n R view full g host st (x%y)
        (Runs n id st (pair a b [])) (Traps n g id st (pair a b []))) :
    wp n (modCode id H.make ++ rest) (Returns n R view full g host st (x%y)) st (initMod a b) {} := by
  by_cases both : x ≤ maxImmediatePayload ∧ y ≤ maxImmediatePayload
  · have eq {p : Word32} {z : Nat} (h : NaturalRep t p z) (f : z ≤ maxImmediatePayload) :
        p = Word32.encodeImmediate z f := by
      cases h with
      | immediate _ e => exact e
      | heap hdr adm => exact False.elim ((Nat.not_le.mpr (naturalRep_heap_lowBit_and_large adm).2) f)
    rw [eq left both.1,eq right both.2]
    exact mod_immediate H both.1 both.2 pages (.immediate _)
  · simp only [modCode,initMod,ResidentPrimitives.immediateNaturalPairDispatch,
      ResidentPrimitives.immediateNaturalPairTest,index,List.cons_append,List.nil_append,
      wp_localGet_cons,wp_const_cons,wp_and_cons,Locals.get,List.length_cons,List.length_nil,
      Nat.reduceAdd,Nat.reduceLT,↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero]
    apply wp_iff_cons rfl
    rw [ite_eq_right (mt (pair_test left right).mp both)]
    refine fallback_wp (locals := [.i32 0,.i32 0,.i32 0])
      (Nat.lt_of_le_of_lt (count_mono (Nat.mod_le x y)) (count_lt mem left)) (go both) ?_
    intro c h
    have h₀ := h
    cases h <;> exact h₀

theorem div_wp (H : Core sm n g) (mem : ResidentMemoryRel t st.mem)
    (left : NaturalRep t a x) (right : NaturalRep t b y)
    (go : 0 < y → NatOpOutcome n R view full g host st (x/y)
      (Runs n id st (pair a b [])) (Traps n g id st (pair a b []))) :
    wp n (divProgram H.read.validateNaturalIdx id ++ rest)
      (Returns n R view full g host st (x/y)) st ⟨[index a.value,index b.value],[],[]⟩ {} := by
  simp only [divProgram,index,List.cons_append,List.nil_append,wp_localGet_cons,
    Locals.get,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,↓reduceIte,
    List.getElem?_cons_zero]
  apply wp_call_tw (terminatesWith_validateNatural H.read mem (word left))
  rintro _ _ ⟨rfl,rfl⟩
  simp only [wp_localGet_cons, Locals.get,List.length_cons,List.length_nil,Nat.reduceAdd,
    Nat.reduceLT,↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero]
  apply wp_call_tw (terminatesWith_validateNatural H.read mem (word right))
  rintro _ _ ⟨rfl,rfl⟩
  simp only [wp_localGet_cons, Locals.get,List.length_cons,List.length_nil,Nat.reduceAdd,
    Nat.reduceLT,↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero,wp_const_cons,
    wp_eq_cons,zero_iff right]
  apply wp_iff_cons rfl
  by_cases zero : y = 0
  · rw [ite_eq_left zero, ite_eq_left (by decide : (1:UInt32) ≠ 0),wp_const_cons,wp_ret_cons]
    rw [zero,Nat.div_zero]
    exact Returns.immediate (by decide : 0 ≤ maxImmediatePayload)
  · rw [ite_eq_right zero, ite_eq_right (not_not.mpr rfl)]
    refine fallback_wp (locals := [])
      (Nat.lt_of_le_of_lt (count_mono (Nat.div_le_self x y)) (count_lt mem left))
      (go (Nat.pos_of_ne_zero zero)) ?_
    intro c h
    have h₀ := h
    cases h <;> exact h₀

def publicFn (q : Bool) :=
  if q then ResidentNatArithmetic.divFunction else ResidentNatArithmetic.modFunction

structure Installed (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat) (q : Bool)
    extends Core sm n g where
  workerId : Nat
  workerFn : Wasm.Function
  actual : Fir.Wasm.Function
  workerAt : callIndex? sm (.declaration (worker q).name) = some workerId
  same : Same (worker q) actual
  adapted : FirTalos.function sm actual = .ok workerFn
  notImport : n.imports[workerId]? = none
  found : n.funcs[workerId-n.imports.length]? = some workerFn

theorem public_runs {actual : Fir.Wasm.Function} {tail : List Value}
    (H : Installed sm n g q) (alloc : Allocating n R view full ends start g) (rel : R host st)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (liveL : LiveNaturalBlock host.host.runtime.heap a x)
    (liveR : LiveNaturalBlock host.host.runtime.heap b y)
    (separate : WideFrame t a b x y)
    (same : Same (publicFn q) actual)
    (ad : FirTalos.function sm actual = .ok fn)
    (localFn : n.imports[id]? = none) (found : n.funcs[id-n.imports.length]? = some fn)
    (single : ∀ body P, 0 < y → y < x → y < 2^64 →
      instructions sm (worker q) [none] (divSingleLimbBody q) = .ok body →
      Outcome H.toAllocators host st a b x y (result q x y) P →
      wp n body P st (beginLoop q a b x y) {})
    (short : ∀ body P, 2^64 ≤ y → y < x → x.log2-y.log2 < 32 →
      instructions sm (worker q) [none] (divMultiLimbBody q) = .ok body →
      Outcome H.toAllocators host st a b x y (result q x y) P →
      wp n body P st (beginLoop q a b x y) {}) :
    NatOpOutcome n R view full g host st (result q x y)
      (Runs n id st (pair a b tail)) (Traps n g id st (pair a b tail)) := by
  have generic (pos : q = true → 0 < y) : NatOpOutcome n R view full g host st (result q x y)
      (Runs n H.workerId st (pair a b [])) (Traps n g H.workerId st (pair a b [])) :=
    worker_runs H.toCore alloc rel mem left right liveL liveR separate pos H.same H.adapted
      H.notImport H.found single short
  obtain ⟨code,h,params,locals,results,body⟩ := source same ad
  have two : fn.numParams = 2 := by unfold Wasm.Function.numParams; rw [params]; cases q <;> rfl
  have one : fn.results.length = 1 := by rw [results]; cases q <;> rfl
  apply of_body localFn found two one
  rw [body,two]
  unfold Wasm.Function.toLocals
  rw [locals]
  cases q
  case true =>
    have eq := instructions_divFunction H.read.validateNaturalAt
      (show callIndex? sm (.declaration ResidentNatArithmetic.divGenericName) = some H.workerId
        from H.workerAt)
    have codeEq := Except.ok.inj (h.symm.trans eq)
    rw [codeEq]
    exact div_wp H.toCore mem left right (fun positive => generic (fun _ => positive))
  case false =>
    have eq := mod_adapted H.toCore
      (show callIndex? sm (.declaration ResidentNatArithmetic.modGenericName) = some H.workerId
        from H.workerAt)
    have codeEq := Except.ok.inj (h.symm.trans eq)
    rw [codeEq]
    have pages : 0 < st.mem.pages := by
      obtain ⟨_,mem',mir⟩ := (alloc.store rel).memory
      have bound := mir.frontier.cursorInBounds
      rw [mir.cursor,mem'.size_eq] at bound
      have := alloc.startBase.trans (alloc.startLe rel)
      unfold heapBase at this
      unfold wasmPageBytes at bound
      omega
    exact mod_wp H.toCore mem left right pages (fun _ => generic (by simp))

/-- No remaining execution hypotheses for the repaired wide path, or
for early exits on zero divisors and ordered inputs. Includes arbitrary operand aliasing
when the comparison finds equality. -/
theorem public_boundary_runs {actual : Fir.Wasm.Function} {tail : List Value}
    (H : Installed sm n g q) (alloc : Allocating n R view full ends start g) (rel : R host st)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (liveL : LiveNaturalBlock host.host.runtime.heap a x)
    (liveR : LiveNaturalBlock host.host.runtime.heap b y)
    (separate : WideFrame t a b x y)
    (same : Same (publicFn q) actual)
    (ad : FirTalos.function sm actual = .ok fn)
    (localFn : n.imports[id]? = none) (found : n.funcs[id-n.imports.length]? = some fn)
    (domain : y = 0 ∨ x ≤ y ∨ 2^64 ≤ y ∧ 32 ≤ x.log2-y.log2) :
    NatOpOutcome n R view full g host st (result q x y)
      (Runs n id st (pair a b tail)) (Traps n g id st (pair a b tail)) :=
  public_runs H alloc rel mem left right liveL liveR separate same ad localFn found
    (by intros; omega) (by intros; omega)

end FirTalos.Binary.NatDivGeneric

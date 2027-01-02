module

public import Fir.Compiler.ArrayWriteHost
public import Fir.Compiler.PrimitiveHeap
public import Fir.Wasm.Concrete.SpecHeapRead
public import FirTalos.Binary.JointTable

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayEmptyObserve

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Linking.Joint

/-- A capacity argument used by the allocator host is either the immediate
encoding in its concrete word or a live source natural at the mapped address. -/
def Capacity (tables : ClosureTables) (s : MemoryState) (capW : Word32) (cap : Nat) : Prop :=
  (UInt32.ofNat capW.value = UInt32.ofNat (2 * cap + 1) ∧ cap ≤ maxImmediatePayload) ∨
    ∃ (h : Spec.Heap .bits32) (am : AddrMap) (l : Spec.Location) (c : Spec.HeapCell .bits32),
      MemRel true tables h s am ∧ h[l]? = some c ∧ c.live = true ∧
        c.object = .natural cap ∧ am l = some capW

private theorem hostNat_word32_cases {s : MemoryState} {p : Spec.Param}
    {capW : Word32} {cap : Nat}
    (nat : (hostWriteReader s).nat p (.word32 capW) = some cap) :
    (capW.value = 2 * cap + 1 ∧ cap ≤ maxImmediatePayload) ∨
      (capW.classify = .heap ∧ readObject s capW = some (.natural cap)) := by
  cases hType : paramType p with
  | scalar ty =>
    cases ty <;> simp [hostWriteReader, hType, decode, natContent] at nat
  | object | tagged | tobject | erased | void =>
    cases hClass : capW.classify with
    | immediate =>
      simp only [hostWriteReader, hType, decode, decodeWord, hClass] at nat
      cases hDecoded : capW.decodeImmediate? with
      | none => simp [hDecoded] at nat
      | some payload =>
        simp only [hDecoded, Option.bind_some] at nat
        by_cases fits : payload ≤ maxImmediatePayload
        · simp [fits, natContent] at nat
          subst cap
          have hPayload : capW.value / 2 = payload := by
            simpa [Word32.decodeImmediate?, hClass] using hDecoded
          have hOdd : capW.value % 2 = 1 := by
            by_contra hNotOdd
            have hNonzero : capW.value ≠ 0 := by
              intro hZero
              simp [Word32.classify, hZero] at hClass
            have hClass' :
                (if capW.value % target.heapAlignment = 0 then ObjectWordClass.heap
                  else ObjectWordClass.invalid) = ObjectWordClass.immediate := by
              simpa [Word32.classify, hNonzero, hNotOdd] using hClass
            by_cases hAligned : capW.value % target.heapAlignment = 0
            · simp [hAligned] at hClass'
            · simp [hAligned] at hClass'
          have hValue : capW.value = 2 * payload + 1 := by
            have hDivMod := Nat.mod_add_div capW.value 2
            omega
          have hFits : payload ≤ maxImmediatePayload := by
            have hWordBound : capW.value < wordModulus := capW.isLt
            unfold wordModulus at hWordBound
            unfold maxImmediatePayload
            omega
          exact .inl ⟨by omega, hFits⟩
        · simp [fits, natContent] at nat
    | heap =>
      simp only [hostWriteReader, hType, decode, decodeWord, hClass] at nat
      cases hRead : readObject s capW with
      | none => simp [hRead, natContent] at nat
      | some obj =>
        cases obj with
        | natural n =>
            simp [hRead, natContent] at nat
            have eq : n = cap := by simpa using nat
            subst cap
            exact .inr ⟨rfl, rfl⟩
        | _ => simp [hRead, natContent] at nat
    | sentinel => simp [hostWriteReader, hType, decode, decodeWord, hClass, natContent] at nat
    | invalid => simp [hostWriteReader, hType, decode, decodeWord, hClass, natContent] at nat

private theorem readObject_of_nat_cell {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {l : Spec.Location} {addr : Word32}
    {c : Spec.HeapCell .bits32} {n : Nat}
    (rel : HeapRel tables h s am) (map : am l = some addr)
    (cell : h[l]? = some c) (live : c.live = true) (heap : addr.classify = .heap)
    (obj : c.object = .natural n) :
    readObject s addr = some (.natural n) := by
  rw [Fir.Compiler.Primitives.readObject_eq rel map heap cell live]
  simp [obj, isLeaf]

private theorem nat_cell_of_readObject {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {l : Spec.Location} {addr : Word32}
    {c : Spec.HeapCell .bits32} {n : Nat}
    (rel : HeapRel tables h s am) (map : am l = some addr)
    (cell : h[l]? = some c) (live : c.live = true) (heap : addr.classify = .heap)
    (read : readObject s addr = some (.natural n)) :
    c.object = .natural n := by
  rw [Fir.Compiler.Primitives.readObject_eq rel map heap cell live] at read
  cases hObj : c.object with
  | natural value =>
    simp [isLeaf, hObj] at read
    cases read
    rfl
  | _ => simp [isLeaf, hObj] at read

private theorem checkedValue_not_scalar {v out : Spec.Value .bits32} {t : ImpureType}
    (typeNotScalar : ∀ st, t ≠ .scalar st)
    (checked : checkedValue v t = .ok out) :
    ∀ st, v ≠ .scalar st := by
  exact Fir.Compiler.Primitives.checked_word typeNotScalar checked

private theorem arrayAllocHostIn_alloc_inv {m : Spec.Module} {f : Name}
    {args : Array ConcreteValue} {s : MemoryState} {w : Nat} {reply : TargetReply}
    (host : arrayAllocHostIn m f args s w = reply)
    (nonrefuse : ∀ reason, reply ≠ .refuse reason) :
    ∃ (d : Spec.Decl) (cap : Nat), m.program.findDecl? f = some d ∧
      (ImpureType.ofExpr? d.type).any (admitsWrite (m.metaOf f).resultMode) = true ∧
      ∃ (op : WriteOp), writeOp f = some op ∧
        (op = .mkEmpty ∨ op = .emptyWithCapacity) ∧
        planWrite (hostWriteReader s) op (d.params.toList.zip args.toList) = some (.alloc cap) ∧
        execWriteHost #[] s w (.alloc cap) = reply := by
  unfold arrayAllocHostIn at host
  cases hAlloc : isArrayAlloc f with
  | false =>
    simp [hAlloc] at host
    exact False.elim (nonrefuse _ host.symm)
  | true =>
    simp [hAlloc] at host
    unfold arrayWriteHostIn at host
    cases hFind : m.program.findDecl? f with
    | none =>
      simp [hFind] at host
      exact False.elim (nonrefuse _ host.symm)
    | some d =>
      by_cases hAdmit : (ImpureType.ofExpr? d.type).any (admitsWrite (m.metaOf f).resultMode) = true
      · simp [hFind, hAdmit] at host
        cases hRow : writeOp f with
        | none =>
          simp [hRow] at host
          exact False.elim (nonrefuse _ host.symm)
        | some op =>
          simp only [hRow, Option.bind_some] at host
          cases hPlan : planWrite (hostWriteReader s) op (d.params.toList.zip args.toList) with
          | none =>
            simp [hPlan] at host
            exact False.elim (nonrefuse _ host.symm)
          | some plan =>
            simp [hPlan] at host
            obtain ⟨cap, planEq, p0, v0, p1, c, argsEq, noHeap, borrowed, nat⟩ :=
              planWrite_of_alloc ((isArrayAlloc_op hRow).mp hAlloc) hPlan
            subst plan
            exact ⟨d, cap, rfl, hAdmit, op, rfl,
              (isArrayAlloc_op hRow).mp hAlloc, hPlan, host⟩
      · have hFalse : (ImpureType.ofExpr? d.type).any (admitsWrite (m.metaOf f).resultMode) = false := by
          cases h : (ImpureType.ofExpr? d.type).any (admitsWrite (m.metaOf f).resultMode) <;> simp_all
        simp [hFind, hFalse] at host
        exact False.elim (nonrefuse _ host.symm)

private theorem list_length_two {α : Type} {xs : List α} (size : xs.length = 2) :
    ∃ a b, xs = [a, b] := by
  cases xs with
  | nil => simp at size
  | cons a rest =>
    cases rest with
    | nil => simp at size
    | cons b tail =>
      cases tail with
      | nil => exact ⟨a, b, rfl⟩
      | cons c rest => simp at size

private theorem list_pairs_second {α β : Type} {a0 a1 b0 b1 : α}
    {x0 x1 y0 y1 : β}
    (eq : [(a0, x0), (a1, x1)] = [(b0, y0), (b1, y1)]) :
    a1 = b1 ∧ x1 = y1 := by
  have tail : [(a1, x1)] = [(b1, y1)] := by
    injection eq
  have pair : (a1, x1) = (b1, y1) := by
    injection tail
  exact Prod.mk.inj pair

private theorem capacity_of_related_nat {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {p : Spec.Param} {capW : Word32} {cap : Nat}
    {v : Spec.Value .bits32} (mem : MemRel true tables h s am)
    (liveValue : LiveValue h v)
    (notScalar : ∀ st, v ≠ .scalar st)
    (related : SpecValueRel am (.word32 capW) v)
    (nat : (hostWriteReader s).nat p (.word32 capW) = some cap) :
    Capacity tables s capW cap := by
  cases related with
  | tagged payload fits =>
    rcases hostNat_word32_cases nat with immediate | heapRead
    · rcases immediate with ⟨value, _⟩
      have same : payload = cap := by
        simp only [Word32.encodeImmediate] at value
        omega
      subst cap
      exact .inl ⟨congrArg UInt32.ofNat value, by simpa using fits⟩
    · have hImm : (Word32.encodeImmediate payload fits).classify = .immediate := by
        simp
      exact (by rw [hImm] at heapRead; cases heapRead.1)
  | heap loc addr map heapClass =>
    rcases hostNat_word32_cases nat with immediate | heapRead
    · rcases immediate with ⟨value, _⟩
      have odd : capW.value % 2 = 1 := by omega
      have nonzero : capW.value ≠ 0 := by omega
      have hImm : Word32.classify capW = .immediate := by
        simp [Word32.classify, nonzero, odd]
      cases heapClass.symm.trans hImm
    · rcases heapRead with ⟨_, read⟩
      obtain ⟨cellValue, cell, live⟩ := liveValue loc rfl
      have obj : cellValue.object = .natural cap :=
        nat_cell_of_readObject mem.1 map cell live heapClass read
      exact .inr ⟨h, am, loc, cellValue, mem, cell, live, obj, map⟩
  | erased =>
    rcases hostNat_word32_cases nat with immediate | heapRead
    · simp [Word32.zero] at immediate
    · rcases heapRead with ⟨classify, _⟩
      rw [Word32.classify_zero] at classify
      cases classify
  | uint8 value => exact False.elim (notScalar _ rfl)
  | uint16 value => exact False.elim (notScalar _ rfl)
  | uint32 value => exact False.elim (notScalar _ rfl)
  | usize value => exact False.elim (notScalar _ rfl)

/-- A successful non-refusing allocation host call decodes its second argument
from the actual declaration and its related live source value. -/
theorem arrayAllocHost_reply_cap {m : Spec.Module} {tables : ClosureTables} {name : Name}
    {first capW : Word32} {s : MemoryState} {w : Nat} {reply : TargetReply}
    (typed : TypedCall m tables name #[.word32 first, .word32 capW] s)
    (host : arrayAllocHostIn m name #[.word32 first, .word32 capW] s w = reply)
    (nonrefuse : ∀ reason, reply ≠ .refuse reason) :
    ∃ cap, Capacity tables s capW cap ∧ execWriteHost #[] s w (.alloc cap) = reply := by
  rcases typed with ⟨q, h, am, nameEq, wellFormed, qTyped, liveArgs, _, mem, values⟩
  subst name
  rcases wellFormed with ⟨_, d, found, _, paramsEq, _, _, _, env, bind⟩
  obtain ⟨dHost, cap, foundHost, admitted, op, opRow, kind, plan, hostRun⟩ :=
    arrayAllocHostIn_alloc_inv host nonrefuse
  have dEq : dHost = d := Option.some.inj (foundHost.symm.trans found)
  subst dHost
  obtain ⟨bindSize, bindTyped⟩ := Fir.LeanIR.Spec.RC.bindParams_typed bind
  have argsSize : q.args.size = 2 := by simpa using values.1.symm
  have dParamsSize : d.params.size = 2 := by
    rw [← paramsEq]
    exact bindSize.trans argsSize
  have dParamsListSize : d.params.toList.length = 2 := by simpa using dParamsSize
  have argsListSize : q.args.toList.length = 2 := by simpa using argsSize
  obtain ⟨d0, d1, dParamsList⟩ := list_length_two dParamsListSize
  obtain ⟨v0, v1, argsList⟩ := list_length_two argsListSize
  have qParamsList : q.params.toList = [d0, d1] := by
    rw [paramsEq]
    exact dParamsList
  obtain ⟨capPlan, planEq, p0, c0, p1, c1, planPairs, noHeap, borrowable, nat⟩ :=
    planWrite_of_alloc kind plan
  have capEq : capPlan = cap := by
    injection planEq with hCap
    exact hCap.symm
  subst capPlan
  have pairs : [(d0, .word32 first), (d1, .word32 capW)] = [(p0, c0), (p1, c1)] := by
    simpa [dParamsList] using planPairs
  obtain ⟨pEq, cEq⟩ := list_pairs_second pairs
  subst p1
  subst c1
  have valueAtOne : q.args[1] = v1 := by
    rw [← Array.getElem_toList (xs := q.args) (i := 1) (by omega)]
    simp [argsList]
  have related : SpecValueRel am (.word32 capW) v1 := by
    have atOne := values.2 1 (by simp) (by omega)
    simpa [valueAtOne] using atOne
  have sourcePair : (d1, v1) ∈ q.params.toList.zip q.args.toList := by
    rw [qParamsList, argsList]
    simp
  obtain ⟨t, checkedOut, typeEq, checked⟩ := bindTyped (d1, v1) sourcePair
  have paramTypeEq : paramType d1 = t := by simp [paramType, typeEq]
  have paramNotScalar : ∀ st, paramType d1 ≠ .scalar st := by
    intro st hScalar
    have nat' : (hostWriteReader s).nat d1 (.word32 capW) = some cap := by
      simpa [paramTypeEq] using nat
    cases st <;> simp [hostWriteReader, hScalar, decode, natContent] at nat'
  have typeNotScalar : ∀ st, t ≠ .scalar st := by
    intro st hScalar
    exact paramNotScalar st (paramTypeEq.trans hScalar)
  have notScalar : ∀ st, v1 ≠ .scalar st :=
    checkedValue_not_scalar typeNotScalar checked
  have liveValue : LiveValue h v1 := by
    apply Fir.Compiler.Primitives.LiveArgs.value liveArgs
    rw [← valueAtOne]
    exact Array.getElem_mem (by omega)
  refine ⟨cap, capacity_of_related_nat mem liveValue notScalar related nat, ?_⟩
  exact hostRun
end FirTalos.Binary.ArrayEmptyObserve

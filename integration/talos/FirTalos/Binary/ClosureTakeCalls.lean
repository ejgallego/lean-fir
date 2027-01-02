module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.ClosureTakeStart
public import FirTalos.Binary.ClosureIncrement
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.CoreHelperStays

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Binary.HelperStays
open FirTalos.Binary.CoreHelperStays (CallsRuntime CallsRuntimeOne)

open private closureDescriptorApplicationBody beginClosureApplication checkedClosureWord
  retainClosureCapture liveClosureBody requireFlag loadFlags equalsConst
  from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (clearClosureApplication)
open Fir.Wasm.Emit.ResidentRuntime (retainClosureCaptures)
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open Fir.Wasm.Emit.ResidentRuntime (takeClosureApplicationFunction ClosureApplicationGlobals
  ClosureApplicationGlobals.mk closureHeapBody)
open Fir.Wasm.Emit.ResidentRuntime (offset)
open private callsRuntime_append from FirTalos.Binary.CoreHelperStays

private theorem callsRuntime_of_mem {xs : List Instruction} {op : RuntimeOp}
    {i : Instruction} (mem : i ∈ xs) (call : CallsRuntimeOne op i) :
    CallsRuntime op xs := by
  induction xs with
  | nil => cases mem
  | cons hd tl ih =>
      rw [CallsRuntime]
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl call
      · exact .inr (ih mem)

private theorem retainCaptures_calls_increment {desc : Array AbiKind}
    (has : ∃ k ∈ desc, k.isObjectField = true) :
    CallsRuntime (.inc 1 true) (retainClosureCaptures desc) := by
  obtain ⟨k, hk, hkObj⟩ := has
  have hkList : k ∈ desc.toList := Array.mem_toList_iff.mpr hk
  obtain ⟨i, hGet⟩ := List.mem_iff_getElem?.mp hkList
  have pairMem : (k, i) ∈ desc.toList.zipIdx :=
    (List.mem_zipIdx_iff_getElem?).2 hGet
  let retained := Instruction.ifElse []
    [.localGet objectParam, .i32Load .tobject
      (offset <| Fir.Wasm.Concrete.headerBytes + Fir.Wasm.Concrete.captureSlotBytes * i),
      .call (.runtime (.inc 1 true))]
  have retainedMem : retained ∈ retainClosureCapture i := by
    simp [retained, retainClosureCapture, equalsConst, offset,
      Fir.Wasm.Concrete.headerBytes, Fir.Wasm.Concrete.captureSlotBytes]
  have retainedCalls : CallsRuntimeOne (.inc 1 true) retained := by
    simp [retained, CallsRuntimeOne, CallsRuntime]
  have retainedFlatMem : retained ∈
      desc.toList.zipIdx.flatMap (fun p =>
        if p.1.isObjectField then retainClosureCapture p.2 else []) := by
    apply List.mem_flatMap.mpr
    refine ⟨(k, i), pairMem, ?_⟩
    simp only [hkObj, ↓reduceIte]
    exact retainedMem
  unfold retainClosureCaptures
  exact callsRuntime_of_mem retainedFlatMem retainedCalls

private theorem beginClosureApplication_calls_increment
    {globs : ClosureApplicationGlobals} {desc : Array AbiKind} {body : List Instruction}
    (hBeg : beginClosureApplication globs desc true = .ok body)
    (has : ∃ k ∈ desc, k.isObjectField = true) :
    CallsRuntime (.inc 1 true) body := by
  unfold beginClosureApplication at hBeg
  simp only [Bind.bind, Except.bind] at hBeg
  cases hCount : checkedClosureWord .captureCount (projectedCaptureCount desc) with
  | error _ => rw [hCount] at hBeg; cases hBeg
  | ok pc =>
      rw [hCount] at hBeg
      simp only [pure, Except.pure, Except.ok.injEq] at hBeg
      subst body
      have hCapture := retainCaptures_calls_increment has
      simp [CallsRuntime, CallsRuntimeOne, hCapture, callsRuntime_append,
        clearClosureApplication, loadFlags, equalsConst, offset]

private theorem descriptorBody_calls_increment
    (ds : Array (Array AbiKind)) (globs : ClosureApplicationGlobals)
    (idx : Nat) (body : List Instruction) (target : Nat) (desc : Array AbiKind)
    (hBody : closureDescriptorApplicationBody ds globs idx true = .ok body)
    (hLe : idx ≤ target) (hAt : ds[target]? = some desc)
    (hCapture : ∃ k ∈ desc, k.isObjectField = true) :
    CallsRuntime (.inc 1 true) body := by
  have hIdx : idx < ds.size := by
    have hTarget := (Array.getElem?_eq_some_iff.mp hAt).1
    omega
  unfold closureDescriptorApplicationBody at hBody
  simp only [hIdx, ↓reduceDIte, Bind.bind, Except.bind] at hBody
  cases hId : checkedClosureWord .descriptorIndex idx with
  | error _ => rw [hId] at hBody; cases hBody
  | ok idW =>
      rw [hId] at hBody
      cases hFixed : checkedClosureWord .captureCount ds[idx].size with
      | error _ => rw [hFixed] at hBody; cases hBody
      | ok fixedW =>
          rw [hFixed] at hBody
          cases hBeg : beginClosureApplication globs ds[idx] true with
          | error _ => rw [hBeg] at hBody; cases hBody
          | ok begBody =>
              rw [hBeg] at hBody
              cases hRest : closureDescriptorApplicationBody ds globs (idx + 1) true with
              | error _ => rw [hRest] at hBody; cases hBody
              | ok restBody =>
                  rw [hRest] at hBody
                  simp only [pure, Except.pure, Except.ok.injEq] at hBody
                  subst body
                  by_cases hCurrent : idx = target
                  · have hDescEq : ds[idx] = desc := by
                      have hAt' : ds[idx]? = some desc := by rw [hCurrent]; exact hAt
                      have hAt'' : some ds[idx] = some desc :=
                        (Array.getElem?_eq_getElem (by omega)).symm.trans hAt'
                      exact Option.some.inj hAt''
                    have hHere : ∃ k ∈ ds[idx], k.isObjectField = true := by
                      simpa [hDescEq] using hCapture
                    have hBegCalls := beginClosureApplication_calls_increment hBeg hHere
                    have hBegNode : CallsRuntimeOne (.inc 1 true)
                        (.ifElse begBody [.unreachable]) := by
                      simp [CallsRuntimeOne, CallsRuntime, hBegCalls]
                    have hBegList : CallsRuntime (.inc 1 true)
                        [.ifElse begBody [.unreachable]] := by
                      rw [CallsRuntime]
                      exact Or.inl hBegNode
                    have hInner : CallsRuntime (.inc 1 true)
                        (([.localGet objectParam,
                            .i32Load .uint32 (offset Fir.Wasm.Concrete.headerAux2Offset)] ++
                          equalsConst .uint32 fixedW) ++
                          [.ifElse begBody [.unreachable]]) := by
                      rw [callsRuntime_append]
                      exact Or.inr hBegList
                    have hOuterNode : CallsRuntimeOne (.inc 1 true)
                        (.ifElse
                          (([.localGet objectParam,
                              .i32Load .uint32 (offset Fir.Wasm.Concrete.headerAux2Offset)] ++
                            equalsConst .uint32 fixedW) ++
                            [.ifElse begBody [.unreachable]])
                          restBody) := by
                      simp only [CallsRuntimeOne]
                      exact Or.inl hInner
                    have hOuterList : CallsRuntime (.inc 1 true)
                        [.ifElse
                          (([.localGet objectParam,
                          .i32Load .uint32 (offset Fir.Wasm.Concrete.headerAux2Offset)] ++
                            equalsConst .uint32 fixedW) ++
                            [.ifElse begBody [.unreachable]])
                          restBody] := by
                      rw [CallsRuntime]
                      exact Or.inl hOuterNode
                    change CallsRuntime (.inc 1 true)
                      (([.localGet objectParam,
                          .i32Load .uint32 (offset Fir.Wasm.Concrete.headerAux3Offset)] ++
                        equalsConst .uint32 idW) ++
                        [.ifElse
                          (([.localGet objectParam,
                            .i32Load .uint32 (offset Fir.Wasm.Concrete.headerAux2Offset)] ++
                            equalsConst .uint32 fixedW) ++
                            [.ifElse begBody [.unreachable]])
                          restBody])
                    rw [callsRuntime_append]
                    exact Or.inr hOuterList
                  · have hNextLe : idx + 1 ≤ target := by omega
                    have hRestCalls := descriptorBody_calls_increment ds globs
                      (idx + 1) restBody target desc hRest hNextLe hAt hCapture
                    have hOuterNode : CallsRuntimeOne (.inc 1 true)
                        (.ifElse
                          (([.localGet objectParam,
                              .i32Load .uint32 (offset Fir.Wasm.Concrete.headerAux2Offset)] ++
                            equalsConst .uint32 fixedW) ++
                            [.ifElse begBody [.unreachable]])
                          restBody) := by
                      simp only [CallsRuntimeOne]
                      exact Or.inr hRestCalls
                    have hOuterList : CallsRuntime (.inc 1 true)
                        [.ifElse
                          (([.localGet objectParam,
                              .i32Load .uint32 (offset Fir.Wasm.Concrete.headerAux2Offset)] ++
                            equalsConst .uint32 fixedW) ++
                            [.ifElse begBody [.unreachable]])
                          restBody] := by
                      rw [CallsRuntime]
                      exact Or.inl hOuterNode
                    change CallsRuntime (.inc 1 true)
                      (([.localGet objectParam,
                          .i32Load .uint32 (offset Fir.Wasm.Concrete.headerAux3Offset)] ++
                        equalsConst .uint32 idW) ++
                        [.ifElse
                          (([.localGet objectParam,
                              .i32Load .uint32 (offset Fir.Wasm.Concrete.headerAux2Offset)] ++
                            equalsConst .uint32 fixedW) ++
                            [.ifElse begBody [.unreachable]])
                          restBody])
                    rw [callsRuntime_append]
                    exact Or.inr hOuterList
termination_by ds.size - idx
decreasing_by omega

/-- Any owned capture in a selected descriptor causes the emitted take
helper to contain a runtime increment call. -/
theorem take_has_increment {ds : Array (Array AbiKind)} {obj rem : Nat} {tf : Function}
    (emitted : takeClosureApplicationFunction ds
      (ClosureApplicationGlobals.mk obj rem) true = .ok tf)
    (has : ∃ desc ∈ ds, ∃ k ∈ desc, k.isObjectField = true) :
    CallsRuntime (.inc 1 true) tf.body := by
  obtain ⟨desc, hDescMem, k, hk, hkObj⟩ := has
  obtain ⟨target, targetLt, targetEq⟩ := Array.mem_iff_getElem.mp hDescMem
  have hTarget : ds[target]? = some desc := by
    rw [Array.getElem?_eq_getElem targetLt, targetEq]
  unfold takeClosureApplicationFunction at emitted
  simp only [Bind.bind, Except.bind] at emitted
  cases hBody : closureDescriptorApplicationBody ds
      (ClosureApplicationGlobals.mk obj rem) 0 true with
  | error _ => rw [hBody] at emitted; cases emitted
  | ok body =>
      rw [hBody] at emitted
      simp only [pure, Except.pure, Except.ok.injEq] at emitted
      subst tf
      have hCalls := descriptorBody_calls_increment ds
        (ClosureApplicationGlobals.mk obj rem) 0 body target desc hBody
        (Nat.zero_le _) hTarget ⟨k, hk, hkObj⟩
      simp [closureHeapBody, liveClosureBody, requireFlag, loadFlags, equalsConst,
        offset, CallsRuntime, CallsRuntimeOne, hCalls]

end FirTalos.Linking

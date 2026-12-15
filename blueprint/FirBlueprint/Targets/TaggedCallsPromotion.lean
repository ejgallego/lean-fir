import FirBlueprint.Targets.UnpaidExample

/-! Promotion of the first natural above the immediate range. A certificate
for 39 bytes and a machine with 39 free bytes are different conditions. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness FirBlueprint.Contracts
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.TaggedCalls

open NatFragment.Body (AtCursor)
open NatFragment.Provider (witness)
open MixedArithmetic (startAt lanes prepareAt)

/-- For one actual compilation, the named interpreter reaches the full
terminal state just before its sixth fuel unit. The same fresh entry
admits a 39-byte budget, but the result needs 40 bytes. -/
theorem promotedNamed :
    ∃ sym target hosts ctx fn,
      lowerSupported (program .plus) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∃ spec : Export .plus ctx sym fn target hosts,
        let start := initialStore sym target.wasmModule (handler .plus)
        let args := #[input 2147483647, input 1]
        ∃ middle heap l r w src,
          let st := replaceHeap start heap
          allocateNatural start.host.runtime.heap 2147483647 = .ok (middle,l) ∧
          allocateNatural middle 1 = .ok (heap,r) ∧ heap.heapCursor = 1024 ∧
          LCNFEntryCondition spec (implementation .plus) [] 39 {}
            (inputs 2147483647 1) st w (params l r) ∧
          (result .plus 2147483647 1).cost = 40 ∧
          runProgram 5 validationExternals (program .plus) name args {} = .outOfFuel src ∧
          src.runtime = final .plus 2147483647 1 {} ∧ src.frames = [] ∧
          (∀ fuel obs, runProgram fuel validationExternals (program .plus) name args {} = .done obs ↔
            6 ≤ fuel ∧ obs = expected .plus 2147483647 1 {}) ∧
          ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
            st (params l r ++ tail) (fun last vs =>
              RefinedReturnPost src.runtime (output .plus 2147483647 1 {}) .tobject tail last vs ∧
              last.host.runtime.heap.heapCursor = 1064) := by
  obtain ⟨sym,target,hosts,ctx,fn,low,valid,ad,res,row,spec,same,root,localEq⟩ := compiled .plus
  obtain ⟨middle,heap,l,r,w,src,first,second,cursor,_,_,ready,steps,rt,_,empty,_,runs,done⟩ :=
    namedInvocation (a := 2147483647) (b := 1) row spec same root localEq (by decide) (by decide)
  have atBase : heap.heapCursor = 1024 := cursor
  refine ⟨_,_,_,_,_,low,valid,ad,res,spec,middle,heap,l,r,w,src,first,second,atBase,
    (NumericBody.reprice spec ready).mpr ?_, ?_, SourceFuel.exhausted_iff.mpr steps,
    rt,empty,runs,?_⟩
  · change heap.heapCursor + 39 ≤ wordModulus
    rw [atBase]
    decide
  · rw [charge .plus (by decide) (by decide)]
    rfl
  · rw [atBase] at done
    exact done

/-- Both sides of the aligned cutoff are attainable. -/
theorem promotionFrontiers :
    AtCursor (wordModulus - 40) ∧ AtCursor (wordModulus - 32) := by
  unfold AtCursor
  decide

/-- At every valid shifted frontier, a positive-fuel run succeeds exactly
when the 40 bytes fit. The largest aligned shortfall case leaves 32 bytes. -/
theorem promotedBoundary :
    ∃ sym target hosts,
      lowerSupported (program .plus) = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ cursor, AtCursor cursor → ∀ gas tail,
        let st := startAt sym target.wasmModule (handler .plus) cursor
        let args := lanes (a := 2147483647) (b := 1) (by decide) (by decide)
        let ran := Wasm.run (gas + 1) target.wasmModule 1 st (args ++ tail) hosts.env
        ((∃ vs last, ran = .Success vs last) ↔ cursor + 40 ≤ wordModulus) ∧
        (wordModulus < cursor + 40 →
          cursor + 32 ≥ wordModulus ∧
          ran = failure st (.target (.addressSpaceExhausted (cursor + 40)))) := by
  obtain ⟨sym,target,hosts,_,_,low,valid,ad,res,row,spec,same,_,_⟩ := compiled .plus
  refine ⟨_,_,_,low,valid,ad,res,?_⟩
  intro cursor aligned gas tail st args ran
  have ha : 2147483647 ≤ maxImmediatePayload := by decide
  have hb : 1 ≤ maxImmediatePayload := by decide
  have entry := prepareAt row spec (signature .plus).2.1 rfl (empty low) same aligned ha hb
    (providerLaws .plus)
  obtain ⟨_,trap,ok,_⟩ := boundary (st := st) (rt := {}) low ad res
    entry.2.cacheFrame.stateRelated.stateRelated.1 rfl
    (Unpaid.widen (witness sym) ha) (Unpaid.widen (witness sym) hb)
    (by decide) (by decide) entry.2.cacheFrame.budget (gas+1) tail
  refine ⟨ok.trans (and_iff_right (Nat.succ_pos gas)), fun short =>
    ⟨?_, trap (Nat.succ_pos gas) short⟩⟩
  have := aligned.2.1
  unfold wordModulus at short ⊢
  omega

end FirBlueprint.Targets.TaggedCalls

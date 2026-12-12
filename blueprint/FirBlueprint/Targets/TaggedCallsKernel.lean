import FirBlueprint.Targets.TaggedCallsEntry
import FirBlueprint.Targets.SignedExamples

/-! Both providers use the actual retained import and the two physical argument slots. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.TaggedCalls

variable {test : Test} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {fn : Fir.Wasm.Function}
  {rt : RuntimeState} {env : Env} {impl : ExternalImpl} {a b : Nat}

open private binaryNaturalRequestRelated from FirBlueprint.Targets.NatAddPreservation

variable {w : RefinementWitness} {st : Wasm.Store Host} {l r : Word32}

def argList (test : Test) (l r : Word32) :=
  (operands test (physicalOfLane (.word32 l)) (physicalOfLane (.word32 r))).toList

def actual (test : Test) (l r : Word32) :=
  concreteExternalRequest (operation test) .tobject (operands test (.word32 l) (.word32 r))

theorem related (test : Test)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b)) :
    ConcreteExternalRequestRel w (actual test l r) (request test a b) := by
  cases test with
  | neg =>
    rw [show actual .neg l r = Signed.physical .neg (.word32 l) by cbv,
      show request .neg a b = Signed.unary .neg (input a) by cbv]
    exact Signed.unaryRel .neg left
  | cast =>
    rw [show actual .cast l r = Signed.physical .ofNat (.word32 l) by cbv,
      show request .cast a b = Signed.unary .ofNat (input a) by cbv]
    exact Signed.unaryRel .ofNat left
  | plus => exact binaryNaturalRequestRelated (operation .plus) _ _ _ _ _ (by cbv) rfl left right
  | add => exact binaryNaturalRequestRelated (operation .add) _ _ _ _ _ (by cbv) rfl left right
  | sub => exact binaryNaturalRequestRelated (operation .sub) _ _ _ _ _ (by cbv) rfl left right

def allocate (test : Test) (heap : MemoryState) (a b : Nat) :=
  match test with
  | .plus => allocateNatural heap (a + b)
  | _ => Signed.allocate heap (answer test a b)

theorem provider (test : Test) (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    (handler test).call (actual test l r) st.host.runtime = (do
      let (heap,word) ← allocate test st.host.runtime.heap a b
      return concreteIntegerExternalResponse st.host.runtime heap word) := by
  obtain ⟨n, i⟩ := operands32 rt ha
  obtain ⟨m, j⟩ := operands32 rt hb
  have req := related test left right
  cases test with
  | plus =>
    have accept : ((actual .plus l r).name == ``Nat.add &&
        (actual .plus l r).paramKinds == #[.tobject, .tobject] &&
        (actual .plus l r).resultKind == .tobject) = true := rfl
    rw [handler, NatFragment.Provider.canonical rfl rfl]
    simp only [natAddProvider, binaryNaturalProvider, accept,
      ↓reduceIte, show (actual .plus l r).args.toList = [.word32 l, .word32 r] by rfl,
      decodeNaturalLane_refines rel.heap left n, decodeNaturalLane_refines rel.heap right m,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  | cast => exact Signed.handler rel req (op := .ofNat) rfl (.ofNat n)
  | neg => exact Signed.handler rel req (op := .neg) rfl (.neg i)
  | add => exact Signed.handler rel req (op := .add) rfl (.add i j)
  | sub => exact Signed.handler rel req (op := .sub) rfl (.sub i j)

/-! Reduce the host function to a single allocation, exposing the exact event. -/

def finish (test : Test) (st : Wasm.Store Host) (l r : Word32)
    (heap : MemoryState) (word : Word32) :=
  replaceRuntime st (st.host.runtime.applyExternalResponse (actual test l r)
    (concreteIntegerExternalResponse st.host.runtime heap word))

theorem primitive (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (impl : st.host.externals = handler test)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    (externalFn (operation test) .tobject).invoke st (argList test l r) =
      match allocate test st.host.runtime.heap a b with
      | .error e => trap (clearFailure st) (.runtime e.toTrap)
      | .ok (heap,word) =>
        .Return [physicalOfLane (.word32 word)] (finish test st l r heap word) := by
  have decoded : decodePhysicalLanes 0 (operation test).signature.params.toList
      (argList test l r) = .ok (operands test (.word32 l) (.word32 r)).toList := by
    cases test <;> simp [argList, operation, kinds, operands, decodePhysicalLanes,
      decodePhysicalLane, physicalOfLane, AbiKind.valueType, Word32.ofUInt32_ofNat_value,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [externalFn, externalStep, decoded, Array.toArray_toList, impl,
    ConcreteExternalImpl.invoke, ← actual.eq_def, provider test rel left right ha hb]
  cases allocated : allocate test st.host.runtime.heap a b with
  | error err => rfl
  | ok pair => cases pair; rfl

/-! Exact Wasm.run outcome at every nesting bound, including the caller remainder. -/

def failure (st : Wasm.Store Host) (e : ConcreteError) : Wasm.Result Host :=
  let fault := HostFailure.runtime e.toTrap
  .Trap { st with host := { st.host with failure? := some fault } }
    s!"FIR concrete host failure: {repr fault}"

set_option maxHeartbeats 1000000

theorem kernel (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (impl : st.host.externals = handler test)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (gas : Nat) (tail : List Wasm.Value) :
    Wasm.run gas target.wasmModule 1 st (params l r ++ tail) hosts.env =
      if gas = 0 then .OutOfFuel else
        match allocate test st.host.runtime.heap a b with
        | .error e => failure st e
        | .ok (heap,word) =>
          .Success (physicalOfLane (.word32 word) :: tail) (finish test st l r heap word) := by
  rw [layout low ad]
  have found := installed low res
  have called := primitive rel impl left right ha hb
  generalize allocate test st.host.runtime.heap a b = result at called ⊢
  cases gas with
  | zero => cases test <;> simp [physical, body, operands, Wasm.run, Wasm.exec, Wasm.execOne.eq_def]
  | succ k =>
    cases test <;>
      simp only [argList, physical, body, operands, params, List.toList_toArray,
        List.cons_append, List.nil_append, Wasm.run, Wasm.exec, Wasm.execOne.eq_def,
        Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.Locals.get, Wasm.Locals.set?,
        List.length_cons, List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Nat.reduceSub, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, List.reverse_cons,
        List.reverse_nil, found, Nat.reduceLT, Nat.succ_ne_zero, ↓reduceIte] at called ⊢ <;>
      rw [called] <;> cases result with
      | error => rfl
      | ok pair => cases pair; rfl

end FirBlueprint.Targets.TaggedCalls

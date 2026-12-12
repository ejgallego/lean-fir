import FirBlueprint.Targets.MixedArithmeticAudit

/-! Read the provider error back from a generated numeric export with arbitrary operands and host table. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.Unpaid

variable {test : Test} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}

/-- The selected import either returns a single lane or reports a host failure. -/
def apply (s : Wasm.Store Host) (req : ConcreteExternalRequest) :
    Except ConcreteError ConcreteExternalResponse → Except HostFailure (Wasm.Value × Wasm.Store Host)
  | .error e => .error (.runtime e.toTrap)
  | .ok response =>
    if response.value.valueType == AbiKind.tobject.valueType then
      .ok (physicalOfLane response.value,
        replaceRuntime s (s.host.runtime.applyExternalResponse req response))
    else .error (.resultLaneMismatch AbiKind.tobject.valueType response.value.valueType)

def host (s : Wasm.Store Host) :
    Except HostFailure (Wasm.Value × Wasm.Store Host) → Wasm.HostResult Host
  | .ok (v,last) => .Return [v] last
  | .error e => trap (clearFailure s) e

def resume (s : Wasm.Store Host) (tail : List Wasm.Value) :
    Except HostFailure (Wasm.Value × Wasm.Store Host) → Wasm.Result Host
  | .ok (v,last) => .Success (v :: tail) last
  | .error e => .Trap { s with host := {s.host with failure? := some e} }
      s!"FIR concrete host failure: {repr e}"

theorem invoke (test : Test) (st : Wasm.Store Host) (l r : Word32) :
    (externalFn (operation test) .tobject).invoke st (argList test l r) =
      host st (apply st (actual test l r)
        (st.host.externals.call (actual test l r) st.host.runtime)) := by
  have decoded : decodePhysicalLanes 0 (operation test).signature.params.toList
      (argList test l r) = .ok (operands test (.word32 l) (.word32 r)).toList := by
    cases test <;> simp [argList, operation, kinds, operands, decodePhysicalLanes,
      decodePhysicalLane, physicalOfLane, AbiKind.valueType, Word32.ofUInt32_ofNat_value,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [externalFn,externalStep,decoded,Array.toArray_toList,ConcreteExternalImpl.invoke,
    ← actual.eq_def]
  cases st.host.externals.call (actual test l r) st.host.runtime with
  | error e => rfl
  | ok resp =>
    simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,apply]
    split <;> rfl

theorem raw (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (st : Wasm.Store Host) (l r : Word32) (gas : Nat) (tail : List Wasm.Value) :
    Wasm.run (gas+1) target.wasmModule 1 st (params l r ++ tail) hosts.env =
      resume st tail (apply st (actual test l r)
        (st.host.externals.call (actual test l r) st.host.runtime)) := by
  rw [layout low ad]
  have found := installed low res
  have called := invoke test st l r
  generalize apply st (actual test l r) (st.host.externals.call (actual test l r) st.host.runtime)
    = result at called ⊢
  cases test <;>
    simp only [argList, physical, body, operands, params, List.toList_toArray,
      List.cons_append, List.nil_append, Wasm.run, Wasm.exec, Wasm.execOne.eq_def,
      Wasm.Function.numParams, Wasm.Function.toLocals, Wasm.Locals.get, Wasm.Locals.set?,
      List.length_cons, List.length_nil, Nat.reduceAdd, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.getElem?_nil, Nat.reduceSub, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, List.reverse_cons,
      List.reverse_nil, found, Nat.reduceLT, ↓reduceIte] at called ⊢ <;>
    rw [called] <;> cases result with
    | ok pair => cases pair; rfl
    | error => rfl

def fault? : Wasm.Result Host → Option MemoryError
  | .Trap last _ => match last.host.failure? with
    | some (.runtime (.target (.memory e))) => some e
    | _ => none
  | _ => none

theorem error_iff (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (st : Wasm.Store Host) (l r : Word32) (gas : Nat) (tail : List Wasm.Value) (e : MemoryError) :
    fault? (Wasm.run (gas+1) target.wasmModule 1 st (params l r ++ tail) hosts.env) = some e ↔
      st.host.externals.call (actual test l r) st.host.runtime = .error (.target e) := by
  rw [raw low ad res]
  cases st.host.externals.call (actual test l r) st.host.runtime with
  | ok resp =>
    rw [apply]
    split <;> simp [resume,fault?]
  | error err => cases err <;> simp [apply,resume,fault?,ConcreteError.toTrap]

end FirBlueprint.Targets.Unpaid

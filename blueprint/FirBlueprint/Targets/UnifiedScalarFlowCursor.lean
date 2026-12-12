import FirBlueprint.Targets.UnifiedScalarFlowExecutable
import FirBlueprint.Targets.BoxTrap

/-! Recover the exact cursor movement of a compiled unary import.
The value simulation carries a remaining budget but does not state
that the cursor has advanced by the entire charge. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open FirTalos
open private unary from FirBlueprint.Targets.UnifiedFragmentObjectValues

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

open UnboxFrame.Entry (bytes)

def Unary (m : Wasm.Module) (hosts : FirTalos.Concrete.ResolvedHosts) (ls : Wasm.Locals)
    (code : Wasm.Program) (v : Wasm.Value)
    (step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host) : Prop :=
  ∃ slot idx imp, code = [.localGet slot, .call idx] ∧ ls.get slot = some v ∧
    m.imports[idx]? = some imp ∧ idx < m.imports.length ∧
    hosts.spec.contracts[idx]? = some (fun st args r => r = step st args) ∧
    imp.params.length = 1

variable {m : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts} {ls : Wasm.Locals}
  {code : Wasm.Program} {v : Wasm.Value}
  {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}

private def cursorPost (n : Nat) : Wasm.Assertion Host
  | .Fallthrough st _ => st.host.runtime.heap.heapCursor = n
  | _ => True

theorem Unary.cursor {st st' : Wasm.Store Host} {out : Wasm.Value} {n : Nat}
    (call : Unary m hosts ls code v step)
    (valid : hosts.env.Satisfies m hosts.spec)
    (changeOnReturn : ∀ vs next, step st [v] = .Return vs next →
      next.host.runtime.heap.heapCursor = n)
    (ran : ∀ rest Q, Wasm.wp m rest Q st' {ls with values := [out]} hosts.env →
      Wasm.wp m (code ++ rest) Q st ls hosts.env) :
    st'.host.runtime.heap.heapCursor = n := by
  obtain ⟨slot, idx, imp, rfl, read, imported, hi, contract, params⟩ := call
  have move : Wasm.wp m [.localGet slot, .call idx] (cursorPost n) st ls hosts.env := by
    rw [Wasm.wp_localGet_cons, read]
    apply Wasm.wp_call_host_contract imported valid hi contract
    · intro results next op
      rw [Wasm.wp_nil]
      apply changeOnReturn results next
      simpa [params] using op.symm
    · intros; trivial
    · intros; trivial
  have exactRun := ran [] (fun r => r = .Fallthrough st' {ls with values := [out]})
    (Wasm.wp_nil.mpr rfl)
  unfold Wasm.wp at exactRun move
  obtain ⟨k, a⟩ := exactRun
  obtain ⟨l, b⟩ := move
  have eq := a (max k l) (Nat.le_max_left ..)
  have cost := b (max k l) (Nat.le_max_right ..)
  rw [List.append_nil] at eq
  rw [eq] at cost
  exact cost

theorem Unary.traps {st st' : Wasm.Store Host} {msg : String} {Q : Wasm.Assertion Host}
    (call : Unary m hosts ls code v step)
    (valid : hosts.env.Satisfies m hosts.spec)
    (failed : step st [v] = .Trap st' msg) (post : Q (.Trap st' msg)) (tail : Wasm.Program) :
    Wasm.wp m (code ++ tail) Q st ls hosts.env := by
  obtain ⟨slot, idx, imp, rfl, read, imported, hi, contract, params⟩ := call
  rw [List.cons_append, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, read]
  exact wp_exact_host_call_of_trap imported valid hi contract (by simp [params]) failed post

variable {ctx : Context} {fn : Fir.Wasm.Function} {sym : Fir.Wasm.Module}
    {target : AdaptedModule} {env : Env} {w : RefinementWitness} {n : Nat}
    {raw : List Fir.Wasm.Instruction} {labels : LabelContext}

theorem pack_import {x : BoxedScalar}
    (allowed : Allowed x.kind)
    (calls : ConcreteRuntimeCallsAligned sym target hosts)
    (layout : LocalLayoutAligned ctx fn)
    (frame : LocalFrame fn w env ls)
    (arg : lookup env (scalarId (n+1)) = some x.semanticValue)
    (compiled : compileLetValue ctx (pack x.kind n) = .ok raw)
    (adapted : instructions sym fn labels raw = .ok code) :
    ∃ k, Unary target.wasmModule hosts ls code (physicalOfLane x.lane)
      (boxStep x.kind k) := by
  let k := boxResultKind x.kind.semanticType .tobject
  have decl : (pack x.kind n).value = .box x.kind.semanticType (scalarId (n+1)) := rfl
  have type : letValueKind (pack x.kind n) = .ok k := by cases x <;> rfl
  have abi : checkedAbiKind x.kind.semanticType = .ok x.kind.abiKind := by cases x <;> rfl
  cases h : findLocalKind? ctx.localKinds (scalarId (n+1)) with
  | none => simp [compileLetValue, decl, type, getLocal, h, Bind.bind, Except.bind] at compiled
  | some lane =>
    have get : getLocal ctx (scalarId (n+1)) = .ok (.localGet (scalarId (n+1)), lane) := by
      simp [getLocal, h]
    obtain ⟨slot, indexed, typed⟩ := layout get
    obtain ⟨word, read, repr⟩ := frame.read arg indexed typed
    obtain ⟨rfl, rfl⟩ := UnboxFrame.Entry.precise repr
    obtain rfl := Except.ok.inj (compiled.symm.trans (compileLetValue_box decl type get abi))
    obtain ⟨idx, call, rfl⟩ := unary indexed adapted
    obtain ⟨imp, row, hi, contract, params, count⟩ := calls call
    have host : hostFn? (.box x.kind.abiKind k) = some (boxFn x.kind k) := by
      generalize x.kind = b at *
      rcases allowed with rfl | rfl | rfl <;> rfl
    rw [resolvedContract?, host] at contract
    exact ⟨k, slot, idx, imp, rfl, read, row, hi, contract, params⟩

theorem unpack_import {b : BoxedScalarKind} {obj : Value}
    (allowed : Allowed b)
    (calls : ConcreteRuntimeCallsAligned sym target hosts)
    (layout : LocalLayoutAligned ctx fn)
    (frame : LocalFrame fn w env ls)
    (arg : lookup env (boxId n) = some obj)
    (compiled : compileLetValue ctx (unpack b n) = .ok raw)
    (adapted : instructions sym fn labels raw = .ok code) :
    ∃ word, Unary target.wasmModule hosts ls code word (unboxStep b) := by
  have decl : (unpack b n).value = .unbox (boxId n) := rfl
  have type : letValueKind (unpack b n) = .ok b.abiKind := by cases b <;> rfl
  cases h : findLocalKind? ctx.localKinds (boxId n) with
  | none => simp [compileLetValue, decl, type, getLocal, h, Bind.bind, Except.bind] at compiled
  | some lane =>
    have get : getLocal ctx (boxId n) = .ok (.localGet (boxId n), lane) := by simp [getLocal, h]
    obtain ⟨slot, indexed, typed⟩ := layout get
    obtain ⟨word, read, repr⟩ := frame.read arg indexed typed
    obtain rfl := Except.ok.inj (compiled.symm.trans (compileLetValue_unbox decl type get))
    obtain ⟨idx, call, rfl⟩ := unary indexed adapted
    obtain ⟨imp, row, hi, contract, params, count⟩ := calls call
    have host : hostFn? (.unbox b.abiKind) = some (unboxFn b) := by
      rcases allowed with rfl | rfl | rfl <;> rfl
    rw [resolvedContract?, host] at contract
    exact ⟨word, slot, idx, imp, rfl, read, row, hi, contract, params⟩

theorem box_cursor {st : Wasm.Store Host} {x : BoxedScalar} {k : AbiKind}
    (frontier : st.host.runtime.heap.FrontierInvariant) (vs next)
    (op : boxStep x.kind k st [physicalOfLane x.lane] = .Return vs next) :
    next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + bytes x := by
  cases made : boxScalar st.host.runtime.heap x with
  | error err =>
    simp [boxStep, show (clearFailure st).host.runtime.heap = st.host.runtime.heap by rfl,
      made, FirTalos.Concrete.trap] at op
  | ok pair =>
    obtain ⟨heap, word⟩ := pair
    simp [boxStep, show (clearFailure st).host.runtime.heap = st.host.runtime.heap by rfl,
      made] at op
    obtain ⟨_, rfl⟩ := op
    exact AddressSpace.Writer.cursor frontier made

theorem unbox_cursor {st : Wasm.Store Host} {b : BoxedScalarKind} {v : Wasm.Value}
    (vs next) (op : unboxStep b st [v] = .Return vs next) :
    next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor := by
  cases v <;> simp [unboxStep, FirTalos.Concrete.trap] at op
  split at op <;> try contradiction
  cases op
  rfl


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

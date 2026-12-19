import FirBlueprint.Targets.PapAllocationStores
import FirBlueprint.Targets.PapResumeCall
import FirBlueprint.Targets.PairCountGlobals
import FirTalos.ConcreteRuntimeAlignment
import FirTalos.ConcreteSupportedPipeline

/-!
# Executing operand reads, host imports and internal argument binding

Keep the physical stack suffix and the enclosing frames arbitrary. A row
describes local lookups and constants, with an explicit erased zero lane.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram.Invocation
open private incrementReference_heapCursor from FirBlueprint.Targets.PairCountGlobals
open private papResume_localSet_step from FirBlueprint.Targets.PapResumeCall

variable {ls : Wasm.Locals} {xs : Wasm.Program} {vs : List Wasm.Value}

theorem readAt {pos i : Nat} {v : Wasm.Value}
    (row : ConstructorArgsReady ls xs vs) (arg : xs[pos]? = some (.localGet i))
    (hit : ls.get i = some v) : vs[pos]? = some v := by
  induction row generalizing pos with
  | nil => cases arg
  | localGet head _ ih =>
    cases pos with
    | zero =>
      cases arg
      rw [hit] at head
      cases head
      rfl
    | succ => exact ih arg
  | erased _ ih =>
    cases pos with
    | zero => cases arg
    | succ => exact ih arg

theorem readLength (row : ConstructorArgsReady ls xs vs) : vs.length = xs.length := by
  induction row <;> simp_all

variable {sm : Fir.Wasm.Module} {m : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {st : Wasm.Store Host}
  {rest : Wasm.Program} {frames : List StructuredWasmFrame}

private theorem imported {op : RuntimeOp} {id : Nat} {after : Wasm.Store Host}
    {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    {args results tail : List Wasm.Value}
    (adapted : FirTalos.adapt sm = .ok m)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (index : callIndex? sm (.runtime op) = some id)
    (contract : resolvedContract? op = some (fun initial args result => result = step initial args))
    (arity : op.signature.params.size = args.length)
    (outs : op.signature.results.size = results.length)
    (ran : step st args = .Return results after) :
    FinitePath (StructuredWasmStep m.wasmModule hosts.env) 1
      ⟨st, .running {ls with values := args.reverse ++ tail} (.call id :: rest), frames⟩
      ⟨after, .running {ls with values := results ++ tail} rest, frames⟩ := by
  obtain ⟨imp, found, bound, law, inputs, outputs⟩ :=
    concreteRuntimeCallsAligned_ofPipeline adapted resolved index
  exact structuredWasmImportedCallFinitePath found (resolveHosts_satisfy_of_adapt adapted resolved)
    bound (law.trans contract) (inputs.trans arity) (outputs.trans outs) ran

/-- Re-read the same instructions after binding the new closure. No
equality between the old and new argument rows is assumed. -/
theorem readsAfterSet {next : Wasm.Locals} {slot : Nat} {v : Wasm.Value}
    (row : ConstructorArgsReady ls xs vs) (update : LocalUpdate ls next slot v) :
    ∃ values, ConstructorArgsReady next xs values := by
  induction row with
  | nil => exact ⟨[], .nil⟩
  | @localGet i x _ _ hit _ ih =>
    obtain ⟨_, tail⟩ := ih
    by_cases eq : i = slot
    · subst i
      exact ⟨_, .localGet update.1 tail⟩
    · exact ⟨_, .localGet ((update.2 eq).trans hit) tail⟩
  | erased _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, .erased tail⟩

/-- Read the named arguments and enter the real numeric function. -/
theorem enterReceiver {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {id : Nat} {fn : Wasm.Function} (row : ConstructorArgsReady ls xs vs)
    (internal : mod.imports.length ≤ id) (found : mod.funcs[id - mod.imports.length]? = some fn)
    (arity : xs.length = fn.numParams) :
    FinitePath (StructuredWasmStep mod env) (xs.length + 1)
      ⟨st, .running ls (xs ++ .call id :: rest), frames⟩
      ⟨st, .running (fn.toLocals vs) fn.body,
        .call fn.results.length ls.values {ls with values := vs.reverse ++ ls.values}
          rest :: frames⟩ :=
  (row.finitePath ls.values).trans (.single (papResume_enterCall_step (locals := ls)
    internal found ((readLength row).trans arity)))

/-- Execute the argument loads, resolved runtime operation and result store. -/
theorem importSet {op : RuntimeOp} {id slot : Nat} {v : Wasm.Value}
    {after : Wasm.Store Host} {next : Wasm.Locals}
    {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (row : ConstructorArgsReady ls xs vs)
    (adapted : FirTalos.adapt sm = .ok m)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (index : callIndex? sm (.runtime op) = some id)
    (contract : resolvedContract? op = some (fun initial args result => result = step initial args))
    (arity : op.signature.params.size = vs.length)
    (outs : op.signature.results.size = 1)
    (ran : step st vs = .Return [v] after)
    (write : ls.set? slot v = some next) :
    FinitePath (StructuredWasmStep m.wasmModule hosts.env) (xs.length + 1 + 1)
      ⟨st, .running ls (xs ++ .call id :: .localSet slot :: rest), frames⟩
      ⟨after, .running {next with values := ls.values} rest, frames⟩ :=
  ((row.finitePath ls.values).trans
    (imported (results := [v]) adapted resolved index contract arity outs ran)).trans
    (.single (papResume_localSet_step write))

theorem read_param {fn : Wasm.Function} {i : Nat} {v : Wasm.Value}
    (found : vs[i]? = some v) : (fn.toLocals vs).get i = some v := by
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  simpa only [Wasm.Function.toLocals, Wasm.Locals.get, lt, ↓reduceIte] using found

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}

/-- The forwarding instruction row is determined by the source at the
closure binder. An increment must resolve to its own import. -/
def PassCode (a : Capture s fn d ks caps) (sm : Fir.Wasm.Module)
    (slot : Nat) (code : Wasm.Program) : Prop :=
  match a.bound.control with
  | .code (.inc _ n check false _) => ∃ id,
      callIndex? sm (.runtime (.inc n check)) = some id ∧ code = [.localGet slot, .call id]
  | _ => code = []

/-- The physical pass preserves module tables and executes the exact
retain, if any, without disturbing the caller's locals or stack. -/
theorem PhysicalPass.path {before : MachineState} {post : Wasm.Store Host}
    {addr : Word32} {slot : Nat} {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {code : Wasm.Program}
    (pass : PhysicalPass a st addr before post)
    (control : before.control = .code (.let decl k))
    (adapted : FirTalos.adapt sm = .ok m)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (compiled : PassCode a sm slot code)
    (hit : ls.get slot = some (.i32 (UInt32.ofNat addr.value))) :
    post.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
    post.host.closureDispatch = st.host.closureDispatch ∧
    post.host.closureDescriptors = st.host.closureDescriptors ∧
    (clearFailure st = st → clearFailure post = post) ∧
    FinitePath (StructuredWasmStep m.wasmModule hosts.env) code.length
      ⟨st, .running ls (code ++ rest), frames⟩ ⟨post, .running ls rest, frames⟩ := by
  cases pass with
  | direct =>
    simp [PassCode, control] at compiled
    subst code
    exact ⟨rfl, rfl, rfl, id, .refl _⟩
  | @retain n check _ _ post pc _ step =>
    simp only [PassCode, pc] at compiled
    obtain ⟨id, index, rfl⟩ := compiled
    have tables : post.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
        post.host.closureDispatch = st.host.closureDispatch ∧
        post.host.closureDescriptors = st.host.closureDescriptors ∧
        clearFailure post = post := by
      unfold incrementStep at step
      simp only at step
      split at step <;> cases step
      rename_i ok
      exact ⟨incrementReference_heapCursor ok, rfl, rfl, rfl⟩
    exact ⟨tables.1, tables.2.1, tables.2.2.1, fun _ => tables.2.2.2,
      ((ConstructorArgsReady.localGet hit .nil).finitePath ls.values).trans
      (imported (step := incrementStep n check) adapted resolved index rfl rfl rfl step)⟩

open private representedKind from FirTalos.ConcreteResolver

theorem papContract {fields : Array AbiKind} {result : AbiKind} {arity fixed : Nat} :
    resolvedContract? (.partialApply fn arity fixed fields result) =
      some (partialApplyContract fn arity fixed fields result) := by
  have all : fields.all representedKind = true := Array.all_eq_true'.mpr fun _ _ => rfl
  simp only [resolvedContract?, hostFn?, all, representedKind, Bool.and_self, ↓reduceIte]
  rfl

/-- The source log of the single heap-producing operand of this receiver. -/
def receiverBox (n : UInt64) : List (Expr × Value) :=
  [(LCNF.ImpureType.uint64, .scalar (.uint64 n))]

theorem receiverBox_valid (n : UInt64) : RepresentableBoxes (receiverBox n) := by
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.uint64 n, rfl, rfl⟩

private theorem physicalBox_step {n : UInt64} {last : ConcreteRuntimeState}
    (run : PhysicalBoxes st.host.runtime (receiverBox n) last) (kind : AbiKind) :
    ∃ heap addr, (replaceHeap st heap).host.runtime = last ∧
      boxScalar st.host.runtime.heap (.uint64 n) = .ok (heap, addr) ∧
      boxStep .uint64 kind st [.i64 n] =
        .Return [.i32 (UInt32.ofNat addr.value)] (replaceHeap st heap) := by
  generalize eq : receiverBox n = xs at run
  cases run with
  | nil => cases eq
  | @push prior c heap addr scalar prev disallowed boxed =>
    obtain ⟨pair, rfl⟩ := List.cons.inj eq
    cases prev
    have val := congrArg Prod.snd pair
    cases scalar <;> cases val
    exact ⟨heap, addr, rfl, boxed, by
      simp [boxStep, clearFailure, decodeBoxedScalar, boxed, replaceHeap]⟩

/-- The receiver reads its scalar parameter and boxes it. The local write
cannot affect the closure parameter. The final heap comes from the very
same allocation that extended the source witness. -/
theorem boxPrefix {n : UInt64} {last : ConcreteRuntimeState}
    {src dst ci id : Nat} {result : AbiKind} {ptr : Wasm.Value}
    (adapted : FirTalos.adapt sm = .ok m)
    (resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts)
    (index : callIndex? sm (.runtime (.box .uint64 result)) = some id)
    (run : PhysicalBoxes st.host.runtime (receiverBox n) last)
    (read : ls.get src = some (.i64 n)) (atClosure : ls.get ci = some ptr)
    (valid : dst < ls.params.length + ls.locals.length) (fresh : ci ≠ dst) :
    ∃ (heap : MemoryState) (next : Wasm.Locals) (addr : Word32),
      (replaceHeap st heap).host.runtime = last ∧ next.get ci = some ptr ∧
      boxScalar st.host.runtime.heap (.uint64 n) = .ok (heap, addr) ∧
      next.get dst = some (.i32 (UInt32.ofNat addr.value)) ∧
      next.params.length + next.locals.length = ls.params.length + ls.locals.length ∧
      FinitePath (StructuredWasmStep m.wasmModule hosts.env) 3
        ⟨st, .running ls (.localGet src :: .call id :: .localSet dst :: rest), frames⟩
        ⟨replaceHeap st heap, .running {next with values := ls.values} rest, frames⟩ := by
  obtain ⟨heap, addr, eq, boxed, step⟩ := physicalBox_step run result
  let v := Wasm.Value.i32 (UInt32.ofNat addr.value)
  obtain ⟨next, write⟩ := locals_set?_exists (value := v) valid
  obtain ⟨pm, lm⟩ := locals_lengths_of_set? write
  exact ⟨heap, next, addr, eq, ((localUpdate_of_set? write).2 fresh).trans atClosure,
    boxed, (localUpdate_of_set? write).1, congrArg₂ Nat.add pm lm,
    importSet (step := boxStep .uint64 result) (.localGet read .nil)
      adapted resolved index rfl rfl rfl step write⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

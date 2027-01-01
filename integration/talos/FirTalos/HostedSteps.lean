module

public import Fir.Compiler.HeapLiterals
public import FirTalos.ConcreteRuntimeAlignment
public import FirTalos.GenericTargetMachine

/-!
# Compiled lets on the concrete hosted machine

Resolve the exact numeric call site of an adapted instruction. The host
function is selected by the source runtime operation. One Talos instruction
then consumes the arguments in stack order and continues with the result.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

variable {source : Fir.Wasm.Module} {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {reuse : FirTalos.Concrete.Hosting} {op : RuntimeOp} {id : Nat} {hf : Wasm.HostFn Host}
  {initial final : Wasm.Store Host} {args results : List Wasm.Value}

/-- The production adapter and resolver choose the same function at the
same numeric import. The import sets the argument and result counts. -/
theorem resolved_call
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (called : callIndex? source (.runtime op) = some id)
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some hf) :
    ∃ imp, target.wasmModule.imports[id]? = some imp ∧
      hosts.env.funcs[id]? = some hf ∧
      imp.params.length = op.signature.params.size ∧
      imp.results.length = op.signature.results.size := by
  obtain ⟨si, found, key⟩ := runtimeImport_at_of_callIndex called
  obtain ⟨host, placed, picked, signature⟩ := resolveHostsIn_runtime_at resolved found key
  rw [selected] at picked
  have eq := Option.some.inj picked
  subst hf
  refine ⟨_, adaptedImport_at adapted found, ?_, ?_, ?_⟩
  · simp [FirTalos.Concrete.ResolvedHosts.env, placed]
  · simp [importDecl, signature]
  · simp [importDecl, signature]

theorem exec_call
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (called : callIndex? source (.runtime op) = some id)
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some hf)
    (params : op.signature.params.size = args.length)
    (output : op.signature.results.size = results.length)
    (invoke : hf.invoke initial args = .Return results final)
    (ls : Wasm.Locals) (below : List Wasm.Value) :
    (∃ imp, target.wasmModule.imports[id]? = some imp) ∧
    Wasm.execOne 1 target.wasmModule initial {ls with values := args.reverse ++ below}
      (.call id) hosts.env = .Fallthrough final {ls with values := results ++ below} := by
  obtain ⟨imp, found, func, arity, count⟩ := resolved_call adapted resolved called selected
  refine ⟨⟨_, found⟩, ?_⟩
  rw [params] at arity
  rw [output] at count
  have take : (args.reverse ++ below).take args.length = args.reverse := by
    simp
  have drop : (args.reverse ++ below).drop args.length = below := by
    simp
  simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, found, func, arity, take, drop,
    List.reverse_reverse, invoke, count, List.take_length]

variable {E R : Type}
  (isAtomic : Wasm.Instruction → Bool) (trace : Wasm.Store Host → Array E)
  (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
  (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)

/-- Successful execution is simultaneously a structured transition and
one exact step of the target machine at every program time. -/
theorem return_step
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (called : callIndex? source (.runtime op) = some id)
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some hf)
    (params : op.signature.params.size = args.length)
    (output : op.signature.results.size = results.length)
    (invoke : hf.invoke initial args = .Return results final)
    (ls : Wasm.Locals) (below : List Wasm.Value) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) :
    let before : StructuredWasmState Host :=
      ⟨initial, .running {ls with values := args.reverse ++ below} (.call id :: rest), frames⟩
    let after : StructuredWasmState Host :=
      ⟨final, .running {ls with values := results ++ below} rest, frames⟩
    StructuredWasmStep target.wasmModule hosts.env before after ∧
      ∀ n, targetStepWithTerminal isAtomic trace terminal classify
        target.wasmModule hosts.env n before = .inr after := by
  obtain ⟨⟨_, found⟩, executed⟩ :=
    exec_call adapted resolved called selected params output invoke ls below
  refine ⟨.importedCall found executed, ?_⟩
  intro n
  simp only [targetStepWithTerminal, found, executed]

/-- Resolve actual traps at the same boundary. The classifier sees the
failing store. This does not classify arbitrary traps as exhaustion. -/
theorem trap_step {message : String}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (called : callIndex? source (.runtime op) = some id)
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some hf)
    (params : op.signature.params.size = args.length)
    (invoke : hf.invoke initial args = .Trap final message)
    (ls : Wasm.Locals) (below : List Wasm.Value) (rest : Wasm.Program)
    (frames : List StructuredWasmFrame) :
    let stack := {ls with values := args.reverse ++ below}
    let before : StructuredWasmState Host := ⟨initial, .running stack (.call id :: rest), frames⟩
    Wasm.execOne 1 target.wasmModule initial stack (.call id) hosts.env = .Trap final message ∧
      ∀ n, targetStepWithTerminal isAtomic trace terminal classify
        target.wasmModule hosts.env n before = .inl (classify n final) := by
  obtain ⟨imp, found, func, arity, _⟩ := resolved_call adapted resolved called selected
  rw [params] at arity
  have exec : Wasm.execOne 1 target.wasmModule initial
      {ls with values := args.reverse ++ below} (.call id) hosts.env = .Trap final message := by
    have take : (args.reverse ++ below).take args.length = args.reverse := by simp
    simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, found, func, arity, take,
      List.reverse_reverse, invoke]
  exact ⟨exec, fun n => by simp only [targetStepWithTerminal, found, exec]⟩

variable {fn : Fir.Wasm.Function} {labels : LabelContext}
  {x : FVarId} {program : Wasm.Program}

theorem adapted_call_set
    (compiled : instructions source fn labels [.call (.runtime op), .localSet x] = .ok program) :
    ∃ id index, callIndex? source (.runtime op) = some id ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) x = some index ∧
      program = [.call id, .localSet index] := by
  simp only [instructions, instruction, bind, Except.bind, pure, Except.pure] at compiled
  cases call : callIndex? source (.runtime op) with
  | none => simp [call, throw] at compiled
  | some i =>
    cases dest : findFVar? (fn.params.toList ++ fn.locals.toList) x with
    | none => simp [call, dest, throw] at compiled
    | some j =>
      simp only [call, dest, Except.ok.injEq] at compiled
      exact ⟨i, j, rfl, rfl, compiled.symm⟩

/-- A local set after an import pops the result, saves it at its actual
numeric destination, and preserves the other local bindings. -/
theorem assign_step {index : Nat} {bindings : List (FVarId × AbiKind)}
    (found : findFVar? bindings x = some index) (ls : Wasm.Locals)
    (shape : bindings.length = ls.params.length + ls.locals.length)
    (atomic : isAtomic (.localSet index) = true) (w : Wasm.Value)
    (wm : Wasm.Module) (env : Wasm.HostEnv Host) (store : Wasm.Store Host)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    ∃ out : Wasm.Locals, LocalUpdate ls out index w ∧
      out.params.length = ls.params.length ∧ out.locals.length = ls.locals.length ∧
      out.values = ls.values ∧
      let before : StructuredWasmState Host :=
        ⟨store, .running {ls with values := w :: ls.values} (.localSet index :: rest), frames⟩
      let after : StructuredWasmState Host := ⟨store, .running out rest, frames⟩
      StructuredWasmStep wm env before after ∧
        ∀ n, targetStepWithTerminal isAtomic trace terminal classify wm env n before = .inr after := by
  have valid := findFVar?_lt_length found
  rw [shape] at valid
  let input := {ls with values := w :: ls.values}
  obtain ⟨updated, ok⟩ := locals_set?_exists (locals := input) (value := w) valid
  have exec : Wasm.execOne 1 wm store input (.localSet index) env =
      .Fallthrough store {updated with values := ls.values} := by
    simp only [Wasm.execOne.eq_def, input, ok]
  have lengths := locals_lengths_of_set? ok
  have changed := localUpdate_of_set? ok
  refine ⟨{updated with values := ls.values}, changed, lengths.1, lengths.2,
    rfl, .atomic (by trivial) exec, ?_⟩
  intro n
  dsimp only [input] at exec
  simp only [targetStepWithTerminal, atomic, ↓reduceIte, exec]

/-- A returned value commits to its local in two exact transitions.
The reachability statement composes at arbitrary absolute machine time. -/
theorem call_set
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (emitted : instructions source fn labels [.call (.runtime op), .localSet x] = .ok program)
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some hf)
    (params : op.signature.params.size = args.length)
    (output : op.signature.results.size = 1)
    {w : Wasm.Value} (invoke : hf.invoke initial args = .Return [w] final)
    (ls : Wasm.Locals) (shape : fn.params.size + fn.locals.size =
      ls.params.length + ls.locals.length)
    (atomic : ∀ i, isAtomic (.localSet i) = true)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    ∃ index out, findFVar? (fn.params.toList ++ fn.locals.toList) x = some index ∧
      LocalUpdate ls out index w ∧
      out.params.length = ls.params.length ∧ out.locals.length = ls.locals.length ∧
      out.values = ls.values ∧
      let before : StructuredWasmState Host :=
        ⟨initial, .running {ls with values := args.reverse ++ ls.values} (program ++ rest), frames⟩
      let after : StructuredWasmState Host := ⟨final, .running out rest, frames⟩
      let machine := targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) 2 before after ∧
        ∀ start n, atTime machine start n = .inr before →
          atTime machine start (n + 2) = .inr after := by
  obtain ⟨id, index, called, found, rfl⟩ := adapted_call_set emitted
  obtain ⟨call, execute⟩ := return_step (results := [w]) isAtomic trace terminal classify
    adapted resolved called selected params output invoke ls ls.values (.localSet index :: rest) frames
  obtain ⟨out, update, parameters, locals, values, write, assign⟩ :=
    assign_step isAtomic trace terminal classify found ls (by simpa using shape) (atomic index)
      w target.wasmModule hosts.env final rest frames
  refine ⟨index, out, found, update, parameters, locals, values, .cons call (.single write), ?_⟩
  intro start n reached
  rw [atTime_succ, atTime_succ, reached]
  simp only [List.cons_append, List.nil_append, execute]
  exact assign (n + 1)

variable {lit : LCNF.LitValue} {p : Payload} {k : AbiKind}
  {mem : MemoryState} {addr : Word32}

private theorem literal_return (runtime : RuntimeLiteral lit p)
    (ok : p.run initial.host.runtime.heap = .ok (mem, addr)) (kind : AbiKind) :
    ∃ function, FirTalos.Concrete.hostFn? (.literal lit kind) = some function ∧
      function.invoke initial [] =
        .Return [.i32 (UInt32.ofNat addr.value)] (replaceHeap initial mem) := by
  cases runtime with
  | nat n =>
    refine ⟨naturalLiteralFn n, rfl, ?_⟩
    rw [Payload.run] at ok
    simp only [naturalLiteralFn, naturalLiteralStep, clearFailure, ok]
    rfl
  | str text =>
    refine ⟨stringLiteralFn text, rfl, ?_⟩
    rw [Payload.run] at ok
    simp only [stringLiteralFn, stringLiteralStep, clearFailure, ok]
    rfl

open Fir.Compiler.Contract

variable {tables : ClosureTables} {m : AddrMap} {mod : Spec.Module}
  {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
  {decl : LCNF.LetDecl .impure} {tail : Spec.Code} {ctx : Fir.Wasm.Context}
  {code : List Fir.Wasm.Instruction}

/-- A reachable source binding of any natural or string literal inside a
small run executes on the concrete hosted machine in exactly two steps.
The result reaches the actual destination and preserves the other locals,
the operand stack, and the charged heap invariant. -/
theorem literal_let {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat}
    (small : SmallRun mod oracle entry input)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let decl tail))
    (literal : decl.value = .lit lit) (runtime : RuntimeLiteral lit p)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (rel : HeapRel tables st.rt.heap initial.host.runtime.heap m)
    (budget : WithinCharge initial.host.runtime.heap st.rt.heap)
    (ls : Wasm.Locals) (shape : fn.params.size + fn.locals.size =
      ls.params.length + ls.locals.length)
    (atomic : ∀ i, isAtomic (.localSet i) = true)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    ∃ index out mem addr m' v,
      findFVar? (fn.params.toList ++ fn.locals.toList) decl.fvarId = some index ∧
      next = { st with rt.heap := next.rt.heap
                       control := .code { sc with env := (decl.fvarId, v) :: sc.env } tail } ∧
      m.Extends m' ∧ HeapRel tables next.rt.heap mem m' ∧ WithinCharge mem next.rt.heap ∧
      SpecValueRel m' (.word32 addr) v ∧
      LocalUpdate ls out index (.i32 (UInt32.ofNat addr.value)) ∧
      out.params.length = ls.params.length ∧ out.locals.length = ls.locals.length ∧
      out.values = ls.values ∧
      let before : StructuredWasmState Host := ⟨initial, .running ls (program ++ rest), frames⟩
      let after : StructuredWasmState Host := ⟨replaceHeap initial mem, .running out rest, frames⟩
      let machine := targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) 2 before after ∧
        ∀ start time, atTime machine start time = .inr before →
          atTime machine start (time + 2) = .inr after := by
  have room : heapBase + heapBytes next.rt.heap ≤ wordModulus := by
    have charge := small.heap (n := n + 1) (s := next) (by rw [Spec.atTime, reached]; exact step)
    exact Nat.le_trans (Nat.add_le_add_left charge heapBase)
      (by decide : heapBase + floorBytes ≤ wordModulus)
  obtain ⟨k, mem, addr, m', value, shapeCode, ok, ext, image, within, related, state⟩ :=
    rel.literal_call budget runtime literal ctrl step compiled room
  rw [shapeCode] at emitted
  obtain ⟨function, selected, invoke⟩ := literal_return runtime ok k
  obtain ⟨index, out, found, update, pars, locals, values, path, times⟩ :=
    call_set (args := []) isAtomic trace terminal classify adapted resolved emitted selected
      rfl rfl invoke ls shape atomic rest frames
  exact ⟨index, out, mem, addr, m', value, found, state, ext, image, within, related,
    update, pars, locals, values, path, times⟩

end FirTalos.HostedSteps

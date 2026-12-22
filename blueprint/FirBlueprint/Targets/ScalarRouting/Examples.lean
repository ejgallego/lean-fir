import FirBlueprint.Targets.ScalarRouting.Correctness
import FirBlueprint.Targets.ScalarRouting.Returns
import FirBlueprint.Targets.NameSpelling
import FirTalos.ConcreteObservationSensitivity
import Fir.Compiler.LCNF.Reify

/-!
# Shared checks for the captured programs

Both entry points take two flags and two words. This module specializes
the generic result once for that interface and reads locals by their
generated bindings. Instruction bodies and local positions are never
provided as hypotheses to the compiler proof.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace Fir.Scalar

/-- Exact reply at all successful budgets, with eventual success. -/
def Returns64 (c : UnifiedCompilation) (store : _root_.Wasm.Store Host) (index : Nat)
    (inputs : List _root_.Wasm.Value) (x : UInt64) : Prop :=
  store.host.failure? = none ∧
    Settles (fun gas => _root_.Wasm.run gas c.target.wasmModule index store inputs c.hosts.env)
      (· = .OutOfFuel) (.Success [.i64 x] store)

theorem Behavior.returned64
    {p e c store index fn xs inputs post} {o : Observation} {x : UInt64} {n : Nat}
    (proof : Behavior p e c store index fn .uint64 xs inputs post)
    (completed : runProgram n rejectExternals p e xs = .done o)
    (result : o.outcome = .returned (.scalar (.uint64 x))) :
    Returns64 c store index inputs x := by
  rcases proof with ⟨m, v, returned, _, hit⟩ | ⟨_, _, loop⟩
  · have same := RunResult.done.inj
      ((FirBlueprint.Targets.SourceFuel.done_mono completed (Nat.le_max_left n m)).symm.trans
        (FirBlueprint.Targets.SourceFuel.done_mono returned (Nat.le_max_right n m)))
    subst o
    cases Outcome.returned.inj result
    obtain ⟨_, _, post, limit, runs⟩ := hit
    cases RefinedReturnPost.uint64_values post
    obtain ⟨_, _, _, clear, _⟩ := post
    refine ⟨clear, ⟨limit, runs⟩, fun gas => ?_⟩
    exact Classical.or_iff_not_imp_left.mpr fun responded =>
      (_root_.Wasm.run_fuel_mono (Nat.le_max_left gas limit) responded).symm.trans
        (runs _ (Nat.le_max_right _ _))
  · rw [loop.source n] at completed
    contradiction

namespace Examples

def slotId (n : Nat) : FVarId := ⟨Name.num `_uniq n⟩

def bit (b : Bool) : Value := .scalar (.uint8 (if b then 1 else 0))
def word (x : UInt64) : Value := .scalar (.uint64 x)
def args (a b : Bool) (x y : UInt64) := #[bit a, bit b, word x, word y]

/-- Operands in the order expected at the top of the Talos stack. -/
def wire (a b : Bool) (x y : UInt64) : List _root_.Wasm.Value :=
  [.i64 y, .i64 x, .i32 (if b then 1 else 0), .i32 (if a then 1 else 0)]

theorem within (a b : Bool) (x y : UInt64) :
    ∀ u, Value.scalar (.uint8 u) ∈ (args a b x y).toList → u ∈ ([0, 1] : List UInt8) := by
  intro u mem
  cases a <;> cases b <;> simp [args, bit, word] at mem ⊢ <;>
    first | exact mem | exact mem.symm | exact .inl mem | exact .inr mem

/-- Common test signature, instantiated with independent captures. -/
theorem checkedWords {p : ImpureProgram} {e : Name} {d : LCNF.Decl .impure}
    (admitted : admitSource p e = true ∧ accepts p [0,1] = true) (found : p.findDecl? e = some d)
    (result : effectiveDeclarationResultKind? d = some .uint64)
    (encoded : ∀ a b x y, freshInputs? p d (args a b x y) = some (wire a b x y)) :
    ∃ c index fn, checkUnifiedCompilation p = .ok c ∧ Export c e index fn ∧
      ∀ host a b x y,
        let store := initialStore c.symbolic c.target.wasmModule host
        Preserves p e c store index fn .uint64 (args a b x y) (wire a b x y) ∧
        Behavior p e c store index fn .uint64 (args a b x y) (wire a b x y)
          (fun v => SemanticValueAtAbi .uint64 v ∧ v ∈ (args a b x y).toList) := by
  obtain ⟨⟨⟨c, index, ks, root⟩, ok, source, fn, row, run⟩, _⟩ :=
    compile_of_admitSource admitted.1
  obtain ⟨_, _, eq, _, _, kinds, abi⟩ := source.entry
  cases Option.some.inj (found.symm.trans eq)
  cases Option.some.inj (result.symm.trans abi)
  refine ⟨c, index, fn, ok, row, ?_⟩
  intro host a b x y store
  have inputs := encoded a b x y
  have typed := ((freshInputs?_domain kinds).mp ⟨_, inputs⟩).1
  have proof := run (args a b x y) (wire a b x y)
    (by simpa [freshInputs?, kinds, Image.encode] using inputs) host
  have safe := source.safe typed (checkedCoverage admitted.2 (within a b x y))
  exact ⟨proof, proof.behavior safe⟩

/-- Current captures number their first five bindings consecutively.
Compute this fact from the actual symbolic rows before using any slot. -/
def layout (sym : Fir.Wasm.Module) : Bool :=
  sym.functions.all fun f =>
    (List.range 5).all fun i =>
      (FirTalos.findFVar? (functionBindings f) (slotId (i+1))).all (· == i)

variable {sym : Fir.Wasm.Module} {f : Fir.Wasm.Function} {w : RefinementWitness}
    {l : _root_.Wasm.Locals} {localEnv : Env}

private theorem slot (order : layout sym = true) (member : f ∈ sym.functions)
    {i j : Nat} (le : i < 5) (eq : FirTalos.findFVar? (functionBindings f) (slotId (i+1)) = some j) :
    j = i := by
  have h := List.all_eq_true.mp (Array.all_eq_true'.mp order f member) i (List.mem_range.mpr le)
  simpa [eq] using h

theorem getWord (order : layout sym = true) (member : f ∈ sym.functions)
    (rel : EnvLocalsRelated w (functionBindings f) localEnv l)
    {i} (le : i < 5) {x : UInt64} (found : lookup localEnv (slotId (i+1)) = some (word x)) :
    l.get i = some (.i64 x) := by
  obtain ⟨j, idx, read⟩ := local64 rel found
  rwa [← slot order member le idx]

theorem getByte (order : layout sym = true) (member : f ∈ sym.functions)
    (rel : EnvLocalsRelated w (functionBindings f) localEnv l)
    {i} (le : i < 5) {b} (found : lookup localEnv (slotId (i+1)) = some (bit b)) :
    l.get i = some (.i32 (if b then 1 else 0)) := by
  obtain ⟨j, idx, read⟩ := local8 rel found
  rw [← slot order member le idx]
  cases b <;> exact read

def Reads (sym : Fir.Wasm.Module) (s : MachineState) (P : _root_.Wasm.Locals → Prop) : Prop :=
  ∀ {w f l}, f ∈ sym.functions → EnvLocalsRelated w (functionBindings f) s.env l → P l

/-- Both calls return to the top-level function. Read the actual locals
upon entry and immediately after writing the result to slot four. The
rest of this same execution produces the final answer. -/
def Resumption (p : ImpureProgram) (entry : Name) (xs : Array Value) (c : UnifiedCompilation)
    (st : _root_.Wasm.Store Host) (index : Nat) (fn : _root_.Wasm.Function)
    (inputs : List _root_.Wasm.Value) (callee : Name) (vs : Array Value)
    (s child back : MachineState) (result : AbiKind) (reply answer : Value)
    (inside outside : _root_.Wasm.Locals → Prop) : Prop :=
  let step := StructuredWasmStep c.target.wasmModule c.hosts.env
  (∃ n, runProgram n rejectExternals p entry xs = .outOfFuel s) ∧
  executeStep rejectExternals s = .next child ∧
  (∃ n y, ExecSteps rejectExternals n child y ∧
    y.control = .yielded reply ∧ y.frames = child.frames ∧
    executeStep rejectExternals y = .next back) ∧
  ∃ k t start l,
    FinitePath step k (StructuredWasmState.functionEntry fn st inputs) t ∧
    LinkedAt p c.symbolic c.target c.hosts rejectExternals .uint64 (witness c) {} st s t ∧
    step t start ∧
    depth start.frames = 1 ∧ depth t.frames = 0 ∧
    ∃ e : CallEntry p c.symbolic c.target c.hosts rejectExternals .uint64 (witness c)
        callee vs s child t start,
      e.row.sourceResultKind = result ∧ e.resume reply = back ∧ e.Resumes reply l ∧
      e.resultIndex = 4 ∧
      inside (e.row.targetFunction.toLocals e.operands) ∧ outside l ∧
      Finished c.target c.hosts index ⟨t.store, .running l e.tail, t.frames⟩
        st inputs {} answer .uint64 []

/-- In the two captures the returning child branches and then returns.
That identifies its first yield among the prefixes of the source run. -/
private theorem twoSteps {child y : MachineState} {v n}
    (starts : ∃ cs, child.control = .code (.cases cs))
    (steps : ExecSteps rejectExternals n child y)
    (done : y.control = .yielded v) : 2 ≤ n := by
  obtain ⟨_, branch⟩ := starts
  cases steps with
  | refl => simp [branch] at done
  | step head rest =>
    obtain ⟨_, _, eq, _⟩ := branching head branch
    cases rest with
    | refl => simp [eq] at done
    | step => omega

theorem resumption {p e c st index fn xs inputs s child y back callee vs result reply answer}
    {inside outside : _root_.Wasm.Locals → Prop}
    (proof : Preserves p e c st index fn .uint64 xs inputs)
    (order : layout c.symbolic = true)
    {fuel obs} (done : runProgram fuel rejectExternals p e xs = .done obs)
    (value : obs.outcome = .returned answer)
    {n} (seen : runProgram (n+1) rejectExternals p e xs = .outOfFuel s)
    (site : s.control = .invokeName callee vs)
    (kind : (p.findDecl? callee).bind effectiveDeclarationResultKind? = some result)
    (saved : ∃ cont, s.frames = [.bind (slotId 5) cont s.env s.joins])
    (enter : executeStep rejectExternals s = .next child)
    (starts : ∃ cs, child.control = .code (.cases cs))
    (path : run 2 rejectExternals child = .outOfFuel y)
    (yielded : y.control = .yielded reply) (stack : y.frames = child.frames)
    (pop : executeStep rejectExternals y = .next back)
    (read : Reads c.symbolic child inside) (restored : Reads c.symbolic back outside) :
    Resumption p e xs c st index fn inputs callee vs s child back result reply answer inside outside := by
  obtain ⟨k, t, initial, link, finish, child', i, last, r, _, invoked, hit, _,
      sub, first, start, call, live, entry, step, l, resumes⟩ :=
    proof.firstResume seen site done value
  cases ExecResult.next.inj (invoked.symm.trans enter)
  have observed := FirBlueprint.Targets.SourceFuel.exhausted_iff.mp path
  have eq := (first (twoSteps starts sub hit) observed).2 _ yielded stack
  subst i
  cases RunResult.outOfFuel.inj ((FirBlueprint.Targets.SourceFuel.exhausted_iff.mpr sub).symm.trans path)
  cases Control.yielded.inj (hit.symm.trans yielded)
  have backEq := ExecResult.next.inj (step.symm.trans pop)
  rw [entry.found, Option.bind_some, entry.row.sourceResultSelected] at kind
  obtain ⟨_, pending⟩ := saved
  have resultId := (Frame.bind.inj (List.cons.inj (entry.pending.symm.trans pending)).1).1
  obtain ⟨_, _, f, _, ⟨spec⟩, _, _, slotEq, _⟩ := entry.slot
  rw [resultId] at slotEq
  have resultSlot := slot order (Array.mem_of_getElem? spec.sourceFunctionFound)
    (i := 4) (by decide) slotEq
  obtain ⟨levels, _, ⟨a, _, _, mem, running, aligned⟩, _⟩ := atCode live.paired entry.active
  rw [entry.sameFrames, pending] at levels
  have below : depth t.frames = 0 := by rw [entry.pushed] at levels; exact Nat.succ.inj levels
  refine ⟨⟨_, seen⟩, enter, ⟨_, _, sub, yielded, stack, pop⟩,
    k, t, start, l, initial, link, call, levels, below, entry, Option.some.inj kind, backEq,
    resumes, resultSlot, ?_, ?_⟩
  · cases StructuredWasmControl.running.inj (running.symm.trans entry.entered) |>.1
    exact read mem aligned
  obtain ⟨_, _, _, _, path, _, endPath, _, _, after⟩ := resumes
  obtain ⟨_, _, ⟨_, _, _, member, control, locals⟩, _⟩ :=
    atCode after.paired (code := entry.continuation) rfl
  refine ⟨?_, ((finish.after (.single call)).after path).after endPath⟩
  cases StructuredWasmControl.running.inj control |>.1
  rw [← backEq] at restored
  exact restored member locals

end Examples
end Fir.Scalar

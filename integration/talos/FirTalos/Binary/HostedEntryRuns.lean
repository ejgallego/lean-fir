import FirTalos.Binary.HostedStoreRuns
import FirTalos.Binary.HostedStoreStart
import FirTalos.Binary.HostedSized
import FirTalos.Binary.Supplied

/-!
# The extra call made by the binary observer

A hosted run begins in the callee's body. The binary observer starts one
step earlier with a call instruction. Insert that call in the hosted machine
and carry its return frame below the existing frames. Calls may return,
trap for lack of resources, or keep running forever.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport

variable {cache : CacheProjection} {fallback : Nat → Store Host → HostedOutcome}
  {m : Wasm.Module} {env : HostEnv Host} {init : TargetInit} {k : Nat}
  {f : Wasm.Function} {a : Store Host} {s t : StructuredWasmState Host}
  {c : HostedOutcome} {i : Nat}

/-- An ideal call with the exact operands of the binary entry. -/
def hostedCall (k : Nat) (a : Store Host) (init : TargetInit) : StructuredWasmState Host :=
  ⟨a, .running ⟨[], [], binaryEntryArgs init⟩ [.call k], []⟩

/-- On the last step out of the function, the outer caller receives just
the declared result lanes and has an empty continuation. -/
private def underCall (arity : Nat) (init : TargetInit) (s : StructuredWasmState Host) :
    StructuredWasmState Host :=
  match s.control with
  | .halted vs => ⟨s.store, .running ⟨[], [], vs.take arity⟩ [], []⟩
  | ctrl => ⟨s.store, ctrl, s.frames ++ [.call arity [] ⟨[], [], binaryEntryArgs init⟩ []]⟩

private theorem underCall_store (arity : Nat) (init : TargetInit) (s : StructuredWasmState Host) :
    (underCall arity init s).store = s.store := by unfold underCall; split <;> rfl

private theorem enter_call (localFn : m.imports[k]? = none)
    (row : m.funcs[k - m.imports.length]? = some f)
    (args : init.args.size = f.numParams) :
    returnMachine cache fallback m env 0 (hostedCall k a init) =
      .inr (underCall f.results.length init (entryFrame a f init)) := by
  have len : (binaryEntryArgs init).length = f.numParams := by simp [binaryEntryArgs, args]
  simp only [returnMachine, targetStepWithTerminal, hostedCall, localFn, row,
    List.take_of_length_le (Nat.le_of_eq len), List.drop_eq_nil_of_le (Nat.le_of_eq len),
    entryFrame, underCall, entryLocals]
  simp only [binaryEntryArgs, List.reverse_reverse, List.nil_append]

private theorem step_under (arity : Nat) (init : TargetInit)
    (step : returnMachine cache fallback m env i s = .inr t) :
    returnMachine cache fallback m env (i+1) (underCall arity init s) =
      .inr (underCall arity init t) := by
  rcases s with ⟨store, ctrl, frames⟩
  unfold returnMachine targetStepWithTerminal at step
  dsimp only at step
  split at step
  all_goals try (cases step; rfl)
  all_goals repeat' split at step
  all_goals cases step
  all_goals simp_all only [returnMachine, underCall, targetStepWithTerminal, List.cons_append,
    List.nil_append, List.append_nil, ↓reduceIte]

/-- The only change to an observable outcome is the additional call step
charged to a resource failure. -/
def afterEntryCall : HostedOutcome → HostedOutcome
  | .exhausted tr w e => .exhausted tr w { e with stepIndex := e.stepIndex + 1 }
  | b => b

private theorem trap_under (bad : UnsafeTrapFallback fallback)
    (safe : (classifyHeapTrap (viewEvents id) fallback i a).isSafe) :
    classifyHeapTrap (viewEvents id) fallback (i+1) a =
      afterEntryCall (classifyHeapTrap (viewEvents id) fallback i a) := by
  rcases classifyHeapTrap_cases (viewEvents id) fallback a with same | ⟨w, eq⟩
  · rw [same] at safe; exact False.elim (bad _ _ safe)
  · rw [eq, eq]; rfl

private theorem time_under (localFn : m.imports[k]? = none)
    (row : m.funcs[k - m.imports.length]? = some f) (args : init.args.size = f.numParams)
    (at_ : atTime (returnMachine cache fallback m env) (entryFrame a f init) i = .inr s) :
    atTime (returnMachine cache fallback m env) (hostedCall k a init) (i+1) =
      .inr (underCall f.results.length init s) := by
  induction i generalizing s with
  | zero => cases at_; exact enter_call (cache := cache) localFn row args
  | succ i ih =>
    rw [atTime_succ] at at_
    cases p : atTime (returnMachine cache fallback m env) (entryFrame a f init) i with
    | inl _ => rw [p] at at_; cases at_
    | inr t =>
      rw [p] at at_
      rw [atTime_succ, ih p]
      exact step_under _ _ at_

private theorem finite_under (bad : UnsafeTrapFallback fallback)
    (arity : Nat) (init : TargetInit)
    (fits : ∀ store vs, s = ⟨store, .halted vs, []⟩ →
      (readReturn cache store vs).isSafe → vs.length ≤ arity)
    (at_ : atTime (returnMachine cache fallback m env) t (i+1) = .inr (underCall arity init s))
    (last : returnMachine cache fallback m env i s = .inl c) (safe : c.isSafe) :
    ∃ j, atTime (returnMachine cache fallback m env) t j = .inl (afterEntryCall c) := by
  rcases s with ⟨store, ctrl, frames⟩
  unfold returnMachine targetStepWithTerminal at last
  dsimp only at last
  repeat' split at last
  all_goals first | (cases last; exact safe.elim) | (cases last; done) | cases last
  · rename_i vs
    have take : vs.take arity = vs := List.take_of_length_le (fits store vs rfl safe)
    have same : afterEntryCall (readReturn cache store vs) = readReturn cache store vs := by
      obtain ⟨_, eq⟩ := readReturn_safe_terminates cache safe
      rw [eq]; rfl
    refine ⟨i+1+1+1, ?_⟩
    rw [atTime_succ, atTime_succ, at_, same]
    simp only [underCall, take, returnMachine, targetStepWithTerminal]
  all_goals
    refine ⟨i+1+1, ?_⟩
    rw [atTime_succ, at_, ← trap_under bad safe]
    simp_all only [returnMachine, underCall, targetStepWithTerminal, ↓reduceIte]

private theorem hostedCall_runs_of_fits (localFn : m.imports[k]? = none)
    (row : m.funcs[k - m.imports.length]? = some f) (args : init.args.size = f.numParams)
    (fits : ∀ i store vs,
      atTime (returnMachine cache fallback m env) (entryFrame a f init) i =
        .inr ⟨store, .halted vs, []⟩ →
      (readReturn cache store vs).isSafe → vs.length ≤ f.results.length)
    (bad : UnsafeTrapFallback fallback)
    (run : TraceRuns (returnMachine cache fallback m env) hostedTrace hostedWorld (entryFrame a f init) c)
    (safe : c.isSafe) :
    TraceRuns (returnMachine cache fallback m env) hostedTrace hostedWorld
      (hostedCall k a init) (afterEntryCall c) := by
  cases run with
  | @finite n _ hit =>
    obtain ⟨j, s, at_, last⟩ : ∃ j s,
        atTime (returnMachine cache fallback m env) (entryFrame a f init) j = .inr s ∧
        returnMachine cache fallback m env j s = .inl c := by
      induction n with
      | zero => cases hit
      | succ j ih =>
        rw [atTime_succ] at hit
        cases p : atTime (returnMachine cache fallback m env) (entryFrame a f init) j with
        | inl _ => rw [p] at hit; cases hit; exact ih p
        | inr s => rw [p] at hit; exact ⟨j, s, p, hit⟩
    obtain ⟨_, hit'⟩ := finite_under bad _ init
      (fun store vs eq => fits j store vs (eq ▸ at_)) (time_under localFn row args at_) last safe
    exact .finite hit'
  | @infinite states _ path outcome =>
    let shifted : Nat → StructuredWasmState Host
      | 0 => hostedCall k a init
      | j+1 => underCall f.results.length init (states j)
    have path' : Path (returnMachine cache fallback m env) (hostedCall k a init) shifted := by
      refine ⟨rfl, ?_⟩
      intro j
      cases j with
      | zero =>
        change returnMachine cache fallback m env 0 (hostedCall k a init) = .inr (underCall f.results.length init (states 0))
        rw [path.start]
        exact enter_call (cache := cache) localFn row args
      | succ j => exact step_under _ _ (path.follows j)
    have tr (j : Nat) : hostedTrace (shifted (j+1)) = hostedTrace (states j) := by
      simp only [hostedTrace, shifted, underCall_store]
    have world (j : Nat) : hostedWorld (shifted (j+1)) = hostedWorld (states j) := by
      simp only [hostedWorld, shifted, underCall_store]
    refine .infinite path' ?_
    cases c <;> try contradiction
    · obtain ⟨cut, settled⟩ := outcome
      refine ⟨cut+1, ?_⟩
      rintro (_ | j) hj
      · omega
      rw [tr, world]
      exact settled j (by omega)
    · obtain ⟨each, more⟩ := outcome
      refine ⟨?_, ?_⟩
      · intro j idx h
        cases j with
        | zero =>
          have eq : hostedTrace (shifted 0) = hostedTrace (states 0) := by rw [path.start]; rfl
          rw [eq] at h ⊢
          exact each 0 idx h
        | succ j =>
          rw [tr] at h ⊢
          exact each j idx h
      · intro idx
        obtain ⟨j, found⟩ := more idx
        exact ⟨j+1, by rw [tr]; exact found⟩

/-- Move a safe hosted execution from the function body to the call
instruction. A nonempty result signature keeps the single returned lane
that the hosted machine accepts. -/
theorem hostedCall_runs (localFn : m.imports[k]? = none)
    (row : m.funcs[k - m.imports.length]? = some f) (args : init.args.size = f.numParams)
    (kept : 0 < f.results.length) (bad : UnsafeTrapFallback fallback)
    (run : TraceRuns (returnMachine cache fallback m env) hostedTrace hostedWorld (entryFrame a f init) c)
    (safe : c.isSafe) :
    TraceRuns (returnMachine cache fallback m env) hostedTrace hostedWorld
      (hostedCall k a init) (afterEntryCall c) := by
  refine hostedCall_runs_of_fits localFn row args ?_ bad run safe
  intro _ _ vs _ ok
  cases vs with
  | nil => exact Nat.zero_le _
  | cons v tail =>
    cases tail with
    | nil => exact kept
    | cons => exact False.elim ok

/-- A resolved function of an adapted module returns its declared number
of lanes, including the case where there are none. -/
theorem hostedCall_runs_adapted {reuse : FirTalos.Concrete.Hosting}
    {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : resolveHostsIn reuse hosted.symbolic = .ok hosts)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (bad : UnsafeTrapFallback fallback)
    (run : TraceRuns (returnMachine cache fallback hosted.adapted.wasmModule hosts.env)
      hostedTrace hostedWorld (entryFrame a f init) c)
    (safe : c.isSafe) :
    TraceRuns (returnMachine cache fallback hosted.adapted.wasmModule hosts.env)
      hostedTrace hostedWorld (hostedCall k a init) (afterEntryCall c) := by
  refine hostedCall_runs_of_fits localFn row args ?_ bad run safe
  intro i store vs at_ _
  exact (halted_length_of_hosted_run (art := hosted) resolved (List.mem_of_getElem? row) at_).symm.le

theorem afterEntryCall_safe (safe : c.isSafe) : (afterEntryCall c).isSafe := by
  cases c <;> exact safe

/-- The step index in the ideal witness does not affect the report prefix,
the world or the validity of the binary cut. -/
theorem afterEntryCall_refines {R X : Type} {res : R → RawTargetResult → Prop}
    {observe : ConcreteExternalEvent → Option Observed} {world : Nat}
    {cut : Array Observed → Nat → X → Prop} {out : Behavior Observed R X}
    (refines : Behavior.Refines Eq res cut out (projectOutcome observe world (afterEntryCall c))) :
    Behavior.Refines Eq res cut out (projectOutcome observe world c) := by
  cases c <;> try exact refines
  cases out <;> exact refines

/-- The top call has no locals or caller frames. The index just past the
last function gives the zero scratch shape in the actual linker table. -/
theorem hostedCall_related {before after : Fir.Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {R : Store Host → Store Unit → Prop} {b : Store Unit}
    (localFn : m.imports[k]? = none)
    (kept : (Linker.table before after code ρ).kept k)
    (rel : R a b) (init : TargetInit) :
    Related (Linker.table before after code ρ) m R (hostedCall k a init)
      (Observer.start ((Linker.table before after code ρ).func k) b (binaryEntryArgs init)) := by
  let j := before.imports.size + before.functions.size
  have shape : (Linker.table before after code ρ).shape j = ⟨0, 0⟩ := by
    simp [Linker.table, j]
  refine ⟨rel, j, ?_, .nil⟩
  apply Control.running (s := ⟨[], [], binaryEntryArgs init⟩)
      (t := ⟨[], [], binaryEntryArgs init⟩)
      (p := [.call k]) (q := [.call ((Linker.table before after code ρ).func k)])
  · rw [shape]
    exact ⟨rfl, ⟨[], rfl, rfl⟩, rfl, rfl⟩
  · exact .call localFn kept .nil

open private findExport_of_mem_exports_unique helper_export_unique_str
  from FirTalos.Binary.BinaryPureBridge

/-- The getter and the setter of a compiled artifact use the same global. -/
theorem FrontierExport.compiled {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (start : Linker.HeapStart art.linked g) : FrontierExport (translated art.linked rows) g := by
  have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ compiled
  have exported : Fir.Wasm.Emit.ResidentAllocator.frontierName ∈ art.linked.exports := by
    rw [exports.2.2.1]
    simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
  obtain ⟨idx, fn, lookup, adapted, row⟩ :=
    findExport_of_mem_exports_unique d.closed d.valid exports.2.2.1 d.translated exported
      (fun _ mem same => helper_export_unique_str (.inl rfl) (exports.2.2.1 ▸ mem) same)
      (start.frontier exported) rfl
  have closed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  exact FrontierExport.of_adapted lookup (by rw [closed]; rfl) (by rw [closed]; exact row) adapted


open Fir.Wasm.Concrete.SpecHeap Fir.Compiler.Primitives FirTalos.Resident.Reuse

/-- The hosted machine has the same arguments and world as the binary.
Its heap masks the report area and uses the page count after startup. -/
def binaryHostedInit (art : BinaryArtifact) (rows : List Wasm.Function)
    (blocks : ReleasedBlockIndex) (init : TargetInit) : TargetInit :=
  { init with state := { init.state with
      mem := sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem
        (binaryInitialStore (translated art.linked rows) [] init).mem.pages } }

/-- A safe run from the actual callee body suffices. Initial memory, the
outer call, its stack arguments at every step, and the frontier getter and
setter follow from compilation, decoding, and the input heap relation.
The linker still has to place the globals and callee, implement the imported
operations, and preserve the chosen cache projection.

This is the cold start: the hosted machine starts with empty slots, so `cold` asks that no
slot of the binary is filled. `hostedEntry_binaryRuns_all_warm` is the warm start, without
this premise. -/
theorem hostedEntry_binaryRuns_all {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {tgt : TargetOracle} {externals : ConcreteExternalImpl}
    {observe : ConcreteExternalEvent → Option Observed} {hosts : FirTalos.Concrete.ResolvedHosts}
    {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    {before : Fir.Wasm.Module}
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (bad : UnsafeTrapFallback fallback)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (cold : ∀ name ∈ binarySlots art, init.state.caches.lookup name = none) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let gs := (m.initialStore : Store Host).globals.globals
    let R := fun g => HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n observe)
    let input := binaryHostedInit art rows blocks init
    let slots := binarySlots art
    T.kept k →
    (∀ i v, T.live i → gs[i]? = some v → (n.initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    (∀ g, Linker.HeapStart art.linked g →
      Reading (R g) HostedExhausted start g →
      Writing (R g) HostedExhausted start g →
      Allocating n (R g) (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n hosts.env (R g) (shows (observer n slots init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) l q) →
    (∀ g, Linker.HeapStart art.linked g → ∀ {a b}, R g a b →
      ¬ (observer n slots init).full b → ∀ c ∈ returnedCaches slots b, c ∈ cache a) →
    TraceRuns (returnMachine cache fallback m hosts.env) hostedTrace hostedWorld
      (entryFrame (entryStore hosted input externals) f input) c → c.isSafe →
    binaryRuns tgt art (T.func k) init out →
    Behavior.Refines Eq (LinkedResult start) (binaryValidCut tgt art (T.func k) init)
      out (projectOutcome observe init.world c) := by
  intro n m T start gs R input slots kept globals distinct sep operations caches run safe binary
  let initial := entryStore hosted input externals
  obtain ⟨g, hStart, rel⟩ := compiled_hostedStoreRel_start (a₀ := initial)
    (dispatch := closureDispatch hosted.symbolic) (descriptors := closureDescriptors hosted.symbolic)
    (observe := observe) (T := T) (init := init) compiled d related
    rfl rfl rfl rfl rfl rfl globals distinct sep
  rw [← binaryInitialStore_cold cold] at rel
  have enough := supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init)
    (cache := cache) (fallback := fallback) (art := hosted) resolved localFn row
    (by simp [binaryEntryArgs, args])
  apply afterEntryCall_refines
  exact hostedStore_binaryRuns (hosted := hosted) d beforeRows layout resolved bad
    (FrontierExport.compiled compiled d hStart) (operations g hStart) (caches g hStart)
    (hostedCall_related localFn kept rel init) enough
    (hostedCall_runs_adapted (hosted := hosted) (a := initial) (init := init)
      resolved localFn row args bad run safe)
    (afterEntryCall_safe safe) binary

-- Preserve the named argument `nonvoid` for existing callers.
set_option linter.unusedVariables false in
/-- The original nonempty-result interface, for clients that know the entry ABI.
`cold` is as in `hostedEntry_binaryRuns_all`; `hostedEntry_binaryRuns_warm` is the warm form. -/
theorem hostedEntry_binaryRuns {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {tgt : TargetOracle} {externals : ConcreteExternalImpl}
    {observe : ConcreteExternalEvent → Option Observed} {hosts : FirTalos.Concrete.ResolvedHosts}
    {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    {before : Fir.Wasm.Module}
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (bad : UnsafeTrapFallback fallback)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams) (nonvoid : 0 < f.results.length)
    (cold : ∀ name ∈ binarySlots art, init.state.caches.lookup name = none) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let gs := (m.initialStore : Store Host).globals.globals
    let R := fun g => HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n observe)
    let input := binaryHostedInit art rows blocks init
    let slots := binarySlots art
    T.kept k →
    (∀ i v, T.live i → gs[i]? = some v → (n.initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    (∀ g, Linker.HeapStart art.linked g →
      Reading (R g) HostedExhausted start g →
      Writing (R g) HostedExhausted start g →
      Allocating n (R g) (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n hosts.env (R g) (shows (observer n slots init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) l q) →
    (∀ g, Linker.HeapStart art.linked g → ∀ {a b}, R g a b →
      ¬ (observer n slots init).full b → ∀ c ∈ returnedCaches slots b, c ∈ cache a) →
    TraceRuns (returnMachine cache fallback m hosts.env) hostedTrace hostedWorld
      (entryFrame (entryStore hosted input externals) f input) c → c.isSafe →
    binaryRuns tgt art (T.func k) init out →
    Behavior.Refines Eq (LinkedResult start) (binaryValidCut tgt art (T.func k) init)
      out (projectOutcome observe init.world c) :=
  hostedEntry_binaryRuns_all (hosted := hosted) (init := init) (tgt := tgt) (out := out)
    (externals := externals) (cache := cache) (observe := observe) (c := c)
    compiled d beforeRows layout resolved bad related localFn row args cold

/-- **The warm entry.** The hosted instance starts with the caches of the caller in the slots of its constants and
returns the caches that `readInstance` reads. The binary starts with the same caches in its own slots. There is no
premise on the caches of the caller.

`ready` says that the hosted start does not fail; `instanceRunsIn` goes wrong otherwise. `SlotPlaces` says where the
slots are; `compiled_hostedPlaces` gives it for every compiled binary. The store relation is that of the cold entry
for stores with the globals of the two modules, which no instruction adds or removes. -/
theorem hostedEntry_binaryRuns_all_warm {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {tgt : TargetOracle} {externals : ConcreteExternalImpl}
    {observe : ConcreteExternalEvent → Option Observed} {hosts : FirTalos.Concrete.ResolvedHosts}
    {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    {before : Fir.Wasm.Module}
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (bad : UnsafeTrapFallback fallback)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init) externals).host.failure? = none) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let gs := (m.initialStore : Store Host).globals.globals
    let R := fun g => Sized (HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n observe)) gs.length
      (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
    let input := binaryHostedInit art rows blocks init
    let slots := binarySlots art
    T.kept k →
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) slots →
    (∀ i v, T.live i → gs[i]? = some v → (n.initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    (∀ g, Linker.HeapStart art.linked g →
      Reading (R g) HostedExhausted start g →
      Writing (R g) HostedExhausted start g →
      Allocating n (R g) (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n hosts.env (R g) (shows (observer n slots init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) l q) →
    TraceRuns (returnMachine (readInstance hosted input) fallback m hosts.env) hostedTrace hostedWorld
      (entryFrame (initializeInstance hosted input externals) f input) c → c.isSafe →
    binaryRuns tgt art (T.func k) init out →
    Behavior.Refines Eq (LinkedResult start) (binaryValidCut tgt art (T.func k) init)
      out (projectOutcome observe init.world c) := by
  intro n m T start gs R input slots keptFn places globals distinct sep operations run safe binary
  let initial := initializeInstance hosted input externals
  obtain ⟨g, hStart, rel⟩ := compiled_hostedStoreRel_warm (hosted := hosted) (input := input) (externals := externals)
    (observe := observe) (T := T) (init := init) (slots := slots) compiled d related
    rfl rfl rfl ready places globals distinct sep
  have sized : R g initial (binaryInitialStore n slots init) :=
    ⟨rel, initializeInstance_globals_length ready, compiled_start_globals_length compiled d related slots⟩
  have enough := supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init)
    (cache := readInstance hosted input) (fallback := fallback) (art := hosted) resolved localFn row
    (by simp [binaryEntryArgs, args])
  apply afterEntryCall_refines
  exact hostedStore_binaryRuns_over (hosted := hosted) (R := R g) d beforeRows layout resolved bad
    (fun r => r.rel) Reading.sized Writing.sized Allocating.sized
    (fun i v _ alive r at_ => ⟨hostedStoreRel_globalSet i v alive r.rel at_,
      (List.length_set ..).trans r.size, (List.length_set ..).trans r.size'⟩)
    (FrontierExport.compiled compiled d hStart) (operations g hStart)
    (fun r _ => returnedCaches_readInstance r.rel places (r.size ▸ hosted_slots_range hosted))
    (hostedCall_related localFn keptFn sized init) enough
    (hostedCall_runs_adapted (hosted := hosted) (a := initial) (init := init)
      resolved localFn row args bad run safe)
    (afterEntryCall_safe safe) binary

-- Keep the named argument `nonvoid` of the cold form.
set_option linter.unusedVariables false in
/-- The warm entry for clients that know that the entry has a result. -/
theorem hostedEntry_binaryRuns_warm {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {code : Linker.Code} {ρ : Nat → Nat}
    {blocks : ReleasedBlockIndex} {h : Fir.LeanIR.Spec.Heap .bits32} {addrMap : AddrMap}
    {tgt : TargetOracle} {externals : ConcreteExternalImpl}
    {observe : ConcreteExternalEvent → Option Observed} {hosts : FirTalos.Concrete.ResolvedHosts}
    {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    {before : Fir.Wasm.Module}
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (bad : UnsafeTrapFallback fallback)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams) (nonvoid : 0 < f.results.length)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init) externals).host.failure? = none) :
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let gs := (m.initialStore : Store Host).globals.globals
    let R := fun g => Sized (HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n observe)) gs.length
      (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
    let input := binaryHostedInit art rows blocks init
    let slots := binarySlots art
    T.kept k →
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) slots →
    (∀ i v, T.live i → gs[i]? = some v → (n.initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    (∀ g, Linker.HeapStart art.linked g →
      Reading (R g) HostedExhausted start g →
      Writing (R g) HostedExhausted start g →
      Allocating n (R g) (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n hosts.env (R g) (shows (observer n slots init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) l q) →
    TraceRuns (returnMachine (readInstance hosted input) fallback m hosts.env) hostedTrace hostedWorld
      (entryFrame (initializeInstance hosted input externals) f input) c → c.isSafe →
    binaryRuns tgt art (T.func k) init out →
    Behavior.Refines Eq (LinkedResult start) (binaryValidCut tgt art (T.func k) init)
      out (projectOutcome observe init.world c) :=
  hostedEntry_binaryRuns_all_warm (hosted := hosted) (init := init) (tgt := tgt) (out := out)
    (externals := externals) (observe := observe) (c := c)
    compiled d beforeRows layout resolved bad related localFn row args ready

end FirTalos.Linking

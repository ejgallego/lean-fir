import Batteries.Tactic.OpenPrivate
import FirTalos.HostedApplyEntry
import FirTalos.HostedClosureFrame

/-!
# Frames of the apply functions

A site without a row for its closure calls `apply_n`, and a row of `apply_n`
with too many arguments calls the next apply function. The source has no such
frames: there the closure is applied at the site.

- `ResultFrame.forward`: a row of an apply function waits for the result. It
  stores the result and returns it. The source has no frame for it.
- `ApplyFrame.pending`: a row waits for a function that it will apply to the
  arguments that are left. The source has the frame `.apply` with these
  arguments. The frame relates the words in the locals to the values only.
  Their ownership is a fact of the source, which counts the arguments of an
  `.apply` frame as roots.

A frame `.apply` of the source stands directly on the frame of a let. So below
`pending` and `forward` there is no other `pending`.

If the function of a pending row returns an erased value, the source goes wrong
when it applies this value. So nothing is needed after such a return.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private unwind_under_labels reload_result_local from FirTalos.HostedClosureUnder

/-- The code of `storeResult`. -/
def storeProg (n : Nat) (k : AbiKind) : Wasm.Program :=
  if k == .erased then [.localSet (n + 2), .const 0, .localSet (n + 1)] else [.localSet (n + 1)]

/-- The code of `applyExcess`. -/
def excessProg (n taken callee : Nat) : Wasm.Program :=
  .localGet (n + 1) :: (List.range (n - taken)).map (fun i => .localGet (taken + i + 1)) ++
    [.call callee, .localSet (n + 1)]

/-- The frames of a call in a row of `apply_n`, below `depth` other tests. `after` is the code of the row
after the call. -/
def rowFrames (n : Nat) (ls : Wasm.Locals) (depth : Nat) (after outer : Wasm.Program)
    (frames : List StructuredWasmFrame) : List StructuredWasmFrame :=
  .call 1 [] ls after :: (List.replicate depth (.label 0 [] []) ++
    .label 0 [] (.localGet (n + 1) :: .ret :: outer) :: frames)

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
  {Stack : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}

/-- The frames that wait for the result of an application: the let of the site, below any number of rows
that forward the result. The site calls from a row or after its tests (`site`). A site without rows has no tests,
and it calls the apply function directly (`bare`). -/
inductive ResultFrame (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name)
    (closureCands : Option (Array Spec.Decl))
    (Stack : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | site {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
      (frame : ClosureFrame mod art caches closureCands Stack sf wf am k) :
      ResultFrame mod art caches closureCands Stack sf wf am k
  | bare {sc : Spec.Scope .bits32} {y : FVarId} {letTy : ImpureType} {tail : Spec.Code} {ls : Wasm.Locals}
      {dest : Nat} {rest : Wasm.Program} {inner : List StructuredWasmFrame} {amSaved am : AddrMap}
      {callerKind : AbiKind} {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      (caller : Nonempty (KeptCaller mod art caches closureCands sc y letTy tail ls dest rest inner amSaved .tobject
        callerKind))
      (amExt : amSaved.Extends am) (tailStack : Stack sRest wRest amSaved callerKind) :
      ResultFrame mod art caches closureCands Stack (.bind sc y letTy tail :: sRest)
        (.call 1 [] ls (.localSet dest :: .localGet dest :: .localSet dest :: rest) :: (inner ++ wRest)) am .tobject
  | forward {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
      {n : Nat} {ls : Wasm.Locals} {outer : Wasm.Program} (depth : Nat)
      (slots : ls.params.length + ls.locals.length = n + 3) (passes : Passable k)
      (below : ResultFrame mod art caches closureCands Stack sf wf am .tobject) :
      ResultFrame mod art caches closureCands Stack sf (rowFrames n ls depth (storeProg n k) outer wf) am k

/-- The frames of a function that a site or a row of an apply function has called. -/
inductive ApplyFrame (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name)
    (closureCands : Option (Array Spec.Decl))
    (Stack : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | result {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
      (frame : ResultFrame mod art caches closureCands Stack sf wf am k) :
      ApplyFrame mod art caches closureCands Stack sf wf am k
  | pending {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
      {n taken callee : Nat} {ls : Wasm.Locals} {outer : Wasm.Program} {extra : Array (Spec.Value .bits32)}
      {fields : List Word32} (depth : Nat)
      (slots : ls.params.length + ls.locals.length = n + 3) (passes : Passable k)
      (more : taken < n) (count : extra.size = n - taken)
      (loads : ∀ (i : Nat) (w : Word32), fields[i]? = some w → ls.get (taken + i + 1) = some (objectArg w))
      (values : TraceRel (SpecValueRel am) (fields.map ConcreteValue.word32).toArray extra)
      (called : callIndex? art.symbolic (.declaration (applyName (n - taken))) = some callee)
      (below : ResultFrame mod art caches closureCands Stack sf wf am .tobject) :
      ApplyFrame mod art caches closureCands Stack (.apply extra :: sf)
        (rowFrames n ls depth (storeProg n k ++ excessProg n taken callee) outer wf) am k

theorem ResultFrame.mono {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am am' : AddrMap}
    {k : AbiKind} (frame : ResultFrame mod art caches closureCands Stack sf wf am k) (ext : am.Extends am') :
    ResultFrame mod art caches closureCands Stack sf wf am' k := by
  induction frame with
  | site frame => exact .site (frame.mono ext)
  | bare caller amExt tailStack => exact .bare caller (amExt.trans ext) tailStack
  | forward depth slots passes _ ih => exact .forward depth slots passes (ih ext)

theorem ApplyFrame.mono {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am am' : AddrMap}
    {k : AbiKind} (frame : ApplyFrame mod art caches closureCands Stack sf wf am k) (ext : am.Extends am') :
    ApplyFrame mod art caches closureCands Stack sf wf am' k := by
  cases frame with
  | result frame => exact .result (frame.mono ext)
  | pending depth slots passes more count loads values called below =>
    exact .pending depth slots passes more count loads
      ⟨values.1, fun i left right => (values.2 i left right).mono ext⟩ called (below.mono ext)

/-- A row of an apply function calls functions with these kinds of results only. -/
theorem ResultFrame.passable {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap}
    {k : AbiKind} (frame : ResultFrame mod art caches closureCands Stack sf wf am k) :
    ClosureFrame mod art caches closureCands Stack sf wf am k ∨ Passable k := by
  cases frame with
  | site frame => exact .inl frame
  | bare => exact .inr (.inr rfl)
  | forward _ _ passes _ => exact .inr passes

/-- The top frame is a call. -/
theorem ResultFrame.top {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
    (frame : ResultFrame mod art caches closureCands Stack sf wf am k) :
    ∃ ls after rest, wf = .call 1 [] ls after :: rest := by
  cases frame with
  | site frame => cases frame with | exact => exact ⟨_, _, _, rfl⟩
  | bare => exact ⟨_, _, _, rfl⟩
  | forward => exact ⟨_, _, _, rfl⟩

/-- The source waits in the let of the site. -/
theorem ResultFrame.bind {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
    (frame : ResultFrame mod art caches closureCands Stack sf wf am k) :
    ∃ sc y t k rest, sf = .bind sc y t k :: rest := by
  induction frame with
  | site frame => cases frame with | exact => exact ⟨_, _, _, _, _, rfl⟩
  | bare => exact ⟨_, _, _, _, _, rfl⟩
  | forward _ _ _ _ ih => exact ih

/-! ## Running the end of a row -/

section
variable {module : Wasm.Module} {env : Wasm.HostEnv Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {store : Wasm.Store Host}
  {ls : Wasm.Locals} {rest outer : Wasm.Program} {frames wf : List StructuredWasmFrame} {n time : Nat}
  {k : AbiKind} {w : Word32} {v : Spec.Value .bits32} {am : AddrMap}

/-- A call has returned the word `w` into the frames `wf`. -/
def Back (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome) (module : Wasm.Module)
    (env : Wasm.HostEnv Host) (start : StructuredWasmState Host) (store : Wasm.Store Host)
    (wf : List StructuredWasmFrame) (w : Word32) (time : Nat) : Prop :=
  ∃ ls after rest, wf = .call 1 [] ls after :: rest ∧
    atTime (returnMachine cache trap module env) start time =
      .inr ⟨store, .running { ls with values := [objectArg w] } after, rest⟩

/-- The code `localGet; ret` returns to the call frame below the labels. -/
theorem return_back {i : Nat} {labels : List StructuredWasmFrame} (all : AllLabels labels)
    (top : ∃ ls after rest, wf = .call 1 [] ls after :: rest) (load : ls.get i = some (objectArg w))
    (empty : ls.values = [])
    (at_ : atTime (returnMachine cache trap module env) initial time =
      .inr ⟨store, .running ls (.localGet i :: .ret :: outer), labels ++ wf⟩) :
    Back cache trap module env initial store wf w (time + labels.length + 3) := by
  obtain ⟨cls, after, rest, rfl⟩ := top
  refine ⟨cls, after, rest, rfl, ?_⟩
  have get : Wasm.execOne 1 module store ls (.localGet i) env = .Fallthrough store { ls with values := [objectArg w] } := by
    simp only [Wasm.execOne.eq_def, load, empty]
  have ret : atTime (returnMachine cache trap module env) initial (time + 2) =
      .inr ⟨store, .returning [objectArg w], labels ++ .call 1 [] cls after :: rest⟩ := by
    rw [atTime_succ, atTime_succ, at_]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, get]
  have unwound := directCall_unwind_labels all ret
  rw [show time + labels.length + 3 = time + 2 + labels.length + 1 by omega, atTime_succ, unwound]
  simp [returnMachine, targetStepWithTerminal]

theorem set_local {i : Nat} {x : Wasm.Value} {vs : List Wasm.Value}
    (inside : i < ls.params.length + ls.locals.length)
    (at_ : atTime (returnMachine cache trap module env) initial time =
      .inr ⟨store, .running { ls with values := x :: vs } (.localSet i :: rest), frames⟩) :
    ∃ out : Wasm.Locals, out.values = vs ∧ out.params.length = ls.params.length ∧
      out.locals.length = ls.locals.length ∧ out.get i = some x ∧ (∀ j, j ≠ i → out.get j = ls.get j) ∧
      atTime (returnMachine cache trap module env) initial (time + 1) = .inr ⟨store, .running out rest, frames⟩ := by
  obtain ⟨updated, set⟩ := locals_set?_exists (locals := { ls with values := x :: vs }) (value := x) inside
  have update := localUpdate_of_set? set
  have lens := locals_lengths_of_set? set
  refine ⟨{ updated with values := vs }, rfl, lens.1, lens.2, update.1, fun j ne => update.2 ne, ?_⟩
  have run : Wasm.execOne 1 module store { ls with values := x :: vs } (.localSet i) env =
      .Fallthrough store { updated with values := vs } := by simp only [Wasm.execOne.eq_def, set]
  rw [atTime_succ, at_]
  simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, run]

/-- The code loads the words. -/
def LoadsWord (ls : Wasm.Locals) (i : Wasm.Instruction) (w : Word32) : Prop :=
  (i = .const 0 ∧ w = .zero) ∨ ∃ slot, i = .localGet slot ∧ ls.get slot = some (objectArg w)

/-- **Loading words onto the stack.** -/
theorem load_words {code : Wasm.Program} {words : List Word32} (loads : List.Forall₂ (LoadsWord ls) code words) :
    ∀ (vs : List Wasm.Value) (time : Nat)
      (_ : atTime (returnMachine cache trap module env) initial time =
        .inr ⟨store, .running { ls with values := vs } (code ++ rest), frames⟩),
      atTime (returnMachine cache trap module env) initial (time + code.length) =
        .inr ⟨store, .running { ls with values := (words.map objectArg).reverse ++ vs } rest, frames⟩ := by
  induction loads with
  | nil => intro vs time at_; simpa using at_
  | @cons i w code words one _ ih =>
    intro vs time at_
    have next : atTime (returnMachine cache trap module env) initial (time + 1) =
        .inr ⟨store, .running { ls with values := objectArg w :: vs } (code ++ rest), frames⟩ := by
      rw [atTime_succ, at_]
      rcases one with ⟨rfl, rfl⟩ | ⟨slot, rfl, load⟩
      · simp only [List.cons_append, returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
          Wasm.execOne.eq_def]
        rfl
      · have load : ({ ls with values := vs } : Wasm.Locals).get slot = some (objectArg w) := load
        simp only [List.cons_append, returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
          Wasm.execOne.eq_def, load]
    have done := ih _ _ next
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using done

/-- **Storing the result of a row.** The result is an object word afterwards. -/
theorem store_result (slots : ls.params.length + ls.locals.length = n + 3) (passes : Passable k)
    (kind : ValueMatchesKind k v) (val : SpecValueRel am (.word32 w) v)
    (at_ : atTime (returnMachine cache trap module env) initial time =
      .inr ⟨store, .running { ls with values := [objectArg w] } (storeProg n k ++ rest), frames⟩) :
    ∃ (out : Wasm.Locals) (time' : Nat) (w' : Word32), time ≤ time' ∧ out.values = [] ∧
      out.params.length + out.locals.length = n + 3 ∧ out.get (n + 1) = some (objectArg w') ∧
      (∀ j ≤ n, out.get j = ls.get j) ∧ SpecValueRel am (.word32 w') v ∧ ValueMatchesKind .tobject v ∧
      atTime (returnMachine cache trap module env) initial time' = .inr ⟨store, .running out rest, frames⟩ := by
  unfold storeProg at at_
  by_cases gone : k = .erased
  · subst k
    cases kind
    simp only [BEq.rfl, ↓reduceIte, List.cons_append, List.nil_append] at at_
    obtain ⟨o1, v1, p1, l1, _, k1, at1⟩ := set_local (by omega) at_
    have at2 : atTime (returnMachine cache trap module env) initial (time + 2) =
        .inr ⟨store, .running { o1 with values := objectArg .zero :: [] } (.localSet (n + 1) :: rest), frames⟩ := by
      rw [atTime_succ, at1]
      simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, Wasm.execOne.eq_def, v1]
      rfl
    obtain ⟨o2, v2, p2, l2, g2, k2, at3⟩ := set_local (by omega) at2
    exact ⟨o2, _, .zero, by omega, v2, by omega, g2,
      fun j le => (k2 j (by omega)).trans (k1 j (by omega)), .erased, .inr rfl, at3⟩
  · have no : (k == AbiKind.erased) = false := by simpa using gone
    simp only [no, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at at_
    obtain ⟨o1, v1, p1, l1, g1, k1, at1⟩ := set_local (by omega) at_
    refine ⟨o1, _, w, by omega, v1, by omega, g1, fun j le => k1 j (by omega), val, ?_, at1⟩
    have o := passes.resolve_left gone
    cases k <;> first | (cases o; done) | exact kind

/-- The load of the result at a site without rows. -/
theorem leave_bare {dest : Nat} {v : Wasm.Value} (load : ls.get dest = some v) (empty : ls.values = [])
    (at_ : atTime (returnMachine cache trap module env) initial time =
      .inr ⟨store, .running ls (.localGet dest :: .localSet dest :: rest), frames⟩) :
    atTime (returnMachine cache trap module env) initial (time + 2) = .inr ⟨store, .running ls rest, frames⟩ :=
  reload_result_local hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) module env rfl rfl load empty at_

/-- The end of an apply function: leave the tests, load the result and return it. -/
theorem leave_apply {depth : Nat} (top : ∃ ls after rest, wf = .call 1 [] ls after :: rest)
    (load : ls.get (n + 1) = some (objectArg w)) (empty : ls.values = [])
    (at_ : atTime (returnMachine cache trap module env) initial time = .inr ⟨store, .running ls [],
      List.replicate depth (.label 0 [] []) ++ .label 0 [] (.localGet (n + 1) :: .ret :: outer) :: wf⟩) :
    Back cache trap module env initial store wf w (time + depth + 4) := by
  have after := unwind_under_labels hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) module env (frames := wf) empty
    (show atTime (returnMachine cache trap module env) initial time = .inr ⟨store, .running ls [],
      List.replicate depth (.label 0 [] []) ++ [.label 0 [] (.localGet (n + 1) :: .ret :: outer)] ++ wf⟩ by
        simpa using at_)
  exact return_back (labels := []) trivial top load empty after

end

/-- **A forwarding row returns its result.** -/
theorem ResultFrame.climb {module : Wasm.Module} {env : Wasm.HostEnv Host} {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome} {store : Wasm.Store Host} {ls : Wasm.Locals}
    {outer : Wasm.Program} {wf : List StructuredWasmFrame} {sf : List (Spec.Frame .bits32)} {n depth time : Nat}
    {k : AbiKind} {w : Word32} {v : Spec.Value .bits32} {am : AddrMap}
    (below : ResultFrame mod art caches closureCands Stack sf wf am .tobject)
    (slots : ls.params.length + ls.locals.length = n + 3) (passes : Passable k)
    (kind : ValueMatchesKind k v) (val : SpecValueRel am (.word32 w) v)
    (back : Back cache trap module env initial store (rowFrames n ls depth (storeProg n k) outer wf) w time) :
    ∃ time' w', time ≤ time' ∧ SpecValueRel am (.word32 w') v ∧ ValueMatchesKind .tobject v ∧
      Back cache trap module env initial store wf w' time' := by
  obtain ⟨_, _, _, eq, at_⟩ := back
  cases eq
  obtain ⟨out, time', w', le, empty, _, load, _, val', kind', at'⟩ :=
    store_result (rest := []) slots passes kind val (by rw [List.append_nil]; exact at_)
  exact ⟨_, w', by omega, val', kind', leave_apply below.top load empty at'⟩

/-! ## The frames of a whole run -/

/-- The custom frames of a run with closures. The frames below are general frames, which can again contain these. -/
inductive ApplyFrames (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name)
    (closureCands : Option (Array Spec.Decl)) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | intro {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind} (frame : ApplyFrame mod art caches closureCands
      (GeneralFrameStackRel mod art caches closureCands (ApplyFrames mod art caches closureCands)) sf wf am k) :
      ApplyFrames mod art caches closureCands sf wf am k
/-- The frames stay related when the address map grows. -/
theorem ApplyFrames.mono {mod : Spec.Module} {art : HostedArtifact} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)} {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame}
    {am am' : AddrMap} {k : AbiKind}
    (frame : ApplyFrames mod art caches closureCands sf wf am k) (ext : am.Extends am') :
    ApplyFrames mod art caches closureCands sf wf am' k := by
  cases frame with | intro frame => exact .intro (frame.mono ext)

end FirTalos.HostedSteps

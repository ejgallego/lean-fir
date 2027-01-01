module

public import FirTalos.HostedDirect
import all FirTalos.HostedScalarPrefix
import all FirTalos.HostedConstants
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import all Fir.Compiler.HeapLiterals

/-!
# Nullary scalar chains through the hosted compiler

Nullary constants enter through a ground or lazy-cache frame. The scalar
body itself preserves that frame; its final persistence step is analyzed at
the call boundary below.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private scalar_progress from FirTalos.HostedScalarPrefix
open private Push Push.step scalar_shape from FirTalos.HostedConstants
open private split_program from FirTalos.HostedContinuation
open private return_source return_adapted execute_return from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals

/-- Accepted, unscheduled nullary entries are either ground constants or
non-eager lazy constants. -/
private theorem nullary_init_kind
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true) :
    (mod.metaOf entry).initClass = .simpleGround ∨
      ((mod.metaOf entry).initClass = .closedLazy ∧ (mod.metaOf entry).eager = false) := by
  obtain ⟨checked, noInit⟩ := accepted.start
  have wf := Spec.checkModule_sound checked
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have name : decl.name = entry := by
    simpa [Program.findDecl?] using Array.find?_some found
  have valid := wf.metadata decl mem
  unfold Spec.Module.validDecl at valid
  rw [name] at valid
  cases classEq : (mod.metaOf entry).initClass with
  | simpleGround => exact Or.inl rfl
  | closedLazy =>
      have eagerFalse : (mod.metaOf entry).eager = false := by
        simp only [Id.run, classEq, noInit] at valid
        split_ifs at valid <;> try contradiction
        cases eager : (mod.metaOf entry).eager <;>
          simp [classEq, nullary, eager, noInit, Fir.LeanIR.Spec.DeclMeta.scheduled] at valid ⊢
      exact Or.inr ⟨rfl, eagerFalse⟩
  | ioInit =>
      simp only [Id.run, classEq, noInit] at valid
      split_ifs at valid <;> try contradiction
      cases init : (mod.metaOf entry).initializer? with
      | none => simp [init] at valid
      | some f => cases initDecl : mod.program.findDecl? f <;> simp [init, initDecl] at valid
  | initEffect =>
      simp_all [Id.run, classEq, nullary, noInit, Fir.LeanIR.Spec.DeclMeta.scheduled]
  | moduleInit =>
      simp_all [Id.run, classEq, nullary, noInit, Fir.LeanIR.Spec.DeclMeta.scheduled]
  | regular =>
      simp_all [Id.run, classEq, nullary, noInit, Fir.LeanIR.Spec.DeclMeta.scheduled]

/-- A nullary call enters its code with its source cache persistence frame. -/
private theorem nullary_start
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (isCode : decl.value = .code body)
    (argsEmpty : input.args = #[])
    (cacheMiss : input.rt.globals.lookup entry = none) :
    ∃ ty, ImpureType.ofExpr? decl.type = some ty ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) 2 =
          .inr ⟨.code (entryScope decl input ty) body, [.cache entry], input.rt⟩ := by
  obtain ⟨checked, noInit⟩ := accepted.start
  have wf := Spec.checkModule_sound checked
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have paramsEmpty : decl.params = #[] := by simpa using nullary
  obtain ⟨ty, _, typeEq, _⟩ := wf.typed.declarations decl mem
  have scopeEq : entryScope decl input ty = { env := [], result := some ty } := by
    simp [entryScope, paramsEmpty, argsEmpty, Spec.RC.pairs]
  have kind := nullary_init_kind accepted found nullary
  rcases kind with ground | ⟨lazy, eager⟩
  · refine ⟨ty, typeEq, ?_⟩
    have initStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) =
        .inr { control := .call entry #[], frames := [], rt := input.rt } := by
      simp [Spec.step, Spec.advance, Spec.start, Spec.initNext, noInit, argsEmpty,
        Spec.ensure, bind, Except.bind, pure, Except.pure]
    have invokeStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        { control := .call entry #[], frames := [], rt := input.rt } =
        .inr ⟨.code ⟨[], [], some ty⟩ body, [.cache entry], input.rt⟩ := by
      simp [Spec.step, Spec.advance, Spec.invoke, found, isCode, ground, cacheMiss, paramsEmpty,
        typeEq, Spec.bindParams, Spec.need, Spec.ensure, entryScope, Spec.RC.pairs,
        bind, Except.bind, pure, Except.pure]
    calc
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) 2 =
          Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
            { control := .call entry #[], frames := [], rt := input.rt } := by
        simp [Spec.atTime, initStep]
      _ = .inr ⟨.code (entryScope decl input ty) body, [.cache entry], input.rt⟩ := by
        simpa [scopeEq] using invokeStep
  · refine ⟨ty, typeEq, ?_⟩
    have classNotIo : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := by decide
    have initStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) =
        .inr { control := .call entry #[], frames := [], rt := input.rt } := by
      simp [Spec.step, Spec.advance, Spec.start, Spec.initNext, noInit, argsEmpty,
        Spec.ensure, bind, Except.bind, pure, Except.pure]
    have invokeStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        { control := .call entry #[], frames := [], rt := input.rt } =
        .inr ⟨.code ⟨[], [], some ty⟩ body, [.cache entry], input.rt⟩ := by
      simp [Spec.step, Spec.advance, Spec.invoke, found, isCode, lazy, eager, classNotIo,
        cacheMiss, paramsEmpty, typeEq, Spec.bindParams, Spec.need, Spec.ensure,
        entryScope, Spec.RC.pairs,
        bind, Except.bind, pure, Except.pure]
    calc
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) 2 =
          Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
            { control := .call entry #[], frames := [], rt := input.rt } := by
        simp [Spec.atTime, initStep]
      _ = .inr ⟨.code (entryScope decl input ty) body, [.cache entry], input.rt⟩ := by
        simpa [scopeEq] using invokeStep

variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32} {sc : Spec.Scope .bits32}
  {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {src : Fir.Wasm.Module}
  {lit : LCNF.LitValue} {d : LCNF.LetDecl .impure} {tail body : Spec.Code}
  {code : List Fir.Wasm.Instruction} {n count : Nat}
  {art : HostedArtifact} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome}
  {wm : Wasm.Module} {env : Wasm.HostEnv Host} {time : Nat}
  {store : Wasm.Store Host} {initial : StructuredWasmState Host}
  {ls : Wasm.Locals} {program outer : Wasm.Program} {am : AddrMap}
  {ty : ScalarType}

private theorem outgoing_le_noSlots (heap : Spec.Heap .bits32)
    (slots : Spec.OpenSlots) (i l : Spec.Location) :
    Spec.outgoing slots i l heap[i]? ≤ Spec.outgoing Spec.noSlots i l heap[i]? := by
  cases cell : heap[i]? with
  | none => simp [Spec.outgoing]
  | some c =>
      by_cases live : c.live = true
      · simp only [Spec.outgoing, live, ite_eq_left]
        apply List.countP_mono_left
        intro j _ present
        exact Bool.right_eq_true_of_and_eq_true present
      · simp [Spec.outgoing, live]

private theorem sum_map_mono (indices : List Nat) (f g : Nat → Nat)
    (step : ∀ i, f i ≤ g i) :
    (indices.map f).sum ≤ (indices.map g).sum := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (step i) ih

private theorem slotCount_le_noSlots (heap : Spec.Heap .bits32)
    (slots : Spec.OpenSlots) (l : Spec.Location) :
    Spec.slotCount heap slots l ≤ Spec.slotCount heap Spec.noSlots l := by
  unfold Spec.slotCount
  exact sum_map_mono (List.range heap.size)
    (fun i => Spec.outgoing slots i l heap[i]?)
    (fun i => Spec.outgoing Spec.noSlots i l heap[i]?)
    (fun i => outgoing_le_noSlots heap slots i l)

/-- A scalar return under a ground/cache persistence frame has the same root
counts as the entry. Close the tier-one cut at that boundary so the exact
pre-cache runtime can serve as the result witness. -/
private theorem owned_nullary_return_frame
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (noInit : mod.initOrder = [])
    (argsEmpty : input.args = #[])
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (frame : frames = [.cache entry])
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v mode, frames, input.rt⟩)
    (scalar : v.loc? = none) :
    Spec.Owned mod ⟨.ret v mode, [], input.rt⟩ [] Spec.noSlots input.base := by
  have paramsEmpty : decl.params = #[] := by simpa using nullary
  have initialAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 0 =
      .inr (Spec.start mod entry input.args input.rt) := rfl
  have initial := evidence.preserved.owned 0 _ initialAt
  rw [evidence.preserved.initial] at initial
  change Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base at initial
  have final := evidence.preserved.owned n _ reached
  have noVars : (evidence.cuts n).vars = [] := by
    simpa [Spec.Aligned, Spec.bindings, frame] using final.aligned
  rw [noVars] at final
  have frameRoots : Spec.State.roots ⟨.ret v mode, frames, input.rt⟩ mod
      (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base) =
      Spec.State.roots ⟨.ret v mode, [], input.rt⟩ mod
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base) := by
    rw [frame]
    simp [Spec.State.roots, Spec.savedRoots]
  have initialHeap : Spec.Ownership mod input.rt
      (Spec.State.roots (Spec.start mod entry input.args input.rt) mod
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)) Spec.noSlots := by
    simpa [Spec.locals, Spec.start] using initial.heap
  have finalHeap : Spec.Ownership mod input.rt
      (Spec.State.roots ⟨.ret v mode, [], input.rt⟩ mod
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base))
      (evidence.cuts n).slots := by
    have heap := final.heap
    rw [frameRoots] at heap
    simpa [Spec.locals] using heap
  have covered : ∀ l,
      (Spec.State.roots ⟨.ret v mode, [], input.rt⟩ mod
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)).owned.count l ≤
      (Spec.State.roots (Spec.start mod entry input.args input.rt) mod
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)).owned.count l := by
    intro l
    simp [Spec.State.roots, Spec.savedRoots, Spec.locals, Spec.start, Spec.Roots.arguments,
      argsEmpty, paramsEmpty, scalar, Spec.Roots.add, found]
  have closedHeap : Spec.Ownership mod input.rt
      (Spec.State.roots ⟨.ret v mode, [], input.rt⟩ mod
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)) Spec.noSlots := by
    refine {
      rootsLive := ?_
      loans := ?_
      global := finalHeap.global
      coherent := ?_
      opened := ?_
      graph := ?_ }
    · exact finalHeap.rootsLive
    · intro l present
      obtain ⟨cell, found, condition⟩ := finalHeap.loans l present
      refine ⟨cell, found, ?_⟩
      rcases condition with owned | edge | persistent | frozen
      · exact Or.inl owned
      · exact Or.inr (Or.inl (Nat.lt_of_lt_of_le edge
          (slotCount_le_noSlots input.rt.heap (evidence.cuts n).slots l)))
      · exact Or.inr (Or.inr (Or.inl persistent))
      · exact Or.inr (Or.inr (Or.inr frozen))
    · intro l cell present live
      obtain ⟨wellFormed, finalBalance⟩ := finalHeap.coherent l cell present live
      refine ⟨wellFormed, ?_⟩
      rcases finalBalance with persistent | frozen | ordinary
      · exact Or.inl persistent
      · exact Or.inr (Or.inl frozen)
      · obtain ⟨notPersistent, notFrozen, positive, bounded, finalEq⟩ := ordinary
        obtain ⟨_, initialBalance⟩ := initialHeap.coherent l cell present live
        have initialEq : cell.rc =
            (Spec.State.roots (Spec.start mod entry input.args input.rt) mod
              (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)).owned.count l +
              Spec.slotCount input.rt.heap Spec.noSlots l := by
          rcases initialBalance with persistent | frozen | normal
          · simp [persistent.1] at notPersistent
          · simp [frozen.2.1] at notFrozen
          · exact normal.2.2.2.2
        have countLe := covered l
        have slotsLe := slotCount_le_noSlots input.rt.heap (evidence.cuts n).slots l
        have slotsEq : Spec.slotCount input.rt.heap Spec.noSlots l =
            Spec.slotCount input.rt.heap (evidence.cuts n).slots l := by omega
        exact Or.inr (Or.inr ⟨notPersistent, notFrozen, positive, bounded, by
          rw [slotsEq]
          exact finalEq⟩)
    · intro l j opened
      simp [Spec.noSlots] at opened
    · obtain ⟨rank, ordered⟩ := initialHeap.graph
      refine ⟨rank, ?_⟩
      intro l cell j value child c live get closed points
      exact ordered l cell j value child c live get (by simp [Spec.noSlots]) points
  refine ⟨by simp [Spec.Aligned, Spec.bindings], ?_⟩
  simpa [Spec.State.roots, Spec.savedRoots, Spec.locals] using closedHeap

/-- One scalar literal step while retaining an arbitrary source frame stack.
The emitted target prefix and local image remain the same as in the
frame-free case. -/
private theorem inline_literal_step_frame
    {frames : List (Spec.Frame .bits32)}
    (rhs : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc (.let d tail),frames,input.rt⟩)
    (compiled : compileCode ctx (.let d tail) = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (targetAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v out rest last,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+1) =
          .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail,frames,input.rt⟩ ∧
      compileCode ctx tail = .ok rest ∧ instructions src fn [] rest = .ok last ∧
      Nonempty (LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap wm env) initial (time+2) =
        .inr ⟨store,.running out (last ++ outer),[]⟩ := by
  obtain ⟨next,step⟩ := scalar_progress evidence sourceAt rfl rhs scalar
  obtain ⟨value,rest,head,compiledRest,rfl⟩ := compileCode_let_inv compiled
  obtain ⟨first,last,part,emittedRest,rfl⟩ := split_program emitted
  obtain ⟨kind,v,rfl,_,valueEq,stepEq⟩ := step_literal rhs rfl step head
  obtain ⟨idx,inst,c,heapEq,val,found,rfl,push⟩ := scalar_shape am scalar valueEq part
  rw [heapEq] at stepEq
  subst next
  have reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n+1) =
      .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail,frames,input.rt⟩ := by
    rw [Spec.atTime, sourceAt]
    exact step
  let trace := fun s : Wasm.Store Host => s.host.runtime.trace
  let classify := classifyHeapTrap (viewEvents id) trap
  obtain ⟨_,exec⟩ := Push.step (initial := store) hostedAtomic trace (readReturn cache)
    classify push (fun _ => rfl) (fun _ => rfl) wm env ls (.localSet idx :: (last ++ outer)) []
  obtain ⟨out,update,pars,locals,stack,_,assign⟩ :=
    assign_step hostedAtomic trace (readReturn cache) classify found ls
      (by simpa using image.shape) rfl (physicalOfLane c.toLaneValue) wm env store
      (last ++ outer) []
  have later : atTime (returnMachine cache trap wm env) initial (time+2) =
      .inr ⟨store,.running out (last ++ outer),[]⟩ := by
    rw [atTime_succ, atTime_succ, targetAt]
    simp only [returnMachine, List.cons_append, List.nil_append]
    dsimp only [trace,classify] at exec
    rw [exec]
    exact assign (time+1)
  have updated := image.assign found (.refl _) val update pars locals
  have complete : LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out :=
    { updated with reads := fun _ read => updated.reads (.inr trivial) read }
  exact ⟨v,out,rest,last,reached,compiledRest,emittedRest,⟨complete⟩,stack,later⟩

/-- Evaluate a scalar literal chain under an arbitrary source frame stack and
the corresponding physical target row. -/
theorem ScalarBody.run_frame
    {frames : List (Spec.Frame .bits32)}
    (chain : ScalarBody body count)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code sc body,frames,input.rt⟩)
    (result : sc.result = some (.scalar ty))
    (compiled : compileCode ctx body = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (empty : ls.values = [])
    (targetAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v c,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + count + 1) =
          .inr ⟨.ret v,frames,input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      atTime (returnMachine cache trap wm env) initial (time + 2 * count + 4) =
        .inl (.terminates store.host.runtime.trace store.host.runtime.world
          ⟨⟨store.host.runtime.heap,cache store⟩,c⟩) := by
  induction chain generalizing n time sc frames ls code program with
  | done x =>
      obtain ⟨kept,v,step,immediate⟩ := scalar_return evidence sourceAt rfl result
      obtain ⟨value,read,eq⟩ := return_source rfl kept step
      cases eq
      obtain ⟨c,loc,val⟩ := image.reads trivial read
      obtain ⟨i,slot,physical⟩ := image.physical loc
      rw [return_compiled compiled] at emitted
      rw [return_adapted emitted slot] at targetAt
      refine ⟨v,c,?_,immediate,val,?_⟩
      · rw [Nat.add_zero, Spec.atTime, sourceAt]
        exact step
      · simpa only [Nat.mul_zero, Nat.add_zero] using
          execute_return (c := c) targetAt physical empty
  | @bind d lit tail count rhs scalar _ ih =>
      obtain ⟨v,out,rest,last,reached,compiledRest,emittedRest,⟨complete⟩,stack,later⟩ :=
        inline_literal_step_frame rhs scalar evidence sourceAt compiled emitted image targetAt
      rw [show n + (count+1) = n + 1 + count by omega,
        show time + 2 * (count+1) = time + 2 + 2 * count by omega]
      exact ih reached result compiledRest emittedRest complete (stack.trans empty) later

private theorem persist_immediate {v : Spec.Value .bits32} (immediate : v.loc? = none)
    (h : Spec.Heap .bits32) :
    Spec.persistAt h.size h v = .ok h ∧ Spec.deepLive h.size h v = true ∧
      ∃ obs, Spec.observe h v = .ok obs := by
  cases v with
  | object o =>
    cases o with
    | heap => contradiction
    | tagged => exact ⟨by simp [Spec.persistAt], by simp [Spec.deepLive], by simp [Spec.observe, Spec.observeAt]⟩
  | _ => exact ⟨by simp [Spec.persistAt], by simp [Spec.deepLive], by simp [Spec.observe, Spec.observeAt]⟩

private theorem finish_nullary {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {v : Spec.Value .bits32} {n : Nat}
    {frames : List (Spec.Frame .bits32)}
    (fresh : input.rt.trace = #[])
    (frame : frames = [.cache entry])
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v,frames,input.rt⟩)
    (immediate : v.loc? = none) :
    ∃ rt, rt.heap = input.rt.heap ∧ rt.world = input.rt.world ∧
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
        (.terminates #[] input.rt.world ⟨rt,v,.owned,input.base⟩) := by
  obtain ⟨persist, whole, obs, seen⟩ := persist_immediate immediate input.rt.heap
  have pop : ∃ rt : Spec.Runtime .bits32, rt.heap = input.rt.heap ∧
      rt.world = input.rt.world ∧ rt.trace = #[] ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+1) = .inr ⟨.ret v,[],rt⟩ := by
    rw [Spec.atTime, reached]
    subst frame
    refine ⟨{ input.rt with globals := (entry,v) :: input.rt.globals },rfl,rfl,fresh,?_⟩
    simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, whole, persist, bind, Except.bind, pure, Except.pure]
  obtain ⟨rt, heap, world, trace, after⟩ := pop
  have done : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.ret v,[],rt⟩ =
      .inl (.terminates #[] input.rt.world obs) := by
    simp [Spec.step, Spec.advance, Spec.ensure, trace, world, heap, whole, seen, bind, Except.bind, pure, Except.pure]
  refine ⟨rt, heap, world, fresh, .terminates #[] input.rt.world obs,
    .finite (n := n+1+1) (by rw [Spec.atTime, after]; exact done),
    n+1, v, .owned, rt, after, done, ?_⟩
  simp [Spec.publicTrace]

/-- Without a scheduled initializer, a non-nullary declaration has the
regular entry convention. -/
theorem regular_of_nonempty_params {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nonempty : decl.params.isEmpty = false) :
    (mod.metaOf entry).initClass = .regular := by
  obtain ⟨checked, noInit⟩ := accepted.start
  have mem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have name : decl.name = entry := by
    simpa [Program.findDecl?] using Array.find?_some found
  have valid := (Spec.checkModule_sound checked).metadata decl mem
  unfold Spec.Module.validDecl at valid
  rw [name] at valid
  cases cls : (mod.metaOf entry).initClass with
  | regular => rfl
  | ioInit =>
      simp only [Id.run, cls, noInit] at valid
      split_ifs at valid
      cases init : (mod.metaOf entry).initializer? with
      | none => simp [init] at valid
      | some f => cases initDecl : mod.program.findDecl? f <;> simp [init, initDecl] at valid
  | initEffect | moduleInit => simp_all [Id.run]
  | simpleGround | closedLazy =>
    simp only [Id.run, cls, noInit, nonempty, Bool.false_and] at valid
    split_ifs at valid

end FirTalos.HostedSteps

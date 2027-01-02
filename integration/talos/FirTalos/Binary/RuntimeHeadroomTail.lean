module

public import FirTalos.Binary.RuntimeHeadroomTransfer
import all FirTalos.Binary.HostedEntryRuns
import all FirTalos.Binary.RuntimeHeadroomTransfer

/-!
# Bounds throughout tail-call elimination and the outer call

The bound must hold for every successful imported call. Transport the store
invariant through the intermediate instructions of the rewritten function,
then include the public call frame. A finite observation must be a return
whose result carries the same cursor.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.TailCallRefinement

open Lean
open Fir.Wasm
open Fir.Compiler
open Fir.Wasm.Emit.TailCall
open FirTalos.Correctness
open FirTalos.GenericTargetMachine

private theorem pair_post_invariant {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {pre post : AdaptedModule} {env : Wasm.HostEnv σ}
    {startPre startPost : StructuredWasmState σ}
    (align : AdaptedTailCallAlignment m res pre post)
    (hPreImports : pre.wasmModule.imports = m.imports.toList.map importDecl)
    (hHostArity : HostAritySound pre.wasmModule env)
    (hRestartAtomic : RestartInstructionsAtomic isAtomic m)
    (P : Wasm.Store σ → Prop)
    (preInvariant : ∀ i s,
      atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env)
        startPre i = .inr s → P s.store) :
    ∀ (fuel n tPre tPost : Nat) (sPre sPost : StructuredWasmState σ),
      fuel = n - tPost →
      atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env)
        startPre tPre = .inr sPre →
      atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
        startPost tPost = .inr sPost →
      SimState m res sPre sPost →
      tPost ≤ n →
      ∀ s,
        atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
          startPost n = .inr s → P s.store := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro n tPre tPost sPre sPost fuelEq preAt postAt sim postLe s postN
    have preNow := preInvariant tPre sPre preAt
    have stepResult := SimState.step (isAtomic := isAtomic) (trace := trace)
      (terminal := terminal) (classifyTrap := classifyTrap)
      align hPreImports hHostArity hRestartAtomic sim
    cases stepResult with
    | sameTerminal b _ postStep =>
      by_cases eq : n = tPost
      · subst n
        have sEq : s = sPost := Sum.inr.inj (postN.symm.trans postAt)
        subst s
        simpa [sim.store_eq] using preNow
      · have gt : tPost < n := by omega
        have stop : atTime
            (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
            startPost (tPost + 1) = .inl b := by
          simp only [atTime_succ, postAt, postStep]
        have impossible := GenericTargetMachine.stopped (k := n) stop (by omega)
        rw [postN] at impossible
        cases impossible
    | bothTrap trapStore _ postStep =>
      by_cases eq : n = tPost
      · subst n
        have sEq : s = sPost := Sum.inr.inj (postN.symm.trans postAt)
        subst s
        simpa [sim.store_eq] using preNow
      · have gt : tPost < n := by omega
        have stop : atTime
            (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
            startPost (tPost + 1) = .inl (classifyTrap tPost trapStore) := by
          simp only [atTime_succ, postAt, postStep]
        have impossible := GenericTargetMachine.stopped (k := n) stop (by omega)
        rw [postN] at impossible
        cases impossible
    | @advance sPre' sPost' preAdvance postAdvance nextSim =>
      obtain ⟨kPre, kPrePos, preAdvance⟩ := preAdvance
      obtain ⟨kPost, kPostPos, postAdvance⟩ := postAdvance
      obtain ⟨preAtEnd, _⟩ := preAdvance startPre tPre preAt
      obtain ⟨postAtEnd, postInter⟩ := postAdvance startPost tPost postAt
      let tPreEnd := tPre + kPre
      let tPostEnd := tPost + kPost
      have preEndOk : P sPre'.store := by
        exact preInvariant tPreEnd sPre' (by simpa [tPreEnd] using preAtEnd)
      have postAtEnd' :
          atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
            startPost tPostEnd = .inr sPost' := by
        simpa [tPostEnd] using postAtEnd
      by_cases atEnd : n = tPostEnd
      · have postAtN :
            atTime (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
              startPost n = .inr sPost' := by rw [atEnd]; exact postAtEnd'
        have sEq : s = sPost' := Sum.inr.inj (postN.symm.trans postAtN)
        subst s
        simpa [nextSim.store_eq] using preEndOk
      · by_cases beforeEnd : n < tPostEnd
        · have jLt : n - tPost < kPost := by omega
          obtain ⟨mid, midAt, midStore⟩ := postInter (n - tPost) jLt
          have indexEq : tPost + (n - tPost) = n := by omega
          rw [indexEq] at midAt
          have sEq : s = mid := Sum.inr.inj (postN.symm.trans midAt)
          subst s
          rcases midStore with startStore | endStore
          · have startOk : P sPost.store := by simpa [sim.store_eq] using preNow
            rw [startStore]
            exact startOk
          · have endOk : P sPost'.store := by simpa [nextSim.store_eq] using preEndOk
            rw [endStore]
            exact endOk
        · have afterEnd : tPostEnd < n := by omega
          have fuelEnd : n - tPostEnd < fuel := by omega
          exact ih (n - tPostEnd) fuelEnd n tPreEnd tPostEnd sPre' sPost'
            (by rfl) (by simpa [tPreEnd] using preAtEnd) postAtEnd'
            nextSim (by omega) s postN

/-- Every reachable post-tail-call state has a store equal to a reachable
pre-tail-call store. Thus arbitrary store predicates that hold throughout
pre execution also hold throughout post execution, including silent setup
and intermediate simulated steps. -/
theorem tailCall_storeInvariant_of_layout {σ E R : Type}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {spell : Name → String} {pre post : AdaptedModule}
    (hElim : eliminateDirectSelfCalls m true = .ok res)
    (hPre : AdaptedLayout m spell pre)
    (hPost : AdaptedLayout res.module spell post)
    {fnIdx : Nat} {f : Fir.Wasm.Function} {fPre fPost : Wasm.Function}
    (hFnAt : m.functions[fnIdx]? = some f)
    (hPreAt : pre.wasmModule.funcs[fnIdx]? = some fPre)
    (hPostAt : post.wasmModule.funcs[fnIdx]? = some fPost)
    (env : Wasm.HostEnv σ)
    (hHostArity : HostAritySound pre.wasmModule env)
    (isAtomic : Wasm.Instruction → Bool)
    (hRestartAtomic : RestartInstructionsAtomic isAtomic m)
    (traceObs : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (store : Wasm.Store σ) (args : List Wasm.Value)
    (hArgsLen : args.length = f.params.size)
    (P : Wasm.Store σ → Prop) :
    let stepPre := targetStepWithTerminal isAtomic traceObs terminal classifyTrap pre.wasmModule env
    let stepPost := targetStepWithTerminal isAtomic traceObs terminal classifyTrap post.wasmModule env
    let startPre : StructuredWasmState σ := ⟨store, .running (fPre.toLocals args) fPre.body, []⟩
    let startPost : StructuredWasmState σ := ⟨store, .running (fPost.toLocals args) fPost.body, []⟩
    (∀ i s, atTime stepPre startPre i = .inr s → P s.store) →
    ∀ i s, atTime stepPost startPost i = .inr s → P s.store := by
  have align := adapt_eliminateDirectSelfCalls_of_layout hElim hPre hPost
  have hPreImports : pre.wasmModule.imports = m.imports.toList.map importDecl := by
    obtain ⟨_, _, hMod, _⟩ := hPre
    rw [hMod]
    rfl
  obtain ⟨kPost, midPost, hEnterPost, hInitSim⟩ :=
    enter_function_sim (isAtomic := isAtomic) (trace := traceObs) (terminal := terminal)
      (classifyTrap := classifyTrap) (env := env) align hFnAt hPreAt hPostAt store args hArgsLen
      CallStackRel.nil
  intro stepPre stepPost startPre startPost preInvariant i s postAt
  have postStart : atTime stepPost startPost 0 = .inr startPost := rfl
  obtain ⟨postMidAt, postPrefix⟩ := hEnterPost.atTime_eq postStart
  by_cases iLe : i ≤ kPost
  · obtain ⟨mid, midAt, midStore⟩ := postPrefix i iLe
    have indexEq : 0 + i = i := by omega
    rw [indexEq] at midAt
    have sEq : s = mid := Sum.inr.inj (postAt.symm.trans midAt)
    subst s
    have preStart : atTime stepPre startPre 0 = .inr startPre := rfl
    have preStartOk := preInvariant 0 startPre preStart
    have startStoreEq : store = midPost.store := by
      simpa [startPre] using hInitSim.store_eq
    have preStoreOk : P store := by simpa [startPre] using preStartOk
    have midOk : P midPost.store := by simpa [startStoreEq] using preStoreOk
    rw [midStore]
    simpa [hEnterPost.store_eq] using midOk
  · have kLe : kPost ≤ i := by omega
    exact pair_post_invariant align hPreImports hHostArity hRestartAtomic P preInvariant
      (i - kPost) i 0 kPost startPre midPost (by omega)
      (by simp) (by simpa using postMidAt) hInitSim kLe s postAt

end FirTalos.TailCallRefinement

namespace FirTalos.Linking.Headroom

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.GenericTargetMachine FirTalos.Correctness
open FirTalos.TailCallRefinement
open Fir.Wasm.Emit.TailCall

open private clean_run from FirTalos.Binary.RuntimeHeadroomTransfer

private theorem finite_output_bounded {cache : CacheProjection} {tgt : TargetOracle}
    {preModule postModule : Wasm.Module} {env : Wasm.HostEnv Host}
    {preStart postStart : StructuredWasmState Host}
    {k : Nat} {postOutcome : HostedOutcome}
    (preBound : ∀ i, Bounded
      (atTime (returnMachine cache (hostedServices.trap tgt) preModule env) preStart i))
    (postAt : atTime (returnMachine cache (hostedServices.trap tgt) postModule env)
      postStart k = .inl postOutcome)
    (matched : ∃ preOutcome,
      TraceRuns (returnMachine cache (hostedServices.trap tgt) preModule env)
        hostedTrace hostedWorld preStart preOutcome ∧
      BehaviorMatch (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
        postOutcome preOutcome) :
    Bounded (.inl postOutcome) := by
  obtain ⟨c, run, eq⟩ := matched
  obtain ⟨safe, ordinary⟩ := clean_run preBound run
  rcases eq with rfl | ⟨_, j, store, _, trap⟩
  · cases run with
    | @finite i _ at_ =>
      have h := preBound i
      rw [at_] at h
      exact h
    | @infinite states _ path out =>
      induction k with
      | zero => cases postAt
      | succ k ih =>
        rw [atTime_succ] at postAt
        cases prev : atTime (returnMachine cache (hostedServices.trap tgt) postModule env) postStart k with
        | inl c => rw [prev] at postAt; cases postAt; exact ih prev
        | inr s =>
          rw [prev] at postAt
          change returnMachine cache (hostedServices.trap tgt) postModule env k s = _ at postAt
          rw [← hostedIdeal_step_eq] at postAt
          rcases Ideal.step_end postAt safe with ⟨vs, _, ret⟩ | ⟨_, _, _, st, _, _, _, _, trap⟩
          · change _ = readReturn cache s.store vs at ret
            rw [ret] at out
            unfold readReturn at out
            repeat' split at out
            all_goals cases out
          · exact (ordinary k st trap).elim
  · exact (ordinary j store trap).elim

/-- Preserve a strict heap cursor bound across direct self-tail-call
elimination. The return machine uses its actual hosted trap classifier. -/
theorem tail_bounded
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {spell : Name → String} {pre post : AdaptedModule}
    (hElim : eliminateDirectSelfCalls m true = .ok res)
    (hPre : AdaptedLayout m spell pre)
    (hPost : AdaptedLayout res.module spell post)
    {fnIdx : Nat} {f : Fir.Wasm.Function} {fPre fPost : Wasm.Function}
    (hFnAt : m.functions[fnIdx]? = some f)
    (hPreAt : pre.wasmModule.funcs[fnIdx]? = some fPre)
    (hPostAt : post.wasmModule.funcs[fnIdx]? = some fPost)
    (env : Wasm.HostEnv Host)
    (hHostArity : HostAritySound pre.wasmModule env)
    (cache : CacheProjection) (tgt : TargetOracle)
    (store : Wasm.Store Host) (init : TargetInit)
    (argsLen : (init.args.toList.map fun c => physicalOfLane c.toLaneValue).length = f.params.size)
    (preBound : ∀ k, Bounded (GenericTargetMachine.atTime
      (returnMachine cache (hostedServices.trap tgt) pre.wasmModule env)
      (entryFrame store fPre init) k)) :
    ∀ k, Bounded (GenericTargetMachine.atTime
      (returnMachine cache (hostedServices.trap tgt) post.wasmModule env)
      (entryFrame store fPost init) k) := by
  let args := init.args.toList.map fun c => physicalOfLane c.toLaneValue
  have tailMatch := tailCall_traceRuns_match_of_layout
    (hElim := hElim) (hPre := hPre) (hPost := hPost)
    (hFnAt := hFnAt) (hPreAt := hPreAt) (hPostAt := hPostAt)
    env hHostArity hostedAtomic (hostedRestartAtomic m)
    (fun s => s.host.runtime.trace) (fun s => s.host.runtime.world)
    (readReturn cache) (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
    store args argsLen
  have preInvariant :
      ∀ i s, GenericTargetMachine.atTime
        (returnMachine cache (hostedServices.trap tgt) pre.wasmModule env)
        (entryFrame store fPre init) i = .inr s →
        s.store.host.runtime.heap.heapCursor < wordModulus := by
    intro i s atState
    simpa [Bounded, atState] using preBound i
  have postInvariant := tailCall_storeInvariant_of_layout
    (hElim := hElim) (hPre := hPre) (hPost := hPost)
    (hFnAt := hFnAt) (hPreAt := hPreAt) (hPostAt := hPostAt)
    env hHostArity hostedAtomic (hostedRestartAtomic m)
    (fun s => s.host.runtime.trace)
    (readReturn cache) (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
    store args argsLen (fun s => s.host.runtime.heap.heapCursor < wordModulus)
    preInvariant
  intro k
  cases atResult : GenericTargetMachine.atTime
      (returnMachine cache (hostedServices.trap tgt) post.wasmModule env)
      (entryFrame store fPost init) k with
  | inr s =>
      change s.store.host.runtime.heap.heapCursor < wordModulus
      exact postInvariant k s atResult
  | inl outcome =>
      have postRun : TraceRuns
          (targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
            (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt)) post.wasmModule env)
          hostedTrace hostedWorld (entryFrame store fPost init) outcome := by
        exact TraceRuns.finite atResult
      obtain ⟨preOutcome, preRun, matched⟩ := tailMatch.1 outcome postRun
      exact finite_output_bounded (preModule := pre.wasmModule) (postModule := post.wasmModule)
        (preStart := entryFrame store fPre init) (postStart := entryFrame store fPost init)
        preBound atResult ⟨preOutcome, preRun, matched⟩

end FirTalos.Linking.Headroom

namespace FirTalos.Linking.Headroom

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.HostedSteps
open FirTalos.Concrete FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Correctness
open FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel

variable {tgt : TargetOracle} {cache : CacheProjection}
  {init : TargetInit} {k : Nat} {f : Wasm.Function} {a : Wasm.Store Host}

open private underCall underCall_store time_under from FirTalos.Binary.HostedEntryRuns

/-- Include the outer call and its return sequence in the bound. No trap
policy is needed on the real run, since its only finite outcome is a return. -/
theorem hostedCall_bounded {reuse : FirTalos.Concrete.Hosting}
    {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : resolveHostsIn reuse hosted.symbolic = .ok hosts)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (grow : Growing hosted.adapted.wasmModule hosts.env)
    (body : ∀ i, Bounded (atTime
      (returnMachine cache (hostedServices.trap tgt) hosted.adapted.wasmModule hosts.env)
      (entryFrame a f init) i)) :
    ∀ i, Bounded (atTime
      (returnMachine cache (hostedServices.trap tgt) hosted.adapted.wasmModule hosts.env)
      (hostedCall k a init) i) := by
  let m := hosted.adapted.wasmModule
  let env := hosts.env
  intro i
  cases i with
  | zero =>
    simpa [Bounded, entryFrame, hostedCall] using body 0
  | succ i =>
    cases sourceAt : atTime (returnMachine cache (hostedServices.trap tgt) m env)
        (entryFrame a f init) i with
    | inr s =>
      have sourceBound := body i
      rw [sourceAt] at sourceBound
      have shifted := time_under (cache := cache) (fallback := hostedServices.trap tgt)
        (m := m) (env := env) (init := init) (k := k) (a := a) (f := f)
        localFn row args sourceAt
      rw [shifted]
      change (underCall f.results.length init s).store.host.runtime.heap.heapCursor < wordModulus
      rw [underCall_store]
      exact sourceBound
    | inl c =>
      have sourceBound := body i
      rw [sourceAt] at sourceBound
      cases c with
      | terminates tr w result =>
        have resultBound : result.final.mem.heapCursor < wordModulus := sourceBound
        have bodyRun : TraceRuns
            (returnMachine cache (hostedServices.trap tgt) m env) hostedTrace hostedWorld
            (entryFrame a f init) (.terminates tr w result) :=
          .finite sourceAt
        have unused : ∀ n st,
            .terminates tr w result ≠ hostedServices.trap tgt n st := by
          intro n st
          exact (hostedServices.failed tgt n st tr w result).symm
        have bodyRunWrong := run_without_fallback
          (fallback' := fun _ st => .goesWrong st.host.runtime.trace) bodyRun unused
        have callRunWrong := hostedCall_runs_adapted (hosted := hosted) (cache := cache)
          (fallback := fun _ st => .goesWrong st.host.runtime.trace)
          (init := init) (k := k) (f := f) (a := a)
          resolved localFn row args unsafeTrapFallback_goesWrong bodyRunWrong (by trivial)
        have callRun := run_without_fallback
          (fallback := fun _ st => .goesWrong st.host.runtime.trace)
          (fallback' := hostedServices.trap tgt) callRunWrong (by
            intro n st eq
            cases eq)
        have stopExists : ∃ n, atTime
            (returnMachine cache (hostedServices.trap tgt) m env) (hostedCall k a init) n =
            .inl (.terminates tr w result) := by
          cases callRun with
          | finite stop => exact ⟨_, stop⟩
          | @infinite states _ path outcome => cases outcome
        obtain ⟨stopIndex, stop⟩ := stopExists
        have stopBound : Bounded (GenericTargetMachine.atTime
            (returnMachine cache (hostedServices.trap tgt) m env) (hostedCall k a init) stopIndex) := by
          rw [stop]
          exact resultBound
        rcases le_total (i+1) stopIndex with earlier | later
        · exact bounded_earlier (m := m) (env := env) (cache := cache) (tgt := tgt)
            grow earlier stopBound
        · have endAt := GenericTargetMachine.stopped stop later
          rw [endAt]
          exact resultBound
      | definedFail trace world failure => cases sourceBound
      | silentDiverges trace world => cases sourceBound
      | reacts events => cases sourceBound
      | goesWrong trace => cases sourceBound
      | exhausted trace world witness => cases sourceBound

end FirTalos.Linking.Headroom

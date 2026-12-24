import FirTalos.HostedClosureDispatchSite

/-!
# Excess arguments at an indirect call

The source saves the excess arguments in a new application frame. The
production dispatcher only generates candidates that can consume the
whole argument list. Following every actual miss leads to the final
unreachable instruction, with the original heap and event trace.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {source : Fir.Wasm.Module} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {d : LCNF.LetDecl .impure} {x : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
  {policy : Spec.ExclusivityPolicy .bits32} {pending next : Spec.State .bits32}
  {seed m : AddrMap} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}
  {site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before}
  {kinds : Array AbiKind}

variable {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {start : StructuredWasmState Host} {time : Nat} {spell : Name → String}

open private matcher_eq from FirTalos.HostedClosureSelection
open private closureCandidate_miss_atTime from FirTalos.HostedClosureDispatch

private theorem mapped_length (xs : List Spec.Arg) (ys : List (Spec.Value .bits32))
    (h : xs.mapM sc.arg = .ok ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    simp [pure, Except.pure] at h
    subst ys
    rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_,_,h⟩ := Spec.bind_ok h
    obtain ⟨vs,ok,e⟩ := Spec.bind_ok h
    cases e
    simp only [List.length_cons, ih vs ok]

private theorem argumentCount (s : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before) : s.argKinds.size = s.args.size := by
  rw [(compileArgs_shape s.compiled).2]
  have h := s.mapped
  rw [Array.mapM_eq_mapM_toList] at h
  cases ok : raw.toList.mapM sc.arg with
  | error => simp [ok] at h
  | ok vs =>
    simp only [ok, Functor.map, Except.map, Except.ok.injEq] at h
    simpa [← h] using mapped_length _ _ ok

/-- Exact source successor, including the additional application frame. -/
theorem ClosureTransfer.excess (t : ClosureTransfer site mod next)
    (more : t.arity < t.fixed.size + site.args.size) :
    let all := t.fixed ++ site.args
    next = {pending with
      control := .call t.f (all.extract 0 t.arity),
      frames := .apply (all.extract t.arity all.size) :: pending.frames, rt.heap := t.heap} := by
  have lt : t.arity < (t.fixed ++ site.args).size := by simpa using more
  simpa only [ite_eq_right (Nat.not_lt_of_ge lt.le),ite_eq_left lt] using t.outcome

/-- Even duplicate names or other arities cannot yield a matching row. -/
theorem ClosureTransfer.noExcessRow (t : ClosureTransfer site mod next)
    (more : t.arity < t.fixed.size + site.args.size) (b : ClosureBranch) (mem : b ∈ site.branches) :
    b.1 ≠ [.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))] := by
  intro same
  obtain ⟨q,_,inRows⟩ := List.mem_flatMap.mp mem
  unfold compileClosureCandidatesForTarget at inRows
  split at inRows <;> try contradiction
  rename_i ks h
  split at inRows <;> try contradiction
  obtain ⟨n,_,ok⟩ := List.mem_filterMap.mp inRows
  have key := (matcher_eq ok).symm.trans same
  simp only [List.cons.injEq,Fir.Wasm.Instruction.call.injEq,CallTarget.runtime.injEq,
    RuntimeOp.closureMatches.injEq,true_and,and_true] at key
  obtain ⟨_,ar,fix⟩ := key
  have size := argumentCount site
  have big : n + site.argKinds.size > ks.size := by omega
  simp [compileClosureCandidateAt,big] at ok

private theorem allMiss
    {initial : Wasm.Store Host} {index : Nat} {address : Word32} {ls : Wasm.Locals}
    (rows : List (ClosureCandidateCase source fn labels target.wasmModule hosts.spec
      initial x index address))
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (pointer : ls.get index = some (.i32 (UInt32.ofNat address.value)))
    (miss : ∀ row ∈ rows, row.matched = 0)
    (same : ∀ row ∈ rows, row.nextStore = initial)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨initial, .running {ls with values := stack}
        (resolvedClosureCandidateChain rows ++ outer), frames⟩) :
    ∃ suffix savedFrames, atTime (returnMachine cache trap target.wasmModule hosts.env)
      start (time + 3 * rows.length) = .inr ⟨initial,
        .running {ls with values := stack} (.unreachable :: suffix),savedFrames⟩ := by
  induction rows generalizing time frames outer with
  | nil => exact ⟨outer,frames,by simpa [resolvedClosureCandidateChain] using reached⟩
  | cons row rows ih =>
    have prefixRun := closureCandidate_miss_atTime
      (locals := ls) (tail := stack) (rest := outer) (frames := frames)
      (thenBody := row.targetBody) (elseBody := resolvedClosureCandidateChain rows)
      (origin := start) (time := time)
      adapted resolved hostedAtomic (fun s => s.host.runtime.trace)
      (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
      row rfl pointer (miss _ (by simp)) (same _ (by simp))
      (by simpa [resolvedClosureCandidateChain,returnMachine] using reached)
    rw [List.length_cons, show time + 3 * (rows.length + 1) = time + 3 + 3 * rows.length by omega]
    exact ih (outer := []) (frames := .label 0 stack outer :: frames)
      (fun r h => miss _ (by simp [h])) (fun r h => same _ (by simp [h]))
      (by simpa only [List.append_nil] using prefixRun)

/-- The emitted code traps before entering the callee. The source instead
enters the callee with a pending application. This precludes a hosted
advance to that callee under the current lowering. -/
theorem ClosureTransfer.excess_traps (t : ClosureTransfer site mod next)
    (more : t.arity < t.fixed.size + site.args.size)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (dispatchEq : before.store.host.closureDispatch = table.dispatch)
    (descriptors : before.store.host.closureDescriptors = table.descriptors)
    (clean : before.store.host.failure? = none)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr before) :
    next.frames.length = pending.frames.length + 1 ∧
    let stop := time + 3 * site.branches.length
    atTime (returnMachine cache trap target.wasmModule hosts.env) start (stop + 1) =
      .inl (trap stop before.store) := by
  refine ⟨by rw [t.excess more]; rfl, ?_⟩
  obtain ⟨rows,layout⟩ := site.staticRows adapted resolved
  have mismatch : ∀ row ∈ rows,
      (t.f == row.function && t.arity == row.arity && t.fixed.size == row.fixed) = false := by
    intro row mem
    by_contra! neq
    have key := Bool.eq_true_of_not_eq_false neq
    simp only [Bool.and_eq_true,beq_iff_eq] at key
    obtain ⟨⟨f,a⟩,k⟩ := key
    exact t.noExcessRow more row.source (layout ▸ List.mem_map_of_mem mem)
      (by rw [row.sourceMatcher,f,a,k])
  have clear : clearFailure before.store = before.store := by
    unfold clearFailure
    rw [← clean]
  let cs := instantiateClosureCandidates (closureIndex := site.index) rows
    dispatchEq descriptors clear rfl t.decoded t.taken
  have compiled := instructions_compileClosureCandidateChain
    (labels := labels) (candidates := cs) site.located
  have same : cs.map (·.source) = rows.map (·.source) := by simp [cs]
  rw [same,← layout] at compiled
  have eq : site.chain = resolvedClosureCandidateChain cs :=
    Except.ok.inj (site.adaptedBranches.symm.trans compiled)
  have miss := instantiateClosureCandidates_miss (closureIndex := site.index)
    rows dispatchEq descriptors clear rfl t.decoded t.taken mismatch
  have frame := instantiateClosureCandidates_frame (closureIndex := site.index)
    rows dispatchEq descriptors clear rfl t.decoded t.taken mismatch
  have atChain := site.atChain reached
  have aligned : {site.ls with values := stack} = site.ls :=
    congrArg (fun vs => {site.ls with values := vs}) site.stackEq.symm
  obtain ⟨suffix,fs,endAt⟩ := allMiss (ls := site.ls) (stack := stack) (frames := frames)
    (outer := .localGet site.dest :: .localSet site.dest :: (site.last ++ outer))
    (time := time) (start := start) (cache := cache) (trap := trap)
    cs adapted resolved site.physical miss frame (by rw [aligned,← eq]; exact atChain)
  have count : cs.length = site.branches.length := by
    simpa only [List.length_map] using congrArg List.length (same.trans layout.symm)
  rw [count] at endAt
  dsimp only
  rw [atTime_succ,endAt]
  simp [returnMachine,targetStepWithTerminal,hostedAtomic,Wasm.execOne.eq_def,classifyHeapTrap,clean]


/-- The extra frame alone separates this case from the supported cases.
No extra assumptions on candidate enumeration or uniqueness are needed. -/
theorem CodeImage.excessClosureTrap
    {roots : Spec.Roots}
    (current : CodeImage mod table seed ctx source fn labels stack outer frames view event
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (rhs : d.value = .fvar x raw) (nonempty : raw.isEmpty = false)
    (wf : Spec.HeapWF mod rt roots)
    (suspend : Spec.step mod policy oracle ⟨.code sc (.let d tail),saved,rt⟩ = .inr pending)
    (step : Spec.step mod policy oracle pending = .inr next)
    (pushed : pending.frames.length < next.frames.length)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (dispatchEq : before.store.host.closureDispatch = table.dispatch)
    (descriptors : before.store.host.closureDescriptors = table.descriptors)
    (clean : before.store.host.failure? = none)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr before) :
    ∃ f args extra stop, next.control = .call f args ∧
      next.frames = .apply extra :: pending.frames ∧ extra.size > 0 ∧ time ≤ stop ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (stop + 1) =
        .inl (trap stop before.store) := by
  obtain ⟨s⟩ := current.closureSite rhs nonempty suspend step
  obtain ⟨t⟩ := s.consume wf step
  have more : t.arity < t.fixed.size + s.args.size := by
    rw [t.outcome] at pushed
    simp only [Array.size_append] at pushed
    split at pushed
    · exact absurd pushed (Nat.lt_irrefl _)
    · dsimp only at pushed
      split at pushed
      · assumption
      · exact absurd pushed (Nat.lt_irrefl _)
  have hit := (t.excess_traps more adapted resolved dispatchEq descriptors clean reached).2
  rw [t.excess more]
  refine ⟨_,_,_,_,rfl,rfl,?_,Nat.le_add_right _ _,hit⟩
  simp only [Array.size_extract,Array.size_append,Nat.min_self]
  omega

end FirTalos.HostedSteps

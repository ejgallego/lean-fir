import FirTalos.HostedModel

/-!
# Mixed straight-line execution without allocation

Field reads and reference-count tests run the concrete runtime imports.
Persistent reference-count operations consume no target instructions.
Neither operation needs spare space at the allocation cursor.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private follow_interval from FirTalos.HostedReturn
open private split_program Elided.lower Elided.source_step from FirTalos.HostedContinuation
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  from Fir.Wasm.Emit.TailCall

variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
  {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {src : Fir.Wasm.Module}
  {d : LCNF.LetDecl .impure} {tail body : Spec.Code}
  {code : List Fir.Wasm.Instruction} {n count : Nat} {spell : Name → String}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome} {time : Nat}
  {store : Wasm.Store Host} {initial : StructuredWasmState Host}
  {ls : Wasm.Locals} {program outer : Wasm.Program} {am : AddrMap}
  {tables : ClosureTables} {ty : ScalarType}

/-- Reads whose destination is represented by one local. -/
inductive ReadBinding (d : LCNF.LetDecl .impure) : Prop where
  | object (i x) (rhs : d.value = .oproj i x)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
  | usize (i x) (rhs : d.value = .uproj i x)
  | scalar (i off x) (rhs : d.value = .sproj i off x)
      (kind : ∃ t, ImpureType.ofExpr? d.type = some (.scalar t))
  | unbox (x) (rhs : d.value = .unbox x)
      (kind : ∃ t, ImpureType.ofExpr? d.type = some (.scalar t))
  | shared (x) (rhs : d.value = .isShared x)

/-- Runtime operations emitted by a read binding. -/
inductive ReadOp : RuntimeOp → Prop where
  | object (i k) : ReadOp (.objectProj i k)
  | usize (i) : ReadOp (.usizeProj i)
  | scalar (i off k) : ReadOp (.scalarProj i off k)
  | unbox (k) : ReadOp (.unbox k)
  | shared : ReadOp .isShared

theorem ReadBinding.lower (read : ReadBinding d)
    (compiled : compileLetValue ctx d = .ok code) :
    ∃ x op, ReadOp op ∧ code = [.localGet x, .call (.runtime op)] := by
  cases read with
  | object i x rhs _ =>
    obtain ⟨k, eq⟩ := projection_compiled rhs compiled
    exact ⟨x, _, .object _ _, eq⟩
  | usize i x rhs => exact ⟨x, _, .usize _, usize_compiled rhs compiled⟩
  | scalar i off x rhs kind =>
    obtain ⟨t, eq⟩ := kind
    exact ⟨x, _, .scalar _ _ _, scalar_compiled rhs eq compiled⟩
  | unbox x rhs kind =>
    obtain ⟨t, eq⟩ := kind
    exact ⟨x, _, .unbox _, unbox_compiled rhs eq compiled⟩
  | shared x rhs => exact ⟨x, _, .shared, shared_compiled rhs compiled⟩

private theorem ReadBinding.run
    (read : ReadBinding d)
    (ctrl : st.control = .code sc (.let d tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions src fn [] (code ++ [.localSet d.fvarId]) = .ok program)
    (heap : HeapRel tables st.rt.heap store.host.runtime.heap am)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts)
    (ready : clearFailure store = store)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v out, next = {st with control := .code (Spec.boundScope sc d.fvarId v) tail} ∧
      Nonempty (LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 3) =
        .inr ⟨store,.running out outer,[]⟩ := by
  have imported : ImportedCallObservationLaw target.wasmModule hosts.env :=
    resolvedImportedCallObservationLaw adapted resolved
      (FirTalos.HostedRuntimeLaws.resolvedHostReturnLaw resolved)
  let finish := readReturn cache
  have law := targetTraceStepLaw (terminal := finish)
    (classifyTrap := classifyHeapTrap (viewEvents id) trap) imported
  suffices advances : ∃ advance : SegmentAdvance (target := localMachine finish trap imported)
      (ReadAfter st sc d.fvarId tail am (fun _ => True) fn store ls outer [])
      next time ⟨store, .running ls (program ++ outer), []⟩,
        advance.segment.last = time + 3 by
    obtain ⟨a, length⟩ := advances
    have last := follow_interval (st := st) (RankedAdvance.ofSegment a) targetAt
    obtain ⟨v, out, state, pc, frames, stack, memory, ⟨updated⟩⟩ := a.relatedAtEnd
    refine ⟨v, out, state, ⟨{ updated with reads := fun _ ok => updated.reads (.inr trivial) ok }⟩,
      stack, ?_⟩
    rw [← length]
    refine last.trans (congrArg Sum.inr ?_)
    have rebuild (s : StructuredWasmState Host) (mem : s.store = store)
        (running : s.control = .running out outer) (empty : s.frames = []) :
        s = ⟨store, .running out outer, []⟩ := by
      rw [← mem, ← running, ← empty]
    exact rebuild _ (memory.trans ready) pc frames
  have load : ∀ i, hostedAtomic (.localGet i) = true := fun _ => rfl
  have save : ∀ i, hostedAtomic (.localSet i) = true := fun _ => rfl
  have const : ∀ i, hostedAtomic (.const i) = true := fun _ => rfl
  cases read with
  | object i x rhs kept =>
    exact object_projection_segment rhs kept ctrl step compiled emitted trivial heap image
      adapted resolved const load save law outer [] time
  | usize i x rhs =>
    exact usize_projection_segment rhs ctrl step compiled emitted trivial heap image
      adapted resolved const load save law outer [] time
  | scalar i off x rhs _ =>
    exact scalar_projection_segment rhs ctrl step compiled emitted trivial heap image
      adapted resolved const load save law outer [] time
  | unbox x rhs _ =>
    exact unbox_segment rhs ctrl step compiled emitted trivial heap image
      adapted resolved const load save law outer [] time
  | shared x rhs =>
    exact isShared_segment rhs ctrl step compiled emitted trivial heap image
      adapted resolved const load save law outer [] time


open private literal_compiled from Fir.Compiler.HeapLiterals
open private return_compiled from FirTalos.HostedReturn

/-- Straight-line code over existing objects. The indices count the
non-returning source instructions and the corresponding target steps. -/
inductive ReadBody : Spec.Code → Nat → Nat → Prop where
  | done (x) : ReadBody (.return x) 0 0
  | literal {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {tail : Spec.Code} {n k : Nat}
      (value : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p)
      (rest : ReadBody tail n k) : ReadBody (.let d tail) (n+1) (2+k)
  | read {d : LCNF.LetDecl .impure} {tail : Spec.Code} {n k : Nat}
      (kind : ReadBinding d) (rest : ReadBody tail n k) :
      ReadBody (.let d tail) (n+1) (3+k)
  | persistent {code tail : Spec.Code} {n k : Nat} (skip : Elided code tail)
      (rest : ReadBody tail n k) : ReadBody code (n+1) k

variable {cost : Nat}

theorem ReadBody.unchanged (chain : ReadBody body count cost)
    (compiled : compileCode ctx body = .ok fn.body) :
    (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn := by
  have absent {code : List Fir.Wasm.Instruction}
      (ok : compileCode ctx body = .ok code) :
      containsDirectSelfTailCall fn code = false := by
    clear compiled
    induction chain generalizing code with
    | done x => rw [return_compiled ok]; rfl
    | @literal d lit _ _ _ rhs scalar _ ih =>
      obtain ⟨value,rest,head,last,rfl⟩ := compileCode_let_inv ok
      obtain ⟨k,_,_,rfl⟩ := literal_compiled rhs head
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ => exact ih (code := rest) last
    | read kind _ ih =>
      obtain ⟨value,rest,head,last,rfl⟩ := compileCode_let_inv ok
      obtain ⟨_,_,_,rfl⟩ := kind.lower head
      exact ih (code := rest) last
    | persistent skip _ ih =>
      rw [Elided.lower skip] at ok
      exact ih ok
  simp only [Fir.Wasm.Emit.TailCall.rewriteFunction, absent compiled, Bool.not_false, ↓reduceIte]

/-- A persistent decrement can fail only its count check. Safety of the
admitted entry rules out that failure even when the target elides the step. -/
private theorem skip_progress (skip : Elided body tail)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body,[],input.rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n+1) = .inr ⟨.code sc tail,[],input.rt⟩ := by
  rw [Spec.atTime, sourceAt]
  cases skip with
  | inc => rfl
  | dec x k check fields =>
    by_cases one : k = 1
    · subst k; rfl
    · have wrong : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code sc (.dec x k check true fields tail),[],input.rt⟩ =
          .inl (.goesWrong input.rt.trace) := by
        simp [Spec.step, Spec.advance, Spec.runCode, Spec.ensure, one, bind, Except.bind]
      cases evidence.preserved.guard _ _ sourceAt _ wrong

/-- Only source-level field and boxing checks are assumed. No emitted
instructions, target steps or information about addresses occur here. -/
def ReadsDefined (mod : Spec.Module) (entry : Name) (oracle : Spec.ExternalOracle .bits32)
    (input : SourceInput) : Prop :=
  ∀ n sc d tail, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
    (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail),[],input.rt⟩ →
    ReadBinding d → ∃ next, Spec.evalLet mod (Spec.stickyRcPolicy .bits32)
      ⟨.code sc (.let d tail),[],input.rt⟩ sc d tail = .ok next

/-- Each successful projection or RC test has three real target steps.
Inline constants take two. Persistent RC operations reuse the target state. -/
theorem ReadBody.run
    (chain : ReadBody body count cost)
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (reads : ReadsDefined mod entry oracle input)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc body,[],input.rt⟩)
    (result : sc.result = some (.scalar ty))
    (compiled : compileCode ctx body = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (empty : ls.values = [])
    (heap : HeapRel tables input.rt.heap store.host.runtime.heap am)
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts)
    (ready : clearFailure store = store)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v c, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + count + 1) =
          .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + cost + 4) =
        .inl (.terminates store.host.runtime.trace store.host.runtime.world
          ⟨⟨store.host.runtime.heap,cache store⟩,c⟩) := by
  induction chain generalizing n time sc ls code program with
  | done x =>
    exact (ScalarBody.done x).run evidence sourceAt result compiled emitted image empty targetAt
  | @literal d lit tail count cost rhs scalar _ ih =>
    obtain ⟨v,out,rest,last,reached,compiledRest,emittedRest,⟨complete⟩,stack,later⟩ :=
      inline_literal_step rhs scalar evidence sourceAt compiled emitted image targetAt
    rw [show n + (count+1) = n + 1 + count by omega, ← Nat.add_assoc time 2 cost]
    exact ih reached result compiledRest emittedRest complete (stack.trans empty) later
  | @persistent body tail count cost skip _ ih =>
    rw [Elided.lower skip] at compiled
    rw [show n + (count+1) = n + 1 + count by omega]
    exact ih (skip_progress skip evidence sourceAt) result compiled emitted image empty targetAt
  | @read d tail count cost kind _ ih =>
    obtain ⟨next, eval⟩ := reads _ _ _ _ sourceAt kind
    have step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code sc (.let d tail),[],input.rt⟩ = .inr next := by
      simp [Spec.step, Spec.advance, Spec.runCode, eval, bind, Except.bind, pure, Except.pure]
    obtain ⟨value,rest,head,compiledRest,rfl⟩ := compileCode_let_inv compiled
    obtain ⟨first,last,part,emittedRest,rfl⟩ := split_program emitted
    rw [List.append_assoc] at targetAt
    obtain ⟨v, out, rfl, ⟨complete⟩, stack, later⟩ :=
      kind.run rfl step head part heap image adapted resolved ready targetAt
    have reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+1) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail,[],input.rt⟩ := by
      rw [Spec.atTime, sourceAt]
      exact step
    rw [show n + (count+1) = n + 1 + count by omega, ← Nat.add_assoc time 3 cost]
    exact ih reached result compiledRest emittedRest
      complete (stack.trans empty) later


open Fir.Compiler.Primitives

variable {entries : Array Name} {decl : Spec.Decl} {init : TargetInit}

/-- On a regular exported row, the cache and tail-call passes leave the
actual read-only body unchanged, even when they rewrite other functions. -/
theorem ReadBody.lowered (chain : ReadBody body count cost)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular) (isCode : decl.value = .code body) :
    lowerDecl mod.program (cachedDeclarationNames mod.program) decl =
      .ok (some art.exportSymbol.symbolicFunction) := by
  obtain ⟨_,d,raw,lookup,lowered,row⟩ :=
    hostedCompiled_origin art (accepted_start accepted).1
  rw [found] at lookup
  cases lookup
  have checked := (accepted_start accepted).1
  have unique := checkedModule_declarationParams_nodup checked found
  obtain ⟨_,compiled⟩ := regular_lower unique isCode lowered
  have free := CacheArity.regular_not_cached mod entry checked found regular
  rw [row free, chain.unchanged compiled]
  exact lowered

/-- A successful call uses the imported projection helpers but makes no
external observations. It returns the caller's exact memory, globals and
address list, even at a full allocation cursor. -/
theorem ReadBody.behavior
    (chain : ReadBody body count cost)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar ty))
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (services : HostServices) (tgt : TargetOracle)
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle (HeapRel tables)
      HostedAbiMatches art.abi input)
    (reads : ReadsDefined mod entry oracle input)
    (start : RelatedStart (HeapRel tables) art input init) :
    ∃ v c am, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (2 + count + 1) = .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs ∧
      ∀ out, (hostedModel services).Behaves tgt art.artifact art.exportSymbol init out ↔
        out = .terminates #[] input.rt.world ⟨⟨init.state,c⟩,init.hostAddrs⟩ := by
  obtain ⟨_,_,f,selected,translated⟩ := compiled_function art
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted legal.args legal.owned admissible
  obtain ⟨world,am,related,args⟩ := start
  obtain ⟨d,lookup,inputs⟩ := legal.args.params
  rw [found] at lookup
  cases lookup
  obtain ⟨t,result,entered⟩ :=
    regular_start (oracle := oracle) accepted found regular isCode inputs
  rw [scalar] at result
  cases result
  have lower := chain.lowered art accepted found regular isCode
  have unique := checkedModule_declarationParams_nodup (accepted_start accepted).1 found
  obtain ⟨order,compiled⟩ := regular_lower unique isCode lower
  obtain ⟨image⟩ := entry_locals (ty := .scalar ty) order unique inputs args translated
  unfold FirTalos.function at translated
  cases prog : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
      art.exportSymbol.symbolicFunction.body with
  | error => simp [prog, bind, Except.bind] at translated
  | ok code =>
    simp [prog, bind, Except.bind, pure, Except.pure] at translated
    subst f
    obtain ⟨v,c,final,immediate,val,terminal⟩ := chain.run (time := 0) (ty := ty)
      (initial := entryFrame (entryStore art.artifact init (services.externals tgt)) _ init)
      (outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction)
      (store := entryStore art.artifact init (services.externals tgt))
      (cache := fun _ => init.state.caches) (trap := services.trap tgt)
      evidence reads entered rfl compiled prog image rfl related.heap
      art.artifact.adaptedFromSource resolved rfl rfl
    refine ⟨v,c,am,final,immediate,val,related,?_⟩
    intro out
    rw [hostedModel.behaves_empty services tgt art resolved empty,
      localBehaves_iff_terminal resolved selected terminal]
    have fresh : (entryStore art.artifact init (services.externals tgt)).host.runtime.trace = #[] := rfl
    simp [mapEvents, keepHost, fresh]
    simp [entryStore, world]

/-- Regular read-only entries satisfy the fixed-artifact contract in
arbitrary mixed modules with resolved imports and no initializer slots.
Only the selected body is restricted. Read definedness is an obligation
on the source inputs, independent of the selected target start. -/
theorem ReadBody.meetsContract
    (chain : ReadBody body count cost)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar ty))
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (reads : ∀ i, LegalInput mod entry (instanceSlots art.artifact) oracle
      (HeapRel (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi i →
      ReadsDefined mod entry oracle i)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (live_meets_contract_iff (tables := tables) (hostedModel services) art rfl oracle tgt).mpr
  have execute := fun {i : SourceInput} {dst : TargetInit}
      (legal : LegalInput mod entry (instanceSlots art.artifact) oracle (HeapRel tables)
        HostedAbiMatches art.abi i)
      (related : RelatedStart (HeapRel tables) art i dst) =>
    chain.behavior art accepted admissible found regular isCode scalar resolved empty
      services tgt legal (reads i legal) related
  refine ⟨⟨?_, ?_, ?_⟩,?_,?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨_,c,_,_,_,_,_,runs⟩ := execute legal start
    exact ⟨_, (runs _).mpr rfl⟩
  · intro src dst legal start out run
    obtain ⟨v,c,am,final,immediate,val,related,runs⟩ := execute legal start
    obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
      accepted legal.args legal.owned admissible
    have owned := owned_scalar_return evidence final rfl immediate
    rw [(runs out).mp run]
    refine ⟨_, source_of_owned_return legal.trace final owned, ?_, rfl, ?_⟩
    · simp [publicObservedTrace, legal.trace, Spec.publicTrace, TraceRel]
    · exact ResultRel.of_owned_return (init := dst) (out := dst.state) related.host
        (fun _ _ _ a => a) related.heap related.caches legal.caches owned val
  · intro src dst legal start _ tr w e exhausted
    obtain ⟨_,_,_,_,_,_,_,runs⟩ := execute legal start
    cases (runs _).mp exhausted
  · intro src dst legal start tr w e cut
    exact hostedModel.cut_real cut

end FirTalos.HostedSteps

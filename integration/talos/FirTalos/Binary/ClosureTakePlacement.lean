import FirTalos.Binary.ClosurePlacedHits
import FirTalos.Binary.ClosureTakeStart
import FirTalos.Binary.ClosureBeforeIncrement
import FirTalos.Binary.ClosureIncrement

/-! # The take function called by a linked closure matcher

The take function can retain object captures. Its increment calls become
calls to resident helpers, even on runs that only use the persistent branch.
Recover that rewritten row from the same binary as the matcher.
-/

set_option autoImplicit false

namespace FirTalos.Linking
open Lean (Name)
open Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentRuntime
open Fir.Compiler.Contract
open FirTalos.Binary.HelperStays FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport

open private ClosureApplicationGlobals ClosureApplicationGlobals.mk
  takeClosureApplicationFunction takeClosureApplicationName closureMatchFunction
  existingClosureApplicationGlobals from Fir.Wasm.Emit.ResidentRuntime
open private applyStep applySteps from Fir.Wasm.Emit.ResidentLinker
open private TakePath compileBinaryArtifact_cacheFree_core midPreCacheSteps
  applySteps_append_ok applySteps_stay noSelfTail_of_callsNe
  isHelper_takeClosureApplicationName isHelper_releasedBlockRecyclerName
  callIndex_of_mem_valid_closed from FirTalos.Binary.HostedClosureStart
open private closureMatchLinked_adapted from FirTalos.Binary.LinkerClosureRead

private theorem rewritten_take_shape {ds : Array (Array AbiKind)}
    {recycle : Bool} {tf : Function} {φ : Instruction → Instruction}
    (emit : takeClosureApplicationFunction ds (ClosureApplicationGlobals.mk 1 2)
      recycle = .ok tf) (rewrite : Rewriter φ) :
    tf.name = takeClosureApplicationName ∧ tf.body.map φ ≠ [] ∧
      FirTalos.Linker.terminal (tf.body.map φ) = [] := by
  unfold takeClosureApplicationFunction at emit
  obtain ⟨_, _, h⟩ := FirTalos.Linker.bind_ok emit
  cases h
  have ret : φ .ret = .ret := rewrite.other _ (by simp) (by simp) (by simp) (by simp)
  exact ⟨rfl, by simp, by simp [FirTalos.Linker.terminal, ret]⟩

private theorem take_from_path {art : BinaryArtifact}
    (path : TakePath art)
    (survives : ∃ g ∈ art.linked.functions, g.name = takeClosureApplicationName) :
    ∃ recycle tf φ g,
      takeClosureApplicationFunction art.linked.closureDescriptors
        (ClosureApplicationGlobals.mk 1 2) recycle = .ok tf ∧
      Rewriter φ ∧ g ∈ art.linked.functions ∧ Same {tf with body := tf.body.map φ} g := by
  obtain ⟨before, middle, after, nonempty, globs, ds, cm, mid, transfer⟩ := path
  obtain ⟨recycle, tf, g, emit, mem, same, calls⟩ :=
    closureMatches_installs_take nonempty globs ds cm
  have helperCalls : Calls (fun n => isHelper n = true) tf.body (· = .inc 1 true) :=
    calls.imp (fun n hn => by rw [hn]; exact isHelper_releasedBlockRecyclerName) _
  obtain ⟨m, prep, later⟩ := applySteps_append_ok
    (xs := [.constructors, .immediateNaturals, .partialApplications, .setters])
    (ys := [.increments, .releases, .tagSetters]) mid
  obtain ⟨f, here, same'⟩ := before_increments_take prep mem (by rw [same.body]; exact helperCalls)
  have both := same.trans same'
  rw [applySteps] at later
  obtain ⟨m', inc, rest⟩ := FirTalos.Linker.bind_ok later
  obtain ⟨φ, rewrite, ⟨k, installed, sameK⟩, targets⟩ :=
    increment_take inc here (by rw [both.body]; exact calls) (before_increments_collect prep)
  rw [both.body] at targets
  let t := {tf with body := tf.body.map φ}
  obtain ⟨named, real, _⟩ := rewritten_take_shape emit rewrite
  have placed : Same t k := Same.trans
    (g := {f with body := f.body.map φ})
    ⟨both.name, both.params, both.results, both.locals, by simp only [t, both.body]⟩ sameK
  have settled : Settled t := by
    refine ⟨by change tf.name ≠ _; rw [named]; decide, ?_, noSelfTail_of_callsNe t t.body ?_⟩
    · refine Calls.imp ?_ _ targets
      rintro n (rfl | ⟨h, rooted, rfl, _⟩)
      · exact isHelper_releasedBlockRecyclerName
      · exact rooted.helper
    · refine Calls.imp ?_ _ targets
      change ∀ n, _ → n ≠ tf.name
      rw [named]
      rintro n (rfl | ⟨_, _, _, ne⟩)
      · decide
      · exact ne
  have stay := applySteps_stay rest
  obtain ⟨v, atV, sameV⟩ := stay k installed (placed.settled settled)
  refine ⟨recycle, tf, φ, ?_⟩
  have kept := transfer t named settled real
    (by intro h hh; rw [List.mem_singleton.mp hh]; exact ⟨v, atV, placed.trans sameV⟩)
  obtain ⟨out, memOut, sameOut⟩ := kept (by
    refine Calls.imp ?_ _ targets
    rintro n (rfl | ⟨h, rooted, hn, _⟩)
    · exact .inl rfl
    obtain ⟨h', mem', same'⟩ := rooted.here
    obtain ⟨h'', mem'', more⟩ := stay h' mem' (same'.settled rooted.settled)
    exact .inr ⟨h, hn, rooted.settled, rooted.real, rooted.helper,
      by intro j hj; rw [List.mem_singleton.mp hj]; exact ⟨h'', mem'', same'.trans more⟩⟩)
    survives
  exact ⟨out, emit, rewrite, memOut, sameOut⟩

/-- An adapted match calls a defined take function. The emitting step and
the increment pass together determine its actual decoded row. -/
theorem compiled_match_take_row {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {fn : Name} {arity fixed : Nat} {f : Function} {wf : Wasm.Function}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (empty : art.source.initializers = #[])
    (d : Decoded art.linked art.bytes rows decoded)
    (mem : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (emit : closureMatchFunction art.source.closureDispatch true
      (.closureMatches fn arity fixed) = .ok f)
    (adapt : FirTalos.function art.linked f = .ok wf) :
    ∃ idx recycle tf φ w,
      FirTalos.callIndex? art.linked (.declaration takeClosureApplicationName) = some idx ∧
      takeClosureApplicationFunction art.source.closureDescriptors
        (ClosureApplicationGlobals.mk 1 2) recycle = .ok tf ∧
      Rewriter φ ∧ FirTalos.function art.linked {tf with body := tf.body.map φ} = .ok w ∧
      (translated art.linked rows).funcs[idx]? = some w := by
  obtain ⟨_, k, _, _, _, _, atK, _⟩ := closureMatchLinked_adapted emit adapt
  obtain ⟨i, lt, name, _⟩ := FirTalos.Linker.defined_target atK (by simp [d.closed])
  obtain ⟨_, _, _, _, _, _, _, matched⟩ := compileBinaryArtifact_cacheFree_core compiled empty
  obtain ⟨_, path⟩ := matched ⟨_, mem, rfl⟩
  obtain ⟨recycle, tf, φ, g, take, rewrite, found, same⟩ :=
    take_from_path path ⟨_, Array.getElem_mem lt, (CallTarget.declaration.inj name).symm⟩
  obtain ⟨named, _, terminal⟩ := rewritten_take_shape take rewrite
  obtain ⟨idx, w, atIdx, adapted, row⟩ :=
    callIndex_of_mem_valid_closed d.valid d.closed d.translated found
  rw [show g.name = takeClosureApplicationName from same.name.trans named] at atIdx
  rw [(FirTalos.Binary.ClosureTables.compiled compiled).1] at take
  exact ⟨idx, recycle, tf, φ, w, atIdx, take, rewrite,
    function_of_same_terminal_nil d.valid found same adapted terminal, row⟩

open Wasm Fir.Compiler Fir.Compiler.Primitives Fir.Compiler.Coverage
open Fir.Wasm.Concrete.SpecHeap hiding offset
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.BinaryPureBridge FirTalos.Binary.Endless FirTalos.Linker
open FirTalos.Binary.CompiledAbi
open private list_mapM_getElem? from FirTalos.HostedBackend

/-- At binary entry the compiled layout provides both the idle globals and
the linked ownership helper. A successful match still requires persistence. -/
theorem compiled_cacheFree_first_closureMatches_return
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table}
    {observe : ConcreteExternalEvent → Option Observed}
    {i arity fixed : Nat} {fn : Lean.Name}
    {f : Fir.Wasm.Function}
    {a₀ a' : Store Host} {args vs tail : List Value}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[])
    {entry : Lean.Name} {externals : ConcreteExternalImpl}
    (hosted : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (op : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (start : a₀ = initializeInstance hosted.artifact (binaryHostedInit art rows blocks init) externals)
    (hFAt : art.linked.functions[i]? = some f)
    (hEmitMatch : closureMatchFunction art.linked.closureDispatch true
      (.closureMatches (BinaryNames.reference art.source fn) arity fixed) = .ok f)
    (ran : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)).invoke a₀ args = .Return vs a')
    (persistentOnMatch : ∀ bits md,
      args = [.i32 bits] → vs = [.i32 1] →
      readClosureMetadata a₀.host.runtime.heap a₀.host.closureDispatch
        a₀.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    HeapStart art.linked 0 ∧
    TerminatesWith {} (translated art.linked rows) i
      (binaryInitialStore (translated art.linked rows) [] init) (args.reverse ++ tail)
      (fun b' out => out = vs ++ tail ∧
        HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) 0
          init.world art.source.closureDispatch art.source.closureDescriptors
          (ReportImage (translated art.linked rows) observe) a' b') := by
  obtain ⟨_, _, _, hStart0, hKUnique, _⟩ := compiled_cacheFree_globals_shape ok hCacheFree
  obtain ⟨hEmptyGlobals, k, hStartK, hRelK⟩ :=
    compiled_closure_entry (T := T) (observe := observe) ok hosted hCacheFree d related start
  have hHasCM : HasClosureMatchOp art.source := ⟨_, op, rfl⟩
  have hk0 : k = 0 := hKUnique k hStartK
  subst hk0
  obtain ⟨hNodup, matchEq⟩ := compiled_match_emission ok d op
  rw [matchEq] at hEmitMatch
  have hClosed : (translated art.linked rows).imports = [] := by simp [translated, d.closed]
  obtain ⟨wf, hRowI, hAdaptF⟩ := list_mapM_getElem? d.translated
    (index := i) (x := f) (by simpa using hFAt)
  have hIdle := compiled_cacheFree_closureGlobalsIdle (T := T)
    ok hCacheFree hHasCM d hStartK related hEmptyGlobals
  obtain ⟨takeIdx, recycle, tfSym, φ, tfWasm, hTakeIdx, hEmitTake12, rewrite,
      hAdaptTake, hRowTake⟩ := compiled_match_take_row ok hCacheFree d op hEmitMatch hAdaptF
  exact ⟨hStart0, closureMatches_hostedStoreRel_mismatch_or_persistent_return_rewritten
    (n := translated art.linked rows) (T := T)
    (start := linkedReportFinish art.linked) (g := 0) (world0 := init.world)
    (objGlobal := 1) (remGlobal := 2) (i := i) (takeIdx := takeIdx) (tail := tail)
    hNodup hClosed hEmitMatch hAdaptF hTakeIdx hEmitTake12 rewrite hAdaptTake
    (by simpa [translated] using hRowI) hRowTake
    hRelK (closureJustified_of_strict_return ran) hIdle ran persistentOnMatch⟩

/-- Lift the actual return flag to a walk at the initial store, with
the remaining code and frames supplied by the caller. -/
theorem compiled_cacheFree_first_closureMatches_walk
    {V : Type} {m : Wasm.Module} {env : HostEnv Host}
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table}
    {observe : ConcreteExternalEvent → Option Observed}
    {view : Store Unit → V} {z : Shape}
    {callK i arity fixed fuel : Nat}
    {fn : Lean.Name} {imp : ImportDecl}
    {f : Fir.Wasm.Function}
    {a₀ a' : Store Host} {s s' t : Locals}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hCacheFree : art.source.initializers = #[])
    {entry : Lean.Name} {externals : ConcreteExternalImpl}
    (hosted : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (op : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (start : a₀ = initializeInstance hosted.artifact (binaryHostedInit art rows blocks init) externals)
    (hFAt : art.linked.functions[i]? = some f)
    (hEmitMatch : closureMatchFunction art.linked.closureDispatch true
      (.closureMatches (BinaryNames.reference art.source fn) arity fixed) = .ok f)
    (imported : m.imports[callK]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[callK]? = some (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      (closureMatchesFn fn arity fixed)))
    (more : More z s t)
    (done : execOne fuel m a₀ s (.call callK) env = .Fallthrough a' s')
    (persistentOnMatch : ∀ bits md,
      (s.values.take imp.params.length).reverse = [.i32 bits] →
      s'.values = .i32 1 :: s.values.drop imp.params.length →
      readClosureMetadata a₀.host.runtime.heap a₀.host.closureDispatch
        a₀.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true) :
    HeapStart art.linked 0 ∧
    ∃ b' t',
      HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) 0
        init.world art.source.closureDispatch art.source.closureDescriptors
        (ReportImage (translated art.linked rows) observe) a' b' ∧
      More z s' t' ∧
      ∀ rest frames,
        Walk (translated art.linked rows) (Quiet view (callDepth frames) b')
          (Quiet view (callDepth frames) (binaryInitialStore (translated art.linked rows) [] init))
          ⟨binaryInitialStore (translated art.linked rows) [] init, .running t ([.call i] ++ rest), frames⟩
          ⟨b', .running t' rest, frames⟩ := by
  refine ⟨(compiled_cacheFree_globals_shape ok hCacheFree).2.2.2.1, ?_⟩
  refine closureMatches_walk_of_return (by simp [translated, d.closed])
    (translated_emitted d) imported resultsLen host more done ?_
  intro vs values invoked
  refine (compiled_cacheFree_first_closureMatches_return (T := T) (observe := observe)
    (tail := s.values.drop imp.params.length) ok hCacheFree hosted op d related start hFAt
    hEmitMatch invoked ?_).2
  intro bits md args hit read
  exact persistentOnMatch bits md args (by rw [values, hit]; rfl) read

end FirTalos.Linking

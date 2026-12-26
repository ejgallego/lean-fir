import FirTalos.Binary.ExternalEntry
import FirTalos.Binary.RuntimeHeadroomEntry
import FirTalos.Binary.ClosedSource

/-!
# The memory bound of the hosted run for programs with constants

`entry_bounded_with_externals` assumed an empty initializer table and
started from the store without installed caches. Here the start is the
restored instance, so the bound also covers a later call on an instance
whose cache slots are already filled.

The only premise about constants is `noGround`: a name that received a
cache slot is not classified as a ground constant. It cannot be derived
from `Accepted` (`bugs/FIR-BUG-wasm-none-ground-repeat-io.md`).

The start never fails: `compiledCacheStart` derives the instance image
from `Accepted`, the genuine source caches of `LegalInput` and the cache
relation of `RelatedStart`, and an image has no recorded failure.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement
open FirTalos.HostedSteps
open FirTalos.Binary.Endless

open private routed_artN_facts routed_artN_cacheRows routed_artN_instanceImage
  routed_openStepObligations from FirTalos.HostedProtocolCold
open private routed_entry_and_eval_of_reached from FirTalos.HostedProtocolCold
open private regular_row from FirTalos.HostedProtocolRegular
open private ground_step from FirTalos.HostedSimpleGround
open private unslotted_step from FirTalos.HostedUnslottedLazy
open private warm_row warm_stop from FirTalos.HostedProtocolWarm
open private compiled_code_entry from FirTalos.HostedVoidEntry
open private ClosedSource.Quiet ClosedSource.Quiet.mk ClosedSource.atTime from FirTalos.Binary.ClosedSource
open FirTalos.Binary.RuntimeDecrementBridge

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
  {hosts : FirTalos.Concrete.ResolvedHosts} {input : SourceInput}
  {init : TargetInit} {src inputSrc : Spec.ExternalOracle .bits32} {tgt : TargetOracle}

/-- A legal input on a related start restores the instance without a
recorded failure, whatever caches the caller supplies. -/
theorem instance_start_clear
    {slots : List Name} {HeapRel : HeapRelation} {abi : HostedAbi}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (legal : LegalInput mod entry slots inputSrc HeapRel HostedAbiMatches abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      art input init)
    (externals : ConcreteExternalImpl) :
    (initializeInstance art.artifact init externals).host.failure? = none := by
  obtain ⟨_, _, rel, _⟩ := start
  exact (compiledCacheStart art accepted legal.caches rel.caches externals).2.initialReady

set_option maxHeartbeats 1200000 in
/-- Regular and ground entries of a program that may have constants. The
run starts on the restored instance. -/
theorem entry_bounded_constants {postFn : Wasm.Function}
    {slots : List Name} {HeapRel : HeapRelation} {abi : HostedAbi}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (found : mod.program.findDecl? entry = some decl)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (legal : LegalInput mod entry slots inputSrc HeapRel HostedAbiMatches abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      art input init)
    (resolved : resolveHostsIn (.lists CallGuard.strict) art.artifact.symbolic = .ok hosts)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (arity : init.args.size = postFn.numParams)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (frugal : Frugal mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (small : SmallRun mod src entry input)
    (noDefinedFail : ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠
          .inl (.definedFail tr world why))
    (growth : RoutedEntryGrowth art hosts tgt) :
    ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) postFn init) i) := by
  obtain ⟨m, n, r, order⟩ := reordered_of_compile art
  obtain ⟨pre, layout⟩ := layout_of_checked m Fir.Wasm.Symbol.spelling order.valid
  obtain ⟨mid, adapted⟩ := adapt_routed_of_compiled art (accepted_start accepted).1 m n
    order.lowered order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
  have uncached : entry ∉ cachedDeclarationNames mod.program := by
    rcases kind with regular | ground
    · exact CacheArity.regular_not_cached mod entry (accepted_start accepted).1 found regular
    · exact fun mem => noGround _ mem ground
  obtain ⟨sym, mem, f, lowered, translated, selected⟩ :=
    regular_row art order adapted accepted uncached found code
  obtain ⟨_, tables, _, _, _, storeEq, cacheEq, _⟩ :=
    routed_artN_facts (reuse := .lists CallGuard.strict) art order layout adapted init
      (hostedServices.externals tgt)
  have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
    rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolved
  obtain ⟨world, am, rel, args⟩ := start
  obtain ⟨rows, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  have rowsN := routed_artN_cacheRows art order layout adapted rows
  have cache := rowsN.withSlotPolicy noGround
  have imageN := routed_artN_instanceImage art order layout adapted image
  have relN : StateRel (MemRel true (ClosureTables.ofModule before.symbolic))
      am input.rt init.state input.base init.hostAddrs := by
    rw [tables]
    exact rel
  have frugalN : Frugal mod (MemRel true (ClosureTables.ofModule n)) src tgt := by
    rw [tables]
    exact frugal
  have oracleRelN : OracleRel mod (MemRel true (ClosureTables.ofModule n)) src tgt := by
    rw [tables]
    exact oracleRel
  obtain ⟨extra, budget, room⟩ := reserve_of_base (init := init) (input := input) bound
  let initial := entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init
  have initialFailure : initial.store.host.failure? = none := by
    dsimp only [initial, entryFrame]
    exact imageN.initialReady
  have initialExternals : initial.store.host.externals = hostedServices.externals tgt := by
    dsimp only [initial, entryFrame]
    exact initializeInstance_externals before init (hostedServices.externals tgt)
  have externalState : ∀ {i s},
      atTime (returnMachine (readInstance before init) (hostedServices.trap tgt)
        mid.wasmModule hosts.env) initial i = .inr s →
      s.store.host.externals = hostedServices.externals tgt := by
    intro i s atTime
    exact (marker_empty_in adapted resolvedN initialFailure i atTime).2.trans initialExternals
  have grow : GrowingAt mid.wasmModule hosts.env (hostedServices.externals tgt) :=
    growth (m := m) (n := n) (r := r) (mid := mid) order adapted resolved
  have beforeBound : ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance before init) (hostedServices.trap tgt)
        mid.wasmModule hosts.env) initial i) := by
    rcases kind with regular | ground
    · let frame := GeneralFrameV2 mod before (cachedDeclarationNames mod.program) none
      have initialSimState : Nonempty (SimStateRel mod entry before
          (ClosureTables.ofModule before.symbolic) hosts hostedServices src tgt
          (cachedDeclarationNames mod.program) none frame True input init am
          (entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init)
          (.lists CallGuard.strict)) := by
        by_cases hVoid : ty = .void
        · subst ty
          exact mkInitialSimState_of_void_row (reuse := .lists CallGuard.strict)
            (art := before) (hosts := hosts) (services := hostedServices)
            (oracle := src) (tgt := tgt) (CustomFrame := frame) (budgetGuard := True)
            accepted found regular code repr mem lowered translated rfl
            legal.trace legal.args legal.owned world relN args cache imageN
        · exact mkInitialSimState_of_row (reuse := .lists CallGuard.strict)
            (art := before) (hosts := hosts) (services := hostedServices)
            (oracle := src) (tgt := tgt) (CustomFrame := frame) (budgetGuard := True)
            accepted found regular code repr hVoid mem lowered translated rfl
            legal.trace legal.args legal.owned world relN args cache imageN
      obtain ⟨st⟩ := initialSimState
      let steps := routed_openStepObligations (reuse := .lists CallGuard.strict) (budgetGuard := True)
        (init := init) (am0 := am) (entryFn := f) (tgt := tgt)
        art order order.lowered order.valid layout adapted accepted admissible resolvedN
        legal.args legal.owned oracleRelN (fun _ => frugalN)
      intro i
      refine cursor_bound_external (art := before) (hosts := hosts) (init := init) (initial := initial)
        ?_
        grow externalState budget room small noDefinedFail i st
      intro state
      obtain ⟨outcome⟩ := general_step before accepted admissible resolvedN
        legal.args legal.owned steps state
      exact ⟨.inl outcome⟩
    · have nullary : decl.params = #[] := by
        cases h : decl.params.isEmpty with
        | true => simpa using h
        | false =>
          have bad := regular_of_nonempty_params accepted found h
          rw [ground] at bad
          cases bad
      obtain ⟨st⟩ := mkInitialSimState_of_simpleGround (reuse := .lists CallGuard.strict)
        (art := before) (hosts := hosts) (services := hostedServices)
        (oracle := src) (tgt := tgt) (budgetGuard := True)
        accepted found ground nullary code repr mem lowered translated rfl
        legal.trace legal.args legal.owned world relN args cache imageN
      let stepFn := ground_step (reuse := .lists CallGuard.strict) (budgetGuard := True)
        (init := init) (am0 := am) (entryFn := f) (tgt := tgt)
        art order order.lowered order.valid layout adapted accepted admissible resolvedN
        legal.args legal.owned ground oracleRelN (fun _ => frugalN)
      exact fun i => cursor_bound_external (art := before) (hosts := hosts) (init := init)
        (initial := initial) stepFn
        grow externalState budget room small noDefinedFail i st
  unfold initial at beforeBound
  rw [cacheEq, storeEq] at beforeBound
  have post : AdaptedLayout r.module Fir.Wasm.Symbol.spelling art.artifact.adapted := by
    rw [← order.output]
    exact layout_of_adapt art.artifact.adaptedFromSource
  have rowsLayout := layout_of_adapt adapted
  have align := adapt_eliminateDirectSelfCalls_of_layout order.elim rowsLayout post
  have index := (List.getElem?_eq_some_iff.mp selected).1
  rw [align.funcsLengthSrc] at index
  have fn := Array.getElem?_eq_getElem index
  obtain ⟨_, _, old, new, params, _, _, ar, _⟩ := align.funcAligned _ _ fn
  cases Option.some.inj (old.symm.trans selected)
  cases Option.some.inj (new.symm.trans row)
  have sound : HostAritySound mid.wasmModule hosts.env :=
    resolvedHosts_aritySound_of_imports (Tables.of_adapt adapted).imports resolvedN
  have length : (init.args.toList.map fun c => physicalOfLane c.toLaneValue).length =
      n.functions[art.exportSymbol.sourceIndex].params.size := by
    simp only [List.length_map, Array.length_toList, ← ar, params]
    exact arity
  exact tail_bounded order.elim rowsLayout post fn old new hosts.env sound _ tgt _ init length beforeBound

/-- The earlier statement for an empty initializer table is the case
without slots. -/
theorem entry_bounded_with_externals_of_constants {postFn : Wasm.Function}
    {slots : List Name} {HeapRel : HeapRelation} {abi : HostedAbi}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : art.artifact.symbolic.initializers = #[])
    (found : mod.program.findDecl? entry = some decl)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (legal : LegalInput mod entry slots inputSrc HeapRel HostedAbiMatches abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      art input init)
    (resolved : resolveHostsIn (.lists CallGuard.strict) art.artifact.symbolic = .ok hosts)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (arity : init.args.size = postFn.numParams)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (frugal : Frugal mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (small : SmallRun mod src entry input)
    (noDefinedFail : ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠
          .inl (.definedFail tr world why))
    (growth : RoutedEntryGrowth art hosts tgt) :
    ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (entryStore art.artifact init (hostedServices.externals tgt)) postFn init) i) := by
  have noSlots : cachedDeclarationNames mod.program = #[] := by
    rw [← hostedArtifact_initializers_eq art.compiled, empty]
  have all := entry_bounded_constants (init := init) (tgt := tgt) art accepted
    (by simp [noSlots]) found kind code repr legal start resolved row arity bound admissible
    oracleRel frugal small noDefinedFail growth
  rwa [initializeInstance_empty empty] at all

/-- Carry a bound for the row before tail call elimination over to the
compiled row. Both runs start on the same restored instance. -/
private theorem bounded_after_tail {postFn f : Wasm.Function}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result} {mid : AdaptedModule}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (order : Reordered art m n r)
    (adapted : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts)
    (selected : mid.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (arity : init.args.size = postFn.numParams)
    (beforeBound : ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        mid.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) f init) i)) :
    ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) postFn init) i) := by
  have post : AdaptedLayout r.module Fir.Wasm.Symbol.spelling art.artifact.adapted := by
    rw [← order.output]
    exact layout_of_adapt art.artifact.adaptedFromSource
  have rowsLayout := layout_of_adapt adapted
  have align := adapt_eliminateDirectSelfCalls_of_layout order.elim rowsLayout post
  have index := (List.getElem?_eq_some_iff.mp selected).1
  rw [align.funcsLengthSrc] at index
  have fn := Array.getElem?_eq_getElem index
  obtain ⟨_, _, old, new, params, _, _, ar, _⟩ := align.funcAligned _ _ fn
  cases Option.some.inj (old.symm.trans selected)
  cases Option.some.inj (new.symm.trans row)
  have sound : HostAritySound mid.wasmModule hosts.env :=
    resolvedHosts_aritySound_of_imports (Tables.of_adapt adapted).imports resolvedN
  have length : (init.args.toList.map fun c => physicalOfLane c.toLaneValue).length =
      n.functions[art.exportSymbol.sourceIndex].params.size := by
    simp only [List.length_map, Array.length_toList, ← ar, params]
    exact arity
  exact tail_bounded order.elim rowsLayout post fn old new hosts.env sound _ tgt _ init length beforeBound

set_option maxHeartbeats 1200000 in
/-- A lazy constant without a cache slot is evaluated at every call, in its
own row. -/
theorem entry_bounded_unslotted {postFn : Wasm.Function}
    {slots : List Name} {HeapRel : HeapRelation} {abi : HostedAbi}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (uncached : entry ∉ cachedDeclarationNames mod.program)
    (miss : input.rt.globals.lookup entry = none)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (legal : LegalInput mod entry slots inputSrc HeapRel HostedAbiMatches abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      art input init)
    (resolved : resolveHostsIn (.lists CallGuard.strict) art.artifact.symbolic = .ok hosts)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (arity : init.args.size = postFn.numParams)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (frugal : Frugal mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (small : SmallRun mod src entry input)
    (noDefinedFail : ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠
          .inl (.definedFail tr world why))
    (growth : RoutedEntryGrowth art hosts tgt) :
    ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) postFn init) i) := by
  obtain ⟨m, n, r, order⟩ := reordered_of_compile art
  obtain ⟨pre, layout⟩ := layout_of_checked m Fir.Wasm.Symbol.spelling order.valid
  obtain ⟨mid, adapted⟩ := adapt_routed_of_compiled art (accepted_start accepted).1 m n
    order.lowered order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
  obtain ⟨sym, mem, f, lowered, translated, selected⟩ :=
    regular_row art order adapted accepted uncached found code
  obtain ⟨_, tables, _, _, _, storeEq, cacheEq, _⟩ :=
    routed_artN_facts (reuse := .lists CallGuard.strict) art order layout adapted init
      (hostedServices.externals tgt)
  obtain ⟨world, am, rel, args⟩ := start
  obtain ⟨rows, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  let initial := entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init
  have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
    rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolved
  have rowsN := routed_artN_cacheRows art order layout adapted rows
  have cache := rowsN.withSlotPolicy noGround
  have imageN := routed_artN_instanceImage art order layout adapted image
  have relN : StateRel (MemRel true (ClosureTables.ofModule before.symbolic))
      am input.rt init.state input.base init.hostAddrs := by
    rw [tables]
    exact rel
  have frugalN : Frugal mod (MemRel true (ClosureTables.ofModule n)) src tgt := by
    rw [tables]
    exact frugal
  have oracleRelN : OracleRel mod (MemRel true (ClosureTables.ofModule n)) src tgt := by
    rw [tables]
    exact oracleRel
  obtain ⟨extra, budget, room⟩ := reserve_of_base (init := init) (input := input) bound
  have initialFailure : initial.store.host.failure? = none := by
    dsimp only [initial, entryFrame]
    exact imageN.initialReady
  have initialExternals : initial.store.host.externals = hostedServices.externals tgt := by
    dsimp only [initial, entryFrame]
    exact initializeInstance_externals before init (hostedServices.externals tgt)
  have externalState : ∀ {i s},
      atTime (returnMachine (readInstance before init) (hostedServices.trap tgt)
        mid.wasmModule hosts.env) initial i = .inr s →
      s.store.host.externals = hostedServices.externals tgt := by
    intro i s atTime
    exact (marker_empty_in adapted resolvedN initialFailure i atTime).2.trans initialExternals
  have grow : GrowingAt mid.wasmModule hosts.env (hostedServices.externals tgt) :=
    growth (m := m) (n := n) (r := r) (mid := mid) order adapted resolved
  obtain ⟨st⟩ := mkInitialSimState_of_unslotted_lazy (reuse := .lists CallGuard.strict)
    (art := before) (hosts := hosts) (services := hostedServices)
    (oracle := src) (tgt := tgt) (budgetGuard := True)
    accepted found lazy nullary code repr miss mem lowered translated rfl
    legal.trace legal.args legal.owned world relN args cache imageN
  let stepFn := unslotted_step (reuse := .lists CallGuard.strict) (budgetGuard := True)
    (init := init) (am0 := am) (entryFn := f) art order order.lowered order.valid layout adapted
    accepted admissible resolvedN legal.args legal.owned lazy miss oracleRelN (fun _ => frugalN)
  have beforeBound : ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance before init) (hostedServices.trap tgt)
        mid.wasmModule hosts.env) initial i) :=
    fun i => cursor_bound_external (art := before) (hosts := hosts) (init := init)
      (initial := initial) stepFn grow externalState budget room small noDefinedFail i st
  unfold initial at beforeBound
  rw [cacheEq, storeEq] at beforeBound
  exact bounded_after_tail art order adapted resolvedN selected row arity beforeBound

set_option maxHeartbeats 1200000 in
/-- A requested lazy constant with an empty slot: the guard misses, the
evaluator runs and the result is published. -/
theorem entry_bounded_slotted_miss {postFn : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (request : entry ∈ entries)
    (slotted : entry ∈ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (miss : input.rt.globals.lookup entry = none)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (legal : LegalInput mod entry (instanceSlots art.artifact) inputSrc
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      art input init)
    (resolved : resolveHostsIn (.lists CallGuard.strict) art.artifact.symbolic = .ok hosts)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (arity : init.args.size = postFn.numParams)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (frugal : Frugal mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (small : SmallRun mod src entry input)
    (noDefinedFail : ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠
          .inl (.definedFail tr world why))
    (growth : RoutedEntryGrowth art hosts tgt) :
    ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) postFn init) i) := by
  obtain ⟨m, n, r, order⟩ := reordered_of_compile art
  obtain ⟨pre, layout⟩ := layout_of_checked m Fir.Wasm.Symbol.spelling order.valid
  obtain ⟨mid, adapted⟩ := adapt_routed_of_compiled art (accepted_start accepted).1 m n
    order.lowered order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
  have kept := slotted_implies_nonvoid art accepted found repr slotted
  obtain ⟨reached⟩ := protocol_coldMiss_reached (reuse := .lists CallGuard.strict)
    (services := hostedServices) (srcOracle := src) (tgt := tgt)
    art accepted found nullary repr lazy code kept order.lowered order.valid layout legal start miss
  obtain ⟨s, routedEntry, ⟨routedEval⟩⟩ :=
    routed_entry_and_eval_of_reached art order request slotted code order.lowered order.valid
      layout adapted reached
  obtain ⟨_, tables, _, _, _, storeEq, cacheEq, _⟩ :=
    routed_artN_facts (reuse := .lists CallGuard.strict) art order layout adapted init
      (hostedServices.externals tgt)
  have world := start.1
  let am := start.2.choose
  have rel : StateRel (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      am input.rt init.state input.base init.hostAddrs := start.2.choose_spec.1
  obtain ⟨rows, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  let f := s.entry mid.wasmModule.imports.length
  let initial := entryFrame (initializeInstance before init (hostedServices.externals tgt)) f init
  have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
    rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolved
  have rowsN := routed_artN_cacheRows art order layout adapted rows
  have cache := rowsN.withSlotPolicy noGround
  have imageN := routed_artN_instanceImage art order layout adapted image
  have relN : StateRel (MemRel true (ClosureTables.ofModule before.symbolic))
      am input.rt init.state input.base init.hostAddrs := by
    rw [tables]
    exact rel
  have frugalN : Frugal mod (MemRel true (ClosureTables.ofModule n)) src tgt := by
    rw [tables]
    exact frugal
  have oracleRelN : OracleRel mod (MemRel true (ClosureTables.ofModule n)) src tgt := by
    rw [tables]
    exact oracleRel
  obtain ⟨extra, budget, room⟩ := reserve_of_base (init := init) (input := input) bound
  have initialFailure : initial.store.host.failure? = none := by
    dsimp only [initial, entryFrame]
    exact imageN.initialReady
  have initialExternals : initial.store.host.externals = hostedServices.externals tgt := by
    dsimp only [initial, entryFrame]
    exact initializeInstance_externals before init (hostedServices.externals tgt)
  have externalState : ∀ {i s},
      atTime (returnMachine (readInstance before init) (hostedServices.trap tgt)
        mid.wasmModule hosts.env) initial i = .inr s →
      s.store.host.externals = hostedServices.externals tgt := by
    intro i s atTime
    exact (marker_empty_in adapted resolvedN initialFailure i atTime).2.trans initialExternals
  have grow : GrowingAt mid.wasmModule hosts.env (hostedServices.externals tgt) :=
    growth (m := m) (n := n) (r := r) (mid := mid) order adapted resolved
  let st := entry_simStateRel_of_closedLazy_miss (reuse := .lists CallGuard.strict) (hosts := hosts)
    (services := hostedServices) (oracle := src) (tgt := tgt) (budgetGuard := True)
    accepted admissible found nullary repr lazy code routedEntry routedEval
    legal.trace legal.args legal.owned world relN cache imageN miss
  let steps := routed_openStepObligations (reuse := .lists CallGuard.strict) (budgetGuard := True)
    (init := init) (am0 := am) (entryFn := f)
    art order order.lowered order.valid layout adapted accepted admissible resolvedN
    legal.args legal.owned oracleRelN (fun _ => frugalN)
  have beforeBound : ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance before init) (hostedServices.trap tgt)
        mid.wasmModule hosts.env) initial i) := by
    intro i
    refine cursor_bound_external (art := before) (hosts := hosts) (init := init) (initial := initial)
      ?_ grow externalState budget room small noDefinedFail i st
    intro state
    obtain ⟨outcome⟩ := general_step before accepted admissible resolvedN
      legal.args legal.owned steps state
    exact ⟨.inl outcome⟩
  unfold initial at beforeBound
  rw [cacheEq, storeEq] at beforeBound
  exact bounded_after_tail art order adapted resolvedN routedEntry.publicRow row arity beforeBound

/-- A requested lazy constant with a filled slot: the guard reads the slot
and returns at the seventh step, and the store never changes. No oracle
is involved. -/
theorem entry_bounded_slotted_hit {postFn : Wasm.Function}
    {slots : List Name} {HeapRel : HeapRelation} {abi : HostedAbi} {v : Spec.Value .bits32}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (slotted : entry ∈ instanceSlots art.artifact)
    (hit : input.rt.globals.lookup entry = some v)
    (legal : LegalInput mod entry slots inputSrc HeapRel HostedAbiMatches abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      art input init)
    (resolved : resolveHostsIn (.lists CallGuard.strict) art.artifact.symbolic = .ok hosts)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (arity : init.args.size = postFn.numParams)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (small : SmallRun mod src entry input)
    (growth : RoutedEntryGrowth art hosts tgt) :
    ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) postFn init) i) := by
  obtain ⟨m, n, r, order⟩ := reordered_of_compile art
  obtain ⟨pre, layout⟩ := layout_of_checked m Fir.Wasm.Symbol.spelling order.valid
  obtain ⟨mid, adapted⟩ := adapt_routed_of_compiled art (accepted_start accepted).1 m n
    order.lowered order.routed
  have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
    rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolved
  obtain ⟨slot, kind, f, atSlot, lookup, reads⟩ := warm_row art request order.lowered layout slotted
  obtain ⟨_, _, _, _, _, _, _, _, dispatch⟩ :=
    routed_artN_facts (reuse := .lists CallGuard.strict) art order layout adapted init
      (hostedServices.externals tgt)
  obtain ⟨_, am, rel, _⟩ := start
  obtain ⟨_, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  obtain ⟨c, _, published⟩ := image.slot_hit atSlot hit
  have selected : mid.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f :=
    (dispatch.lookup _).trans lookup
  let store := initializeInstance art.artifact init (hostedServices.externals tgt)
  let machine := returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
    mid.wasmModule hosts.env
  have same : machine = protocolMachine (plan m entries) pre.wasmModule hosts.env
      (readInstance art.artifact init) (hostedServices.trap tgt) :=
    dispatch.steps hosts.env (fun s : Wasm.Store Host => s.host.runtime.trace)
      (readReturn (readInstance art.artifact init))
      (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
  have stop : atTime machine (entryFrame store f init) 7 =
      .inl (readReturn (readInstance art.artifact init) store [physicalOfLane c.toLaneValue]) := by
    rw [same]
    exact warm_stop (plan m entries) pre.wasmModule hosts.env
      (readInstance art.artifact init) (hostedServices.trap tgt) init reads
      published.flag published.value
  have fits : init.state.mem.heapCursor < wordModulus := by
    obtain ⟨base, limit, cursor⟩ := bound
    have first := (small.2 0 _ rfl).1
    change heapBytes input.rt.heap + traceBytes input.rt.trace ≤ floorBytes at first
    omega
  have last : Bounded (.inl (readReturn (readInstance art.artifact init) store
      [physicalOfLane c.toLaneValue]) : Sum HostedOutcome (StructuredWasmState Host)) := by
    simp only [readReturn, returnedLane_physical, Bounded, store,
      initializeInstance_heap art.artifact]
    exact fits
  have externalState : ∀ {i a}, atTime machine (entryFrame store f init) i = .inr a →
      a.store.host.externals = hostedServices.externals tgt := by
    intro i a at_
    exact (marker_empty_in adapted resolvedN (start := entryFrame store f init)
      published.healthy i at_).2.trans
        (initializeInstance_externals art.artifact init (hostedServices.externals tgt))
  have grow : GrowingAt mid.wasmModule hosts.env (hostedServices.externals tgt) :=
    growth (m := m) (n := n) (r := r) (mid := mid) order adapted resolved
  refine bounded_after_tail art order adapted resolvedN selected row arity ?_
  intro i
  rcases le_total i 7 with le | le
  · exact bounded_earlier_of_growingAt (m := mid.wasmModule) (env := hosts.env)
      (cache := readInstance art.artifact init) (tgt := tgt)
      (initial := entryFrame store f init) grow externalState le (by rw [stop]; exact last)
  · rw [stopped stop le]
    exact last

set_option maxHeartbeats 800000 in
/-- Every requested entry of an accepted program, whatever its class and
whatever the state of its slot. The legal input is the one of the hosted
contract. -/
theorem entry_bounded_all {postFn : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) inputSrc
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      art input init)
    (resolved : resolveHostsIn (.lists CallGuard.strict) art.artifact.symbolic = .ok hosts)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (arity : init.args.size = postFn.numParams)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (oracleRel : OracleRel mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (frugal : Frugal mod (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (small : SmallRun mod src entry input)
    (noDefinedFail : ∀ n tr world why,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
        (Spec.start mod entry input.args input.rt) n ≠
          .inl (.definedFail tr world why))
    (growth : RoutedEntryGrowth art hosts tgt) :
    ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) postFn init) i) := by
  obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry art accepted
  by_cases ground : (mod.metaOf entry).initClass = .simpleGround
  · exact entry_bounded_constants art accepted noGround found (.inr ground) code repr legal start
      resolved row arity bound admissible oracleRel frugal small noDefinedFail growth
  by_cases regular : (mod.metaOf entry).initClass = .regular
  · exact entry_bounded_constants art accepted noGround found (.inl regular) code repr legal start
      resolved row arity bound admissible oracleRel frugal small noDefinedFail growth
  cases empty : d.params.isEmpty with
  | false => exact (regular (regular_of_nonempty_params accepted found empty)).elim
  | true =>
    have nullary : d.params = #[] := by simpa using empty
    obtain ⟨_, kind, _⟩ := accepted_nullary_entry_facts accepted found nullary
    have lazy : (mod.metaOf entry).initClass = .closedLazy := (kind.resolve_left ground).1
    by_cases slotted : entry ∈ instanceSlots art.artifact
    · cases looked : input.rt.globals.lookup entry with
      | none =>
        exact entry_bounded_slotted_miss art accepted noGround request slotted found nullary lazy
          looked code repr legal start resolved row arity bound admissible oracleRel frugal small
          noDefinedFail growth
      | some v =>
        exact entry_bounded_slotted_hit art accepted request slotted looked legal start
          resolved row arity bound small growth
    · have uncached : entry ∉ cachedDeclarationNames mod.program := by
        intro mem
        apply slotted
        unfold instanceSlots
        rw [cacheDeclarationNames art.artifact, hostedArtifact_initializers_eq art.compiled,
          Array.mem_toList_iff]
        exact mem
      exact entry_bounded_unslotted art accepted noGround found nullary lazy uncached
        (legal.entrySlot.resolve_right slotted) code repr legal start resolved row arity bound
        admissible oracleRel frugal small noDefinedFail growth

/-- The form used for the binary contract: all imports are runtime
operations, so no oracle premise remains. It replaces `entry_bounded`
for programs with constants. -/
theorem entry_bounded_runtime {postFn : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (request : entry ∈ entries)
    (legal : LegalInput mod entry (instanceSlots art.artifact) inputSrc
      (MemRel true (ClosureTables.ofModule art.artifact.symbolic)) HostedAbiMatches art.abi input)
    (start : RelatedStart (MemRel true (ClosureTables.ofModule art.artifact.symbolic))
      art input init)
    (resolved : resolveHostsIn (.lists CallGuard.strict) art.artifact.symbolic = .ok hosts)
    (row : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some postFn)
    (arity : init.args.size = postFn.numParams)
    (bound : ∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes input.rt.heap)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (small : SmallRun mod src entry input)
    (runtime : RuntimeOnly art.artifact.symbolic) :
    ∀ i, Bounded (GenericTargetMachine.atTime
      (returnMachine (readInstance art.artifact init) (hostedServices.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame (initializeInstance art.artifact init (hostedServices.externals tgt)) postFn init) i) := by
  have decls := runtime.internal art
  refine entry_bounded_all (init := init) (tgt := tgt) art accepted noGround request legal start
    resolved row arity bound admissible
    (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim)
    (fun req _ _ _ _ _ wf => (decls.no_request req wf).elim) small ?_ ?_
  · intro n tr world why failure
    have quiet : ClosedSource.Quiet input.rt.world (Spec.start mod entry input.args input.rt) :=
      ClosedSource.Quiet.mk legal.trace rfl trivial (accepted_start accepted).2
    have stop := ClosedSource.atTime (π := Spec.stickyRcPolicy .bits32) (oracle := src)
      decls quiet n
    rw [failure] at stop
    exact stop
  · intro m n r mid order adapted resolution
    have resolvedN : resolveHostsIn (.lists CallGuard.strict) n = .ok hosts := by
      rwa [order.output, resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolution
    have runtimeN : RuntimeOnly n := by
      obtain ⟨_, _, moduleEq⟩ := eliminateDirectSelfCalls_module_eq order.elim
      unfold RuntimeOnly at runtime
      rw [order.output, moduleEq] at runtime
      exact runtime
    intro c trap i s t _ step
    exact growing_of_runtime adapted resolvedN runtimeN step

end FirTalos.Linking.Headroom

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract FirTalos.HostedSteps

/-- A program whose imports are all runtime operations has no external
declaration, also when it has constants: publishing a cache is a runtime
operation. Its source runs keep the world and fault only with an empty
prefix. This is the premise `closed` of
`binaryArtifactRefines_of_hostedRefinement` for every such program, and it
contains the case without imports. -/
theorem closed_of_runtime {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32}
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (runtime : RuntimeOnly h.artifact.symbolic)
    {input : SourceInput} {u : SourceBehavior}
    (run : SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input u) :
    ClosedOutcome input.rt.world u ∨ u = .goesWrong #[] := by
  cases ClosedSource.outcome (RuntimeOnly.internal h runtime) (accepted_start accepted).2 run with
  | returns | diverges => exact .inl rfl
  | fault => exact .inr rfl

/-- A module without imports is a special case. -/
theorem runtimeOnly_of_bare {s : Fir.Wasm.Module} (bare : s.imports = #[]) : RuntimeOnly s := by
  unfold RuntimeOnly
  rw [bare]
  simp

end FirTalos.Linking
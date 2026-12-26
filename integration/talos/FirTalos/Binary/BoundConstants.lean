import FirTalos.Binary.ExternalEntry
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
open private regular_row from FirTalos.HostedProtocolRegular
open private ground_step from FirTalos.HostedSimpleGround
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

end FirTalos.Linking.Headroom

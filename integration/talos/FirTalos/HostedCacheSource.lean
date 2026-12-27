import FirTalos.HostedCacheProgress
import FirTalos.HostedNullaryContract

/-!
# Source behavior and result relation for one cached scalar export

The source cache is authoritative on both first evaluation and later calls.
This module records the corresponding source termination and represents its
cache contents in the order used by the hosted instance projection.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace Fir.Compiler.Primitives
open private nullary_start owned_nullary_return_frame from FirTalos.HostedScalarNullary
open private finish_nullary persist_immediate from FirTalos.HostedNullaryContract
open private concreteOfScalar from Fir.Compiler.EmptyStart

variable {mod : Spec.Module} {entry : Name} {entries : Array Name} {decl : Spec.Decl}
  {t : ScalarType} {input : SourceInput} {init : TargetInit} {tables : ClosureTables}
  {oracle : Spec.ExternalOracle .bits32}

private theorem concrete_scalar_related (am : AddrMap)
    (s : Spec.ScalarValue .bits32) :
    SpecValueRel am (concreteOfScalar s) (.scalar s) := by
  cases s <;> constructor

private theorem same_scalar_right {h k : Spec.Heap .bits32}
    {s : Spec.ScalarValue .bits32} {v : Spec.Value .bits32}
    (same : Same h k (.scalar s) v) : v = .scalar s := by
  cases same
  rfl

private def normalizedGlobals (entry : Name) (v : Spec.Value .bits32)
    (globals : List (Name × Spec.Value .bits32)) : List (Name × Spec.Value .bits32) :=
  (entry, v) :: globals.filter (fun p => decide (p.1 ≠ entry))

private def normalizedCaches (entry : Name) (c : ConcreteValue)
    (caches : List (Name × ConcreteValue)) : List (Name × ConcreteValue) :=
  (entry, c) :: caches.filter (fun p => decide (p.1 ≠ entry))

private def normalizedCacheState (state : InstanceState) (entry : Name)
    (c : ConcreteValue) : InstanceState :=
  {state with caches := normalizedCaches entry c state.caches}

private def cachedScalarState (state : InstanceState) (entry : Name)
    (s : Spec.ScalarValue .bits32) : InstanceState :=
  normalizedCacheState state entry (concreteOfScalar s)

private theorem cacheRel_cons_filter
    {am : AddrMap} {globals : List (Name × Spec.Value .bits32)}
    {caches : List (Name × ConcreteValue)} {name : Name}
    (rel : CachesRel am globals caches) :
    CachesRel am
      (globals.filter (fun p => decide (p.1 ≠ name)))
      (caches.filter (fun p => decide (p.1 ≠ name))) := by
  induction globals generalizing caches with
  | nil =>
      cases caches with
      | nil => simp [CachesRel, Contract.ListRel]
      | cons c cs =>
          have impossible := rel.1
          simp at impossible
  | cons g gs ih =>
      cases caches with
      | nil =>
          have impossible := rel.1
          simp at impossible
      | cons c cs =>
          have heads : c.1 = g.1 ∧ SpecValueRel am c.2 g.2 := by
            have h := rel.2 0 (by simp) (by simp)
            change c.1 = g.1 ∧ SpecValueRel am c.2 g.2 at h
            exact h
          have tails : CachesRel am gs cs := by
            refine ⟨?_, ?_⟩
            · simpa using (Nat.succ.inj rel.1)
            · intro i hg hc
              have hg' : i + 1 < (g :: gs).length := by simp [hg]
              have hc' : i + 1 < (c :: cs).length := by simp [hc]
              simpa using rel.2 (i + 1) hg' hc'
          by_cases keep : g.1 ≠ name
          · have same : c.1 ≠ name := by
              intro bad
              apply keep
              calc g.1 = c.1 := heads.1.symm
                   _ = name := bad
            have tailFiltered := ih tails
            simp [keep, same]
            refine ⟨by simpa using tailFiltered.1, ?_⟩
            intro i hg hc
            cases i with
            | zero => simpa using heads
            | succ i =>
                have hg' : i < (gs.filter (fun p => decide (p.1 ≠ name))).length := by
                  simpa [normalizedGlobals] using hg
                have hc' : i < (cs.filter (fun p => decide (p.1 ≠ name))).length := by
                  simpa [normalizedCaches] using hc
                exact tailFiltered.2 i hg' hc'
          · have same : c.1 = name := by
              have : g.1 = name := by simpa using keep
              calc c.1 = g.1 := heads.1
                   _ = name := this
            have tailFiltered := ih tails
            simp [keep, same]
            exact tailFiltered

private theorem cacheRel_normalized
    {am : AddrMap} {globals : List (Name × Spec.Value .bits32)}
    {caches : List (Name × ConcreteValue)} {name : Name}
    {v : Spec.Value .bits32} {c : ConcreteValue}
    (rel : CachesRel am globals caches)
    (value : SpecValueRel am c v) :
    CachesRel am (normalizedGlobals name v globals) (normalizedCaches name c caches) := by
  have filtered := cacheRel_cons_filter (name := name) rel
  refine ⟨?_, ?_⟩
  · change Nat.succ (globals.filter (fun p => decide (p.1 ≠ name))).length =
        Nat.succ (caches.filter (fun p => decide (p.1 ≠ name))).length
    exact congrArg Nat.succ filtered.1
  intro i hg hc
  cases i with
  | zero =>
      change name = name ∧ SpecValueRel am c v
      exact ⟨rfl, value⟩
  | succ i =>
      have filtered := cacheRel_cons_filter (name := name) rel
      have hg' : i < (globals.filter (fun p => decide (p.1 ≠ name))).length := by
        simpa [normalizedGlobals] using hg
      have hc' : i < (caches.filter (fun p => decide (p.1 ≠ name))).length := by
        simpa [normalizedCaches] using hc
      simpa only [normalizedGlobals, normalizedCaches, List.getElem_cons_succ] using
        filtered.2 i hg' hc'

private theorem normalized_mem_original
    {globals : List (Name × Spec.Value .bits32)} {name : Name}
    {v : Spec.Value .bits32} (hit : globals.lookup name = some v)
    {p : Name × Spec.Value .bits32} (member : p ∈ normalizedGlobals name v globals) :
    p ∈ globals := by
  have selected : (name, v) ∈ globals := by
    obtain ⟨left, right, eq, _⟩ := List.lookup_eq_some_iff.mp hit
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  simp only [normalizedGlobals, List.mem_cons] at member
  rcases member with head | tail
  · cases head
    exact selected
  · exact (List.mem_filter.mp tail).1

private theorem normalize_owned
    {rt : Spec.Runtime .bits32} {v : Spec.Value .bits32} {mode : Spec.ResultMode}
    {base : List Spec.Location} {name : Name}
    (owned : Spec.Owned mod ⟨.ret v mode, [], rt⟩ [] Spec.noSlots base)
    (keep : ∀ p ∈ normalizedGlobals name v rt.globals, p ∈ rt.globals) :
    Spec.Owned mod
      ⟨.ret v mode, [], {rt with globals := normalizedGlobals name v rt.globals}⟩
      [] Spec.noSlots base := by
  refine ⟨owned.aligned, ?_⟩
  refine { owned.heap with global := ?_ }
  intro p hp l points
  exact owned.heap.global p (keep p hp) l points

private theorem normalize_genuine
    {rt : Spec.Runtime .bits32} {v : Spec.Value .bits32} {name : Name}
    (old : GenuineCaches mod oracle rt)
    (fresh : Genuine mod oracle rt.heap name v) :
    GenuineCaches mod oracle
      {rt with globals := normalizedGlobals name v rt.globals} := by
  intro p member
  simp only [normalizedGlobals, List.mem_cons, List.mem_filter] at member
  rcases member with head | ⟨member, _⟩
  · cases head
    simpa using fresh
  · exact old p member

private theorem lookup_cache_rel
    {am : AddrMap} {globals : List (Name × Spec.Value .bits32)}
    {caches : List (Name × ConcreteValue)} {name : Name} {v : Spec.Value .bits32}
    (rel : CachesRel am globals caches) (hit : globals.lookup name = some v) :
    ∃ c, caches.lookup name = some c ∧ SpecValueRel am c v := by
  induction globals generalizing caches with
  | nil => simp at hit
  | cons g gs ih =>
      cases caches with
      | nil =>
          have impossible := rel.1
          simp at impossible
      | cons c cs =>
          have headRel : c.1 = g.1 ∧ SpecValueRel am c.2 g.2 := by
            have h := rel.2 0 (by simp) (by simp)
            change c.1 = g.1 ∧ SpecValueRel am c.2 g.2 at h
            exact h
          have tailRel : CachesRel am gs cs := by
            refine ⟨by simpa using Nat.succ.inj rel.1, ?_⟩
            intro i h₁ h₂
            have h₁' : i + 1 < (g :: gs).length := by simp [h₁]
            have h₂' : i + 1 < (c :: cs).length := by simp [h₂]
            simpa using rel.2 (i + 1) h₁' h₂'
          by_cases key : g.1 = name
          · have test : (name == g.1) = true := Name.beq_iff_eq.mpr key.symm
            have valueEq : g.2 = v := by
              rw [List.lookup_cons, test] at hit
              exact Option.some.inj hit
            subst v
            have targetKey : (name == c.1) = true := by
              exact Name.beq_iff_eq.mpr (key.symm.trans headRel.1.symm)
            exact ⟨c.2, by rw [List.lookup_cons, targetKey], headRel.2⟩
          · have test : (name == g.1) = false := by
              apply Bool.eq_false_iff.mpr
              intro equal
              have nameEq : name = g.1 :=
                (Name.beq_iff_eq (m := name) (n := g.1)).mp equal
              exact key nameEq.symm
            have tailHit : gs.lookup name = some v := by
              rw [List.lookup_cons, test] at hit
              exact hit
            obtain ⟨cv, hc, hv⟩ := ih tailRel tailHit
            have targetTest : (name == c.1) = false := by
              apply Bool.eq_false_iff.mpr
              intro equal
              have nameEq : name = c.1 :=
                (Name.beq_iff_eq (m := name) (n := c.1)).mp equal
              have gEq : name = g.1 := nameEq.trans headRel.1
              exact key gEq.symm
            exact ⟨cv, by rw [List.lookup_cons, targetTest]; exact hc, hv⟩

private theorem lookup_none_cache_rel
    {am : AddrMap} {globals : List (Name × Spec.Value .bits32)}
    {caches : List (Name × ConcreteValue)} {name : Name}
    (rel : CachesRel am globals caches) (miss : globals.lookup name = none) :
    caches.lookup name = none := by
  induction globals generalizing caches with
  | nil =>
      cases caches with
      | nil => rfl
      | cons c cs =>
          have impossible := rel.1
          simp at impossible
  | cons g gs ih =>
      cases caches with
      | nil =>
          have impossible := rel.1
          simp at impossible
      | cons c cs =>
          have heads : c.1 = g.1 ∧ SpecValueRel am c.2 g.2 := by
            have h := rel.2 0 (by simp) (by simp)
            change c.1 = g.1 ∧ SpecValueRel am c.2 g.2 at h
            exact h
          have tails : CachesRel am gs cs := by
            refine ⟨by simpa using Nat.succ.inj rel.1, ?_⟩
            intro i h₁ h₂
            have h₁' : i + 1 < (g :: gs).length := by simp [h₁]
            have h₂' : i + 1 < (c :: cs).length := by simp [h₂]
            simpa using rel.2 (i + 1) h₁' h₂'
          have test : (name == g.1) = false := by
            cases h : (name == g.1) with
            | false => rfl
            | true =>
                rw [List.lookup_cons, h] at miss
                cases miss
          have targetTest : (name == c.1) = false := by
            apply Bool.eq_false_iff.mpr
            intro equal
            have nameEq : name = c.1 :=
              (Name.beq_iff_eq (m := name) (n := c.1)).mp equal
            have gEq : name = g.1 := nameEq.trans heads.1
            have testTrue : (name == g.1) = true := Name.beq_iff_eq.mpr gEq
            rw [testTrue] at test
            cases test
          have tailMiss : gs.lookup name = none := by
            rw [List.lookup_cons, test] at miss
            exact miss
          rw [List.lookup_cons, targetTest]
          exact ih tails tailMiss

private theorem sourceHit_start
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true)
    (argsEmpty : input.args = #[])
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (hit : input.rt.globals.lookup entry = some v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
        .inr ⟨.ret v, [], input.rt⟩ := by
  have params : decl.params = #[] := by simpa using nullary
  have first : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 1 = .inr ⟨.call entry #[],[],input.rt⟩ := by
    simp [Spec.atTime, Spec.step, Spec.advance, Spec.start, Spec.initNext,
      (accepted_start accepted).2, argsEmpty,
      Bind.bind, Except.bind, pure, Except.pure]
  have hitStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.call entry #[],[],input.rt⟩ = .inr ⟨.ret v,[],input.rt⟩ := by
    simp [Spec.step, Spec.advance, Spec.invoke, found, params, scalar, lazy, hit,
      Spec.bindParams, Spec.need, Spec.ensure, Bind.bind, Except.bind,
      pure, Except.pure]
  rw [Spec.atTime, first]
  exact hitStep

private theorem finish_scalar_hit
    (fresh : input.rt.trace = #[])
    {s : Spec.ScalarValue .bits32}
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 = .inr ⟨.ret (.scalar s), [], input.rt⟩) :
    SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
      (.terminates #[] input.rt.world ⟨input.rt, .scalar s, .owned, input.base⟩) := by
  have observe : ∃ obs, Spec.observe input.rt.heap (.scalar s) = .ok obs := by
    simp [Spec.observe, Spec.observeAt]
  obtain ⟨obs, seen⟩ := observe
  have done : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret (.scalar s), [], input.rt⟩ = .inl (.terminates #[] input.rt.world obs) := by
    simp [Spec.step, Spec.advance, fresh, seen, Bind.bind, Except.bind, pure, Except.pure]
  refine ⟨fresh, .terminates #[] input.rt.world obs,
    .finite (n := 2 + 1) (by rw [Spec.atTime, reached]; exact done),
    2, .scalar s, .owned, input.rt, reached, done, ?_⟩
  simp [Spec.publicTrace]

private theorem owned_with_new_scalar_cache
    {s : Spec.ScalarValue .bits32} {rt : Spec.Runtime .bits32}
    (owned : Spec.Owned mod ⟨.ret (.scalar s), [], rt⟩ [] Spec.noSlots input.base) :
    Spec.Owned mod
      ⟨.ret (.scalar s), [], {rt with globals := (entry, .scalar s) :: rt.globals}⟩
      [] Spec.noSlots input.base := by
  refine ⟨owned.aligned, ?_⟩
  refine { owned.heap with global := ?_ }
  intro p member l points
  simp only [List.mem_cons] at member
  rcases member with head | member
  · cases head
    simp [Spec.pointsTo, Spec.Value.loc?] at points
  · exact owned.heap.global p member l points

private theorem cacheScalar_genuine
    {s : Spec.ScalarValue .bits32} {rt : Spec.Runtime .bits32}
    (fresh : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry
      ⟨#[], [], rt⟩ (.terminates #[] rt.world
        ⟨{rt with globals := (entry, .scalar s) :: rt.globals}, .scalar s, .owned, []⟩))
    (heapWF : Spec.HeapWF mod rt
      (Spec.Roots.arguments {owned := input.base} mod entry input.args))
    (old : GenuineCaches mod oracle rt) (miss : rt.globals.lookup entry = none) :
    Genuine mod oracle rt.heap entry (.scalar s) := by
  refine .run miss heapWF old fresh ?_
  exact .scalar s

private theorem cached_scalar_result_relation
    {am : AddrMap} {c : ConcreteValue} {s : Spec.ScalarValue .bits32}
    {rt : Spec.Runtime .bits32} {sourceRt : Spec.Runtime .bits32}
    (related : StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs)
    (cacheRel : CachesRel am
      (normalizedGlobals entry (.scalar s) rt.globals)
      (normalizedCaches entry c init.state.caches))
    (hit : rt.globals.lookup entry = some (.scalar s))
    (owned : Spec.Owned mod ⟨.ret (.scalar s), [], rt⟩ [] Spec.noSlots input.base)
    (genuine : GenuineCaches mod oracle rt)
    (fresh : Genuine mod oracle rt.heap entry (.scalar s))
    (heapEq : rt.heap = input.rt.heap)
    (sourceHeapEq : sourceRt.heap = rt.heap)
    (sourceWorldEq : sourceRt.world = rt.world)
    (runtimeTraceEq : rt.trace = sourceRt.trace)
    (sourceTraceEq : sourceRt.trace = #[])
    (value : SpecValueRel am c (.scalar s)) :
    ResultRel mod oracle (HeapRel tables)
      ⟨⟨{init.state with caches := normalizedCaches entry c init.state.caches}, c⟩,
        init.hostAddrs⟩
      ⟨sourceRt, .scalar s, .owned, input.base⟩ := by
  let normalizedRt : Spec.Runtime .bits32 :=
    {rt with globals := normalizedGlobals entry (.scalar s) rt.globals}
  have ownNorm : Spec.Owned mod ⟨.ret (.scalar s), [], normalizedRt⟩ [] Spec.noSlots input.base := by
    apply normalize_owned owned (fun p hp => normalized_mem_original hit hp)
  have state : StateRel (HeapRel tables) am normalizedRt
      {init.state with caches := normalizedCaches entry c init.state.caches}
      input.base init.hostAddrs := by
    refine ⟨?_, cacheRel, related.host⟩
    simpa [normalizedRt, heapEq] using related.heap
  have genuineNorm : GenuineCaches mod oracle normalizedRt := by
    exact normalize_genuine genuine fresh
  refine ⟨normalizedRt, .scalar s, input.base, am, state, value, ?_, ?_, ownNorm,
    genuineNorm, ?_, ?_⟩
  · calc
      normalizedRt.world = rt.world := rfl
      _ = sourceRt.world := sourceWorldEq.symm
  · simpa [normalizedRt] using runtimeTraceEq.trans sourceTraceEq
  · simpa [normalizedRt, sourceHeapEq] using
      (Same.scalar s : Same sourceRt.heap rt.heap (.scalar s) (.scalar s))
  · refine ⟨rfl, ?_⟩
    intro i hi hj
    have root : input.base[i] ∈
        (Spec.State.roots ⟨.ret (.scalar s), [], normalizedRt⟩ mod
          (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)).owned ++
        (Spec.State.roots ⟨.ret (.scalar s), [], normalizedRt⟩ mod
          (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)).borrowed := by
      change input.base[i] ∈ input.base ++ []
      exact List.mem_append_left _ (List.getElem_mem (l := input.base) hi)
    have same := Same.of_live ownNorm.heap (ownNorm.heap.rootsLive _ root)
    simpa [normalizedRt, sourceHeapEq] using same

private theorem finish_scalar_cache_miss
    {call : SourceInput} {n : Nat} {s : Spec.ScalarValue .bits32}
    (fresh : call.rt.trace = #[])
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry call.args call.rt) n =
        .inr ⟨.ret (.scalar s), [.cache entry], call.rt⟩) :
    SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry call
      (.terminates #[] call.rt.world
        ⟨{call.rt with globals := (entry, .scalar s) :: call.rt.globals},
          .scalar s, .owned, call.base⟩) := by
  let cachedRt : Spec.Runtime .bits32 :=
    {call.rt with globals := (entry, .scalar s) :: call.rt.globals}
  have immediate : (.scalar s : Spec.Value .bits32).loc? = none := by
    simp [Spec.Value.loc?]
  have persist := (persist_immediate immediate call.rt.heap).1
  have seen : Spec.observe call.rt.heap (.scalar s) = .ok (.scalar s) := by
    simp [Spec.observe, Spec.observeAt]
  have pop : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry call.args call.rt) (n + 1) =
        .inr ⟨.ret (.scalar s), [], cachedRt⟩ := by
    rw [Spec.atTime, reached]
    simp [Spec.step, Spec.advance, Spec.cache, cachedRt, persist,
      Bind.bind, Except.bind, pure, Except.pure]
  have done : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret (.scalar s), [], cachedRt⟩ =
        .inl (.terminates #[] call.rt.world (.scalar s)) := by
    simp [Spec.step, Spec.advance, cachedRt, fresh, seen,
      Bind.bind, Except.bind, pure, Except.pure]
  refine ⟨fresh, .terminates #[] call.rt.world (.scalar s),
    .finite (n := n + 2) (by rw [Spec.atTime, pop]; exact done),
    n + 1, .scalar s, .owned, cachedRt, pop, done, ?_⟩
  simp [Spec.publicTrace, cachedRt]

private theorem legal_nullary_args_empty
    {art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry}
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle
      (HeapRel tables) HostedAbiMatches art.abi input)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params.isEmpty = true) : input.args = #[] := by
  obtain ⟨d, lookup, args⟩ := legal.args.params
  rw [found] at lookup
  cases lookup
  have params : decl.params = #[] := by simpa using nullary
  have lengthEq := args.length
  simpa [params] using lengthEq.symm

private theorem final_cache_genuine
    {s : Spec.ScalarValue .bits32}
    (old : GenuineCaches mod oracle input.rt)
    (fresh : Genuine mod oracle input.rt.heap entry (.scalar s)) :
    GenuineCaches mod oracle
      {input.rt with globals := (entry, .scalar s) :: input.rt.globals} := by
  intro p member
  simp only [List.mem_cons] at member
  rcases member with head | tail
  · cases head
    exact fresh
  · exact old p tail

/-- On a source cache miss, the scalar body reaches the source cache frame,
then the cached export terminates with its newly filled singleton slot. The
result relation uses the same address map as the arbitrary related start and
keeps the instance memory unchanged. -/
theorem ScalarProgram.cachedSingleSlotMiss
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (code : decl.value = .code body)
    (chain : ScalarBody body count)
    (nullary : decl.params.isEmpty = true)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (eager : (mod.metaOf entry).eager = false)
    (oneSlot : cacheDeclarations art.artifact.symbolic =
      [(entry, (scalarKind t).abiKind)])
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle
      (HeapRel tables) HostedAbiMatches art.abi input)
    (start : RelatedStart (HeapRel tables) art input init)
    (miss : input.rt.globals.lookup entry = none) :
    ∃ am s k codeBody,
      s.type = t ∧
      StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs ∧
      ScalarBody codeBody k ∧ decl.value = .code codeBody ∧
      instanceSlots art.artifact = [entry] ∧
      input.rt.globals.lookup entry = none ∧ init.state.caches.lookup entry = none ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (2 + k + 1) =
          .inr ⟨.ret (.scalar s), [.cache entry], input.rt⟩ ∧
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
        (.terminates #[] input.rt.world
          ⟨{input.rt with globals := (entry, .scalar s) :: input.rt.globals},
            .scalar s, .owned, input.base⟩) ∧
      ResultRel mod oracle (HeapRel tables)
        ⟨⟨cachedScalarState init.state entry s, concreteOfScalar s⟩, init.hostAddrs⟩
        ⟨{input.rt with globals := (entry, .scalar s) :: input.rt.globals},
          .scalar s, .owned, input.base⟩ := by
  obtain ⟨world, am, related, argsRel⟩ := start
  have argsEmpty := legal_nullary_args_empty legal found nullary
  have targetMiss := lookup_none_cache_rel related.caches miss
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted.tier1 legal.args legal.owned admissible
  have entered0 := cachedEntry_start oracle accepted found nullary code scalar lazy eager miss
  have entered : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
        .inr ⟨.code {result := some (.scalar t)} body, [.cache entry], input.rt⟩ := by
    simpa [argsEmpty] using entered0
  obtain ⟨s, typeEq, sourceAt⟩ := chain.evaluateScalar evidence entered rfl
  let emptyInput : SourceInput := ⟨#[], [], input.rt⟩
  have emptyAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry emptyInput.args emptyInput.rt) (2 + count + 1) =
        .inr ⟨.ret (.scalar s), [.cache entry], input.rt⟩ := by
    simpa [emptyInput, argsEmpty] using sourceAt
  have sourceEmpty := finish_scalar_cache_miss (call := emptyInput)
    (by simpa [emptyInput] using legal.trace) emptyAt
  have source := finish_scalar_cache_miss (call := input) legal.trace sourceAt
  have preOwned := owned_nullary_return_frame evidence (accepted_start accepted).2 argsEmpty
    found nullary (Or.inr rfl) sourceAt rfl
  have owned := owned_with_new_scalar_cache (entry := entry) preOwned
  have fresh := cacheScalar_genuine (entry := entry) sourceEmpty legal.heapWF legal.caches miss
  have allCaches := final_cache_genuine legal.caches fresh
  have valueRel := concrete_scalar_related am s
  have cacheRel := cacheRel_normalized (name := entry) related.caches valueRel
  have resultRel := cached_scalar_result_relation
    (related := related)
    (cacheRel := by simpa [normalizedGlobals] using cacheRel)
    (hit := by simp)
    (owned := owned) (genuine := allCaches) (fresh := fresh)
    (heapEq := rfl) (sourceHeapEq := rfl) (sourceWorldEq := rfl)
    (runtimeTraceEq := rfl) (sourceTraceEq := by simpa using legal.trace)
    (value := valueRel)
  have slots : instanceSlots art.artifact = [entry] := by
    simp [instanceSlots, oneSlot]
  refine ⟨am, s, count, body, typeEq, related, chain, code, slots, miss, targetMiss,
    sourceAt, source, ?_⟩
  simpa [ResultRel, cachedScalarState, normalizedCacheState] using resultRel

/-- On a source cache hit, provenance of the filled source cache proves its
scalar type. The paired target slot is read unchanged and the call preserves
the caller's concrete instance state. -/
theorem ScalarProgram.cachedSingleSlotHit
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (code : decl.value = .code body)
    (chain : ScalarBody body count)
    (nullary : decl.params.isEmpty = true)
    (scalar : ImpureType.ofExpr? decl.type = some (.scalar t))
    (lazy : (mod.metaOf entry).initClass = .closedLazy)
    (eager : (mod.metaOf entry).eager = false)
    (oneSlot : cacheDeclarations art.artifact.symbolic =
      [(entry, (scalarKind t).abiKind)])
    (legal : LegalInput mod entry (instanceSlots art.artifact) oracle
      (HeapRel tables) HostedAbiMatches art.abi input)
    (start : RelatedStart (HeapRel tables) art input init)
    (hit : input.rt.globals.lookup entry = some cached) :
    ∃ am s c,
      s.type = t ∧ cached = .scalar s ∧
      StateRel (HeapRel tables) am input.rt init.state input.base init.hostAddrs ∧
      SpecValueRel am c (.scalar s) ∧ init.state.caches.lookup entry = some c ∧
      instanceSlots art.artifact = [entry] ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) 2 =
          .inr ⟨.ret (.scalar s), [], input.rt⟩ ∧
      SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input
        (.terminates #[] input.rt.world ⟨input.rt, .scalar s, .owned, input.base⟩) ∧
      ResultRel mod oracle (HeapRel tables)
        ⟨⟨normalizedCacheState init.state entry c, c⟩, init.hostAddrs⟩
        ⟨input.rt, .scalar s, .owned, input.base⟩ := by
  obtain ⟨world, am, related, argsRel⟩ := start
  have argsEmpty := legal_nullary_args_empty legal found nullary
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted.tier1 legal.args legal.owned admissible
  obtain ⟨c, targetHit, valueRel⟩ := lookup_cache_rel related.caches hit
  obtain ⟨left, right, eq, _⟩ := List.lookup_eq_some_iff.mp hit
  have cachedMember : (entry, cached) ∈ input.rt.globals := by
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  have cachedGenuine := legal.caches (entry, cached) cachedMember
  cases cachedGenuine with
  | run priorMiss priorHeapWF priorCaches priorBehavior same =>
      obtain ⟨s, returnedEq, typeEq⟩ :=
        chain.cachedReturnType accepted found nullary code scalar lazy eager priorMiss priorBehavior
      have sameScalar := by
        rw [returnedEq] at same
        simpa using same
      have cachedEq := same_scalar_right sameScalar
      have valueRel' : SpecValueRel am c (.scalar s) := by
        simpa [cachedEq] using valueRel
      have fresh : Genuine mod oracle input.rt.heap entry (.scalar s) := by
        apply Genuine.run priorMiss priorHeapWF priorCaches priorBehavior
        rw [returnedEq]
        exact .scalar s
      have sourceHit : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) 2 =
            .inr ⟨.ret (.scalar s), [], input.rt⟩ := by
        apply sourceHit_start accepted found nullary argsEmpty scalar lazy
        simpa [cachedEq] using hit
      have source := finish_scalar_hit legal.trace sourceHit
      have owned := owned_scalar_return evidence sourceHit rfl rfl
      have cacheRel := cacheRel_normalized (name := entry) related.caches valueRel'
      have slots : instanceSlots art.artifact = [entry] := by
        simp [instanceSlots, oneSlot]
      have resultRel := cached_scalar_result_relation
        (related := related)
        (cacheRel := by simpa [normalizedGlobals] using cacheRel)
        (hit := by simpa [cachedEq] using hit)
        (owned := owned) (genuine := legal.caches) (fresh := fresh)
        (heapEq := rfl) (sourceHeapEq := rfl) (sourceWorldEq := rfl)
        (runtimeTraceEq := rfl) (sourceTraceEq := by simpa using legal.trace)
        (value := valueRel')
      refine ⟨am, s, c, typeEq, cachedEq, related, valueRel', targetHit, slots,
        sourceHit, source, ?_⟩
      simpa [ResultRel, normalizedCacheState] using resultRel

end FirTalos.HostedSteps

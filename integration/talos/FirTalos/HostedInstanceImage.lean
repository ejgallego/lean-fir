module

public import FirTalos.HostedCacheView
public import FirTalos.HostedCacheValues
public import FirTalos.HostedCacheAdvance
public import FirTalos.HostedReturn
public import FirTalos.ConcreteReuseCapacityCacheCorrectness
import all FirTalos.ConcreteReuseCapacityCacheCorrectness

/-!
# Physical cache slots and the hosted instance

Each initializer has two Wasm globals and a corresponding typed host slot.
The slots account for the declared part of a returned instance. Input entries
outside the module survive in their original order, including duplicates.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete
open FirTalos.HostedSteps (readDeclaredCaches readDeclaredCachesFrom)
open private cacheDeclarations_names from FirTalos.ConcreteReuseCapacityCacheCorrectness

theorem cacheDeclarationNames (art : HostedArtifact) :
    (cacheDeclarations art.symbolic).map Prod.fst = art.symbolic.initializers.toList :=
  cacheDeclarations_names (fun member =>
    Fir.Wasm.initializerResultKind_of_validateModule
      (FirTalos.Correctness.adapt_source_valid art.adaptedFromSource) member)

theorem cacheDeclarationNames_unique (art : HostedArtifact) :
    ((cacheDeclarations art.symbolic).map Prod.fst).Nodup := by
  rw [cacheDeclarationNames art]
  exact (listAllUnique_eq_true_iff_nodup _).mp
    (Fir.Wasm.initializerNamesUnique_of_validateModule
      (FirTalos.Correctness.adapt_source_valid art.adaptedFromSource))

private def declaredView (ds : List (Name × Fir.Wasm.AbiKind))
    (gs : List (Name × Spec.Value .bits32)) : List (Name × Spec.Value .bits32) :=
  ds.filterMap fun d => (gs.lookup d.1).map fun value => (d.1, value)

/-- Physical slot evidence for every declared global. -/
structure SlotImage (ds : List (Name × Fir.Wasm.AbiKind)) (am : AddrMap)
    (gs : List (Name × Spec.Value .bits32)) (store : Wasm.Store Host) : Prop where
  atSlot : ∀ i n k, ds[i]? = some (n, k) →
    (gs.lookup n = none ∧ EmptySlot store n i k) ∨
      ∃ v c, gs.lookup n = some v ∧ SpecValueRel am c v ∧
        PublishedSlot store n i k c

private theorem declaredView_subset
    (ds : List (Name × Fir.Wasm.AbiKind)) (gs : List (Name × Spec.Value .bits32)) :
    declaredView ds gs ⊆ gs := by
  intro item member
  obtain ⟨d, dmem, mapEq⟩ := List.mem_filterMap.mp member
  cases found : gs.lookup d.1 with
  | none => simp [found] at mapEq
  | some value =>
      have itemEq : item = (d.1, value) := by
        simpa [declaredView, found] using mapEq.symm
      obtain ⟨left, right, pairEq, _⟩ := List.lookup_eq_some_iff.mp found
      rw [itemEq, pairEq]
      exact List.mem_append_right _ List.mem_cons_self

private theorem readDeclaredCachesFrom_rel
    {ds : List (Name × Fir.Wasm.AbiKind)} {am : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {store : Wasm.Store Host}
    (offset : Nat)
    (atSlot : ∀ i n k, ds[i]? = some (n, k) →
      (gs.lookup n = none ∧ EmptySlot store n (offset + i) k) ∨
        ∃ v c, gs.lookup n = some v ∧ SpecValueRel am c v ∧
          PublishedSlot store n (offset + i) k c) :
    CachesRel am (declaredView ds gs) (readDeclaredCachesFrom ds store offset) := by
  induction ds generalizing offset with
  | nil => simp [CachesRel, Contract.ListRel, declaredView, readDeclaredCachesFrom]
  | cons head rest ih =>
      rcases head with ⟨name, kind⟩
      have headSlot := atSlot 0 name kind (by simp)
      have coldFlag (cold : EmptySlot store name offset kind) :
          store.globals.globals[2 * offset]? = some (.i32 0) := by
        simpa using cold.flag
      have tailSlot : ∀ i n k, rest[i]? = some (n, k) →
          (gs.lookup n = none ∧ EmptySlot store n (offset + 1 + i) k) ∨
            ∃ v c, gs.lookup n = some v ∧ SpecValueRel am c v ∧
              PublishedSlot store n (offset + 1 + i) k c := by
        intro i n k selected
        have shifted := atSlot (i + 1) n k (by simpa using selected)
        have indices : offset + (i + 1) = offset + 1 + i := by omega
        rw [indices] at shifted
        exact shifted
      have tailRel := ih (offset + 1) tailSlot
      rcases headSlot with ⟨absent, cold⟩ | ⟨v, c, present, related, warm⟩
      · simpa [CachesRel, Contract.ListRel, declaredView, readDeclaredCachesFrom,
          absent, coldFlag cold] using tailRel
      · have decoded : returnedLane (physicalOfLane c.toLaneValue) = some c :=
          returnedLane_physical c
        have warmFlag : store.globals.globals[2 * offset]? = some (.i32 1) := by
          simpa using warm.flag
        have warmValue : store.globals.globals[2 * offset + 1]? =
            some (physicalOfLane c.toLaneValue) := by
          simpa using warm.value
        have sourceHead : declaredView ((name, kind) :: rest) gs =
            (name, v) :: declaredView rest gs := by
          simp [declaredView, present]
        have targetHead : readDeclaredCachesFrom ((name, kind) :: rest) store offset =
            (name, c) :: readDeclaredCachesFrom rest store (offset + 1) := by
          simp [readDeclaredCachesFrom, warmFlag, warmValue, decoded]
        rw [sourceHead, targetHead]
        change Contract.ListRel
          (fun g c => c.1 = g.1 ∧ SpecValueRel am c.2 g.2)
          ((name, v) :: declaredView rest gs)
          ((name, c) :: readDeclaredCachesFrom rest store (offset + 1)) at ⊢
        change Contract.ListRel
          (fun g c => c.1 = g.1 ∧ SpecValueRel am c.2 g.2)
          (declaredView rest gs) (readDeclaredCachesFrom rest store (offset + 1)) at tailRel
        constructor
        · simp [tailRel.1]
        · intro i sourceBound targetBound
          cases i with
          | zero =>
              exact ⟨rfl, related⟩
          | succ i =>
              have sourceTail : i < (declaredView rest gs).length := by
                simpa using sourceBound
              have targetTail : i < (readDeclaredCachesFrom rest store (offset + 1)).length := by
                simpa using targetBound
              simpa only [List.getElem_cons_succ] using
                tailRel.2 i sourceTail targetTail

private theorem declaredView_lookup_sound
    (ds : List (Name × Fir.Wasm.AbiKind)) (gs : List (Name × Spec.Value .bits32))
    {name : Name} {value : Spec.Value .bits32}
    (found : (declaredView ds gs).lookup name = some value) :
    gs.lookup name = some value := by
  induction ds with
  | nil => simp [declaredView] at found
  | cons head rest ih =>
      rcases head with ⟨key, kind⟩
      by_cases same : key = name
      · subst key
        cases source : gs.lookup name with
        | none =>
            have viewEq : declaredView ((name, kind) :: rest) gs = declaredView rest gs := by
              simp [declaredView, source]
            rw [viewEq] at found
            have sourceHit := ih found
            rw [source] at sourceHit
            cases sourceHit
        | some sourceValue =>
            have viewEq : declaredView ((name, kind) :: rest) gs =
                (name, sourceValue) :: declaredView rest gs := by
              simp [declaredView, source]
            rw [viewEq] at found
            have sameBool : (name == name) = true := beq_self_eq_true _
            simp only [List.lookup, sameBool] at found
            cases found
            rfl
      · cases source : gs.lookup key with
        | none =>
            have viewEq : declaredView ((key, kind) :: rest) gs = declaredView rest gs := by
              simp [declaredView, source]
            rw [viewEq] at found
            exact ih found
        | some sourceValue =>
            have viewEq : declaredView ((key, kind) :: rest) gs =
                (key, sourceValue) :: declaredView rest gs := by
              simp [declaredView, source]
            rw [viewEq] at found
            have differentBool : (name == key) = false :=
              Bool.eq_false_iff.mpr (fun eq => same (beq_iff_eq.mp eq).symm)
            simp only [List.lookup, differentBool] at found
            exact ih found

private theorem declaredView_lookup
    (ds : List (Name × Fir.Wasm.AbiKind)) (gs : List (Name × Spec.Value .bits32))
    {name : Name} (member : name ∈ ds.map Prod.fst) :
    (declaredView ds gs).lookup name = gs.lookup name := by
  induction ds with
  | nil => cases member
  | cons head rest ih =>
      rcases head with ⟨key, kind⟩
      simp only [List.map_cons, List.mem_cons] at member
      rcases member with same | later
      · subst key
        cases found : gs.lookup name with
        | some value =>
            have viewEq : declaredView ((name, kind) :: rest) gs =
                (name, value) :: declaredView rest gs := by simp [declaredView, found]
            rw [viewEq]
            simp [List.lookup]
        | none =>
            have tailNone : (declaredView rest gs).lookup name = none := by
              cases tailHit : (declaredView rest gs).lookup name with
              | none => rfl
              | some value =>
                  have sourceHit := declaredView_lookup_sound rest gs tailHit
                  rw [found] at sourceHit
                  cases sourceHit
            have viewEq : declaredView ((name, kind) :: rest) gs = declaredView rest gs := by
              simp [declaredView, found]
            rw [viewEq, tailNone]
      · by_cases same : key = name
        · subst key
          cases found : gs.lookup name with
          | some value =>
              have viewEq : declaredView ((name, kind) :: rest) gs =
                  (name, value) :: declaredView rest gs := by simp [declaredView, found]
              rw [viewEq]
              simp [List.lookup]
          | none =>
              have tailNone : (declaredView rest gs).lookup name = none := by
                cases tailHit : (declaredView rest gs).lookup name with
                | none => rfl
                | some value =>
                    have sourceHit := declaredView_lookup_sound rest gs tailHit
                    rw [found] at sourceHit
                    cases sourceHit
              have viewEq : declaredView ((name, kind) :: rest) gs = declaredView rest gs := by
                simp [declaredView, found]
              rw [viewEq, tailNone]
        · cases found : gs.lookup key with
          | none =>
              have viewEq : declaredView ((key, kind) :: rest) gs = declaredView rest gs := by
                simp [declaredView, found]
              rw [viewEq, ih later]
          | some value =>
              have viewEq : declaredView ((key, kind) :: rest) gs =
                  (key, value) :: declaredView rest gs := by simp [declaredView, found]
              rw [viewEq]
              have differentBool : (name == key) = false :=
                Bool.eq_false_iff.mpr (fun eq => same (beq_iff_eq.mp eq).symm)
              simp only [List.lookup, differentBool]
              exact ih later

private theorem lookup_append_of_fresh
    {α : Type} {name : Name}
    (left right : List (Name × α))
    (fresh : ∀ p ∈ right, p.1 ≠ name) :
    (left ++ right).lookup name = left.lookup name := by
  induction left with
  | nil =>
      cases found : right.lookup name with
      | none => simp [found]
      | some value =>
          obtain ⟨pref, suffix, eq, _⟩ := List.lookup_eq_some_iff.mp found
          have mem : (name, value) ∈ right := by
            rw [eq]
            exact List.mem_append_right _ List.mem_cons_self
          exact (fresh (name, value) mem rfl).elim
  | cons head rest ih =>
      by_cases same : head.1 = name
      · have sameBool : (name == head.1) = true := beq_iff_eq.mpr same.symm
        simp [List.lookup, sameBool]
      · have differentBool : (name == head.1) = false :=
          Bool.eq_false_iff.mpr (fun eq => same (beq_iff_eq.mp eq).symm)
        simp [List.lookup, differentBool, ih]

private theorem cachesRel_append
    {am : AddrMap} {g₁ g₂ : List (Name × Spec.Value .bits32)}
    {c₁ c₂ : List (Name × ConcreteValue)}
    (first : CachesRel am g₁ c₁) (second : CachesRel am g₂ c₂) :
    CachesRel am (g₁ ++ g₂) (c₁ ++ c₂) := by
  change Contract.ListRel (fun g c => c.1 = g.1 ∧ SpecValueRel am c.2 g.2) g₁ c₁ at first
  change Contract.ListRel (fun g c => c.1 = g.1 ∧ SpecValueRel am c.2 g.2) g₂ c₂ at second
  change Contract.ListRel (fun g c => c.1 = g.1 ∧ SpecValueRel am c.2 g.2)
    (g₁ ++ g₂) (c₁ ++ c₂)
  have lengths₁ : g₁.length = c₁.length := first.1
  have lengths₂ : g₂.length = c₂.length := second.1
  constructor
  · simp only [List.length_append, lengths₁, lengths₂]
  · intro i hg hc
    simp only [List.length_append] at hg hc
    by_cases before : i < g₁.length
    · have hcBefore : i < c₁.length := by omega
      simpa only [List.getElem_append_left before, List.getElem_append_left hcBefore] using
        first.2 i before hcBefore
    · have after : g₁.length ≤ i := Nat.le_of_not_gt before
      have hcAfter : c₁.length ≤ i := by omega
      have hgTail : i - g₁.length < g₂.length := by omega
      have hcTail : i - c₁.length < c₂.length := by omega
      have offsetEq : i - c₁.length = i - g₁.length := by omega
      have hcTail' : i - g₁.length < c₂.length := by simpa [offsetEq] using hcTail
      simpa only [List.getElem_append_right after, List.getElem_append_right hcAfter,
        offsetEq] using second.2 (i - g₁.length) hgTail hcTail'

/-- A per-slot image converts the physical cache projection into the source
cache view needed by return and cached-call consumers. -/
theorem cacheView_of_slotImage
    {art : HostedArtifact} {init : TargetInit} {store : Wasm.Store Host}
    {am : AddrMap} {gs : List (Name × Spec.Value .bits32)}
    {ds : List (Name × Fir.Wasm.AbiKind)}
    (declarations : ds = cacheDeclarations art.symbolic)
    (image : SlotImage ds am gs store)
    (passthrough : ∃ us, us ⊆ gs ∧
      (∀ u ∈ us, u.1 ∉ instanceSlots art) ∧
      CachesRel am us
        (init.state.caches.filter fun c => decide (c.1 ∉ instanceSlots art))) :
    CacheView (instanceSlots art) am gs (readInstance art init store) := by
  obtain ⟨us, usSubset, usFresh, usRel⟩ := passthrough
  let declared := declaredView ds gs
  let targetDeclared := readDeclaredCaches ds store
  let visible := declared ++ us
  have slots : instanceSlots art = ds.map Prod.fst := by
    simp [instanceSlots, declarations]
  have declaredRel : CachesRel am declared targetDeclared := by
    unfold targetDeclared readDeclaredCaches
    exact readDeclaredCachesFrom_rel 0 (by
      intro i n k selected
      have h := image.atSlot i n k selected
      simpa using h)
  have targetEq : readInstance art init store =
      targetDeclared ++ init.state.caches.filter
        (fun c => decide (c.1 ∉ instanceSlots art)) := by
    have filterEq : init.state.caches.filter
        (fun c => decide (c.1 ∉ instanceSlots art)) =
        init.state.caches.filter (fun c => decide (c.1 ∉ ds.map Prod.fst)) := by
      induction init.state.caches with
      | nil => rfl
      | cons cache rest ih =>
          simp only [List.filter_cons]
          have predicates : decide (cache.1 ∉ instanceSlots art) =
              decide (cache.1 ∉ ds.map Prod.fst) := by rw [slots]
          rw [predicates, ih]
    change readDeclaredCaches (cacheDeclarations art.symbolic) store ++
        init.state.caches.filter
          (fun c => decide (c.1 ∉ (cacheDeclarations art.symbolic).map Prod.fst)) =
      readDeclaredCaches ds store ++ init.state.caches.filter
        (fun c => decide (c.1 ∉ instanceSlots art))
    rw [← declarations, ← filterEq]
  refine ⟨visible, ?_, ?_, ?_⟩
  · intro item member
    simp only [visible, List.mem_append] at member
    rcases member with inDeclared | inOther
    · exact declaredView_subset ds gs inDeclared
    · exact usSubset inOther
  · intro name member
    have memberDs : name ∈ ds.map Prod.fst := by simpa [slots] using member
    change (declared ++ us).lookup name = gs.lookup name
    rw [lookup_append_of_fresh declared us (by
      intro u uMem equal
      have declaredName : u.1 ∈ instanceSlots art := by
        rw [slots]
        simpa [equal] using memberDs
      exact usFresh u uMem declaredName), declaredView_lookup ds gs memberDs]
  · rw [targetEq]
    exact cachesRel_append declaredRel usRel

/-- The exact source and target cache relations are monotone under a heap
address-map extension. -/
private theorem cachesRel_mono
    {am am' : AddrMap} {gs : List (Name × Spec.Value .bits32)}
    {cs : List (Name × ConcreteValue)} (rel : CachesRel am gs cs)
    (ext : am.Extends am') : CachesRel am' gs cs := by
  change Contract.ListRel (fun g c => c.1 = g.1 ∧ SpecValueRel am c.2 g.2) gs cs at rel
  change Contract.ListRel (fun g c => c.1 = g.1 ∧ SpecValueRel am' c.2 g.2) gs cs
  refine ⟨rel.1, ?_⟩
  intro i hg hc
  obtain ⟨sameName, related⟩ := rel.2 i hg hc
  exact ⟨sameName, related.mono ext⟩

/-- Filtering both sides of a cache relation by the same name predicate keeps
the relation, including arbitrary duplicate and out-of-module cache names. -/
private theorem cachesRel_filter_names
    {am : AddrMap} {globals : List (Name × Spec.Value .bits32)}
    {caches : List (Name × ConcreteValue)} (keep : Name → Bool)
    (rel : CachesRel am globals caches) :
    CachesRel am (globals.filter fun p => keep p.1)
      (caches.filter fun p => keep p.1) := by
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
            · simpa using Nat.succ.inj rel.1
            · intro i hg hc
              have hg' : i + 1 < (g :: gs).length := by simp [hg]
              have hc' : i + 1 < (c :: cs).length := by simp [hc]
              simpa using rel.2 (i + 1) hg' hc'
          have sameKeep : keep c.1 = keep g.1 := by rw [heads.1]
          by_cases selected : keep g.1 = true
          · have tailRel := ih tails
            simp only [List.filter_cons, selected, sameKeep]
            refine ⟨by simpa using tailRel.1, ?_⟩
            intro i hg hc
            cases i with
            | zero => simpa using heads
            | succ i =>
                have hg' : i < (gs.filter fun p => keep p.1).length := by simpa using hg
                have hc' : i < (cs.filter fun p => keep p.1).length := by simpa using hc
                exact tailRel.2 i hg' hc'
          · have dropped : keep c.1 = false := by
              rw [sameKeep]
              cases h : keep g.1 <;> simp_all
            have tailRel := ih tails
            simp only [List.filter_cons, selected, dropped]
            exact tailRel

/-- A store frame preserves every fact observed by `EmptySlot` and
`PublishedSlot`. The failure flag is required to stay clear as well. -/
structure CacheStoreFrame (before after : Wasm.Store Host) : Prop where
  wasmGlobals : after.globals = before.globals
  runtimeGlobals : after.host.runtime.globals = before.host.runtime.globals
  healthy : after.host.failure? = none

/-- Slot images survive an address-map extension and changes to unrelated
store fields. -/
theorem SlotImage.frame
    {ds : List (Name × Fir.Wasm.AbiKind)} {am am' : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {before after : Wasm.Store Host}
    (image : SlotImage ds am gs before) (ext : am.Extends am')
    (frame : CacheStoreFrame before after) : SlotImage ds am' gs after := by
  refine ⟨?_⟩
  intro i name kind selected
  rcases image.atSlot i name kind selected with ⟨absent, cold⟩ | ⟨v, c, present, related, warm⟩
  · left
    refine ⟨absent, ?_⟩
    refine ⟨?_, ?_, ?_, frame.healthy⟩
    · rw [frame.wasmGlobals]
      exact cold.flag
    · rw [frame.wasmGlobals]
      exact cold.value
    · rw [frame.runtimeGlobals]
      exact cold.empty
  · right
    refine ⟨v, c, present, related.mono ext, ?_⟩
    refine ⟨?_, ?_, ?_, frame.healthy⟩
    · rw [frame.wasmGlobals]
      exact warm.flag
    · rw [frame.wasmGlobals]
      exact warm.value
    · rw [frame.runtimeGlobals]
      exact warm.read

/-- The complete instance cache image consists of the generated physical
slots and the caller cache entries outside this module. -/
structure InstanceImage (art : HostedArtifact) (init : TargetInit) (am : AddrMap)
    (gs : List (Name × Spec.Value .bits32)) (store : Wasm.Store Host) : Prop where
  slots : SlotImage (cacheDeclarations art.symbolic) am gs store
  typed : CacheValues (cacheDeclarations art.symbolic) gs
  passthrough : ∃ us : List (Name × Spec.Value .bits32), us ⊆ gs ∧
    (∀ u ∈ us, u.1 ∉ instanceSlots art) ∧
    CachesRel am us
      (init.state.caches.filter fun c => decide (c.1 ∉ instanceSlots art))

/-- An image presents the actual `readInstance` projection as a source cache
view. -/
theorem InstanceImage.view
    {art : HostedArtifact} {init : TargetInit} {am : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {store : Wasm.Store Host}
    (image : InstanceImage art init am gs store) :
    CacheView (instanceSlots art) am gs (readInstance art init store) :=
  cacheView_of_slotImage rfl image.slots image.passthrough

/-- A source relation for the caller's complete initial cache list supplies
the exact out-of-module passthrough list, even when it is empty or contains
arbitrarily ordered external names. -/
theorem InstanceImage.start
    {art : HostedArtifact} {init : TargetInit} {am : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {store : Wasm.Store Host}
    (initial : CachesRel am gs init.state.caches)
    (typed : CacheValues (cacheDeclarations art.symbolic) gs)
    (slots : SlotImage (cacheDeclarations art.symbolic) am gs store) :
    InstanceImage art init am gs store := by
  refine ⟨slots, typed, ?_⟩
  let keep : Name → Bool := fun name => decide (name ∉ instanceSlots art)
  refine ⟨gs.filter fun p => keep p.1, ?_, ?_, ?_⟩
  · intro item member
    exact (List.mem_filter.mp member).1
  · intro item member
    simpa [keep] using (List.mem_filter.mp member).2
  · simpa [keep] using cachesRel_filter_names keep initial

/-- A whole-store frame transports the complete cache image to a state with
the same physical and typed cache globals. -/
theorem InstanceImage.frame
    {art : HostedArtifact} {init : TargetInit} {am am' : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {before after : Wasm.Store Host}
    (image : InstanceImage art init am gs before) (ext : am.Extends am')
    (frame : CacheStoreFrame before after) : InstanceImage art init am' gs after := by
  refine ⟨image.slots.frame ext frame, image.typed, ?_⟩
  obtain ⟨us, subset, outside, related⟩ := image.passthrough
  exact ⟨us, subset, outside, cachesRel_mono related ext⟩

/-- Equal declaration names in two selected slots force equal indices and
equal ABI kinds whenever the cache declaration name list is unique. -/
private theorem cacheDeclarationSlot_unique
    {ds : List (Name × Fir.Wasm.AbiKind)}
    (names : (ds.map Prod.fst).Nodup)
    {slot i : Nat} {name other : Name} {kind otherKind : Fir.Wasm.AbiKind}
    (selected : ds[slot]? = some (name, kind))
    (otherSelected : ds[i]? = some (other, otherKind))
    (sameName : other = name) : i = slot ∧ otherKind = kind := by
  have selectedName : (ds.map Prod.fst)[slot]? = some name := by
    simp only [List.getElem?_map, selected, Option.map_some]
  have otherName : (ds.map Prod.fst)[i]? = some other := by
    simp only [List.getElem?_map, otherSelected, Option.map_some]
  have indices : slot = i := by
    apply (List.Nodup.getElem?_inj
      (List.getElem?_eq_some_iff.mp selectedName).1 names).mp
    rw [selectedName, otherName, sameName]
  have pairEq : (name, kind) = (other, otherKind) := by
    apply Option.some.inj
    rw [← selected, indices, otherSelected]
  exact ⟨indices.symm, (congrArg Prod.snd pairEq).symm⟩

/-- Publish one declaration while preserving all other cache slots. Validated
initializer uniqueness isolates its physical slot from every other entry. -/
theorem SlotImage.publish
    {art : HostedArtifact} {am am' : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {before after : Wasm.Store Host}
    {name : Name} {kind : Fir.Wasm.AbiKind} {slot : Nat}
    {v : Spec.Value .bits32} {c : ConcreteValue}
    (image : SlotImage (cacheDeclarations art.symbolic) am gs before)
    (ext : am.Extends am')
    (selected : (cacheDeclarations art.symbolic)[slot]? = some (name, kind))
    (related : SpecValueRel am' c v)
    (published : PublishedSlot after name slot kind c)
    (physicalFrame : ∀ i, i ≠ slot →
      after.globals.globals[2 * i]? = before.globals.globals[2 * i]? ∧
      after.globals.globals[2 * i + 1]? = before.globals.globals[2 * i + 1]?)
    (runtimeFrame : ∀ other, other ≠ name →
      after.host.runtime.globals.find? other = before.host.runtime.globals.find? other)
    (healthy : after.host.failure? = none) :
    SlotImage (cacheDeclarations art.symbolic) am' ((name, v) :: gs) after := by
  have namesUnique := cacheDeclarationNames_unique art
  refine ⟨?_⟩
  intro i other otherKind otherSelected
  by_cases isSlot : i = slot
  · subst i
    have samePair : (name, kind) = (other, otherKind) :=
      Option.some.inj (selected.symm.trans otherSelected)
    have otherEq : other = name := (congrArg Prod.fst samePair).symm
    have kindEq : otherKind = kind := (congrArg Prod.snd samePair).symm
    subst other
    subst otherKind
    right
    exact ⟨v, c, by simp, related, published⟩
  · have otherNe : other ≠ name := by
      intro same
      obtain ⟨indexEq, _⟩ := cacheDeclarationSlot_unique namesUnique selected
        otherSelected same
      exact isSlot indexEq
    have lookupSame : ((name, v) :: gs).lookup other = gs.lookup other := by
      have different : (other == name) = false := beq_eq_false_iff_ne.mpr otherNe
      simp [List.lookup, different]
    rcases image.atSlot i other otherKind otherSelected with
      ⟨absent, cold⟩ | ⟨oldValue, oldConcrete, present, oldRelated, warm⟩
    · left
      refine ⟨by simpa [lookupSame] using absent, ?_⟩
      obtain ⟨flag, value⟩ := physicalFrame i isSlot
      refine ⟨?_, ?_, ?_, healthy⟩
      · rw [flag]
        exact cold.flag
      · rw [value]
        exact cold.value
      · rw [runtimeFrame other otherNe]
        exact cold.empty
    · right
      refine ⟨oldValue, oldConcrete, by simpa [lookupSame] using present,
        oldRelated.mono ext, ?_⟩
      obtain ⟨flag, value⟩ := physicalFrame i isSlot
      refine ⟨?_, ?_, ?_, healthy⟩
      · rw [flag]
        exact warm.flag
      · rw [value]
        exact warm.value
      · have readFrame : after.host.runtime.globals.read other otherKind =
            before.host.runtime.globals.read other otherKind := by
          unfold ConcreteGlobals.read
          rw [runtimeFrame other otherNe]
        exact readFrame.trans warm.read

/-- Publishing a new slot preserves all existing passthrough entries because
the new source global belongs to this module's declared slot list. -/
theorem InstanceImage.publish
    {art : HostedArtifact} {init : TargetInit} {am am' : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {before after : Wasm.Store Host}
    {name : Name} {kind : Fir.Wasm.AbiKind} {slot : Nat}
    {v : Spec.Value .bits32} {c : ConcreteValue}
    (image : InstanceImage art init am gs before) (ext : am.Extends am')
    (selected : (cacheDeclarations art.symbolic)[slot]? = some (name, kind))
    (related : SpecValueRel am' c v) (payload : CachePayload am' kind c v)
    (published : PublishedSlot after name slot kind c)
    (physicalFrame : ∀ i, i ≠ slot →
      after.globals.globals[2 * i]? = before.globals.globals[2 * i]? ∧
      after.globals.globals[2 * i + 1]? = before.globals.globals[2 * i + 1]?)
    (runtimeFrame : ∀ other, other ≠ name →
      after.host.runtime.globals.find? other = before.host.runtime.globals.find? other)
    (healthy : after.host.failure? = none) :
    InstanceImage art init am' ((name, v) :: gs) after := by
  obtain ⟨us, subset, outside, passthroughRel⟩ := image.passthrough
  refine ⟨image.slots.publish ext selected related published physicalFrame
    runtimeFrame healthy, image.typed.publish (List.mem_of_getElem? selected)
      (cacheDeclarationNames_unique art) payload, ?_⟩
  refine ⟨us, ?_, outside, cachesRel_mono passthroughRel ext⟩
  intro item member
  exact List.mem_cons_of_mem _ (subset member)

open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete

/-- Heap replacement changes no physical cache global and no typed host cache
global. It clears a pending host failure, as required by `CacheStoreFrame`. -/
theorem InstanceImage.replaceHeap
    {art : HostedArtifact} {init : TargetInit} {am am' : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {store : Wasm.Store Host}
    (image : InstanceImage art init am gs store) (ext : am.Extends am')
    (mem : MemoryState) :
    InstanceImage art init am' gs (replaceHeap store mem) := by
  exact image.frame ext ⟨rfl, rfl, rfl⟩

/-- The actual external-call poststate updates only the runtime heap, world,
and trace. Both cache tables remain statically framed. -/
theorem InstanceImage.frame_external
    {art : HostedArtifact} {init : TargetInit} {am am' : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {store : Wasm.Store Host}
    (image : InstanceImage art init am gs store) (ext : am.Extends am')
    (request : ConcreteExternalRequest) (response : ConcreteExternalResponse) :
    InstanceImage art init am' gs
      (replaceRuntime store (store.host.runtime.applyExternalResponse request response)) := by
  apply image.frame ext
  constructor <;>
    simp [replaceRuntime, clearFailure, ConcreteRuntimeState.applyExternalResponse]

/-- A successful checked global read identifies the complete typed slot,
without assuming that the table was created by a particular initializer. -/
theorem ConcreteGlobals.find?_slot_name
    {globals : ConcreteGlobals} {name : Name} {slot : ConcreteGlobalSlot}
    (found : globals.find? name = some slot) : slot.name = name := by
  induction globals with
  | nil => simp [ConcreteGlobals.find?] at found
  | cons head rest ih =>
      by_cases same : head.name = name
      · have headEq : head = slot := by
          apply Option.some.inj
          simpa [ConcreteGlobals.find?, same] using found
        simpa [headEq] using same
      · exact ih (by simpa [ConcreteGlobals.find?, same] using found)

private theorem abiKind_eq_of_beq {left right : AbiKind}
    (same : (left == right) = true) : left = right := by
  cases left <;> cases right <;> first | rfl | contradiction

theorem ConcreteGlobals.read_success_inv
    {globals : ConcreteGlobals} {name : Name} {kind : AbiKind} {lane : LaneValue}
    (read : globals.read name kind = .ok lane) :
    ∃ slot, globals.find? name = some slot ∧ slot.name = name ∧
      slot.kind = kind ∧ slot.value? = some lane := by
  cases found : globals.find? name with
  | none => simp [ConcreteGlobals.read, found] at read
  | some slot =>
      cases kindOK : slot.kind == kind with
      | false => simp [ConcreteGlobals.read, found, kindOK, Bind.bind, Except.bind,
          pure, Except.pure] at read
      | true =>
          have slotKind : slot.kind = kind := abiKind_eq_of_beq kindOK
          cases value : slot.value? with
          | none => simp [ConcreteGlobals.read, found, kindOK, value] at read
          | some actual =>
              have actualEq : actual = lane := by
                have read' : (Except.ok actual : Except ConcreteError LaneValue) =
                    Except.ok lane := by
                  simpa [ConcreteGlobals.read, found, kindOK, value,
                    Bind.bind, Except.bind, pure, Except.pure] using read
                exact Except.ok.inj read'
              exact ⟨slot, rfl, ConcreteGlobals.find?_slot_name found, slotKind,
                by rw [value, actualEq]⟩

/-- A published slot's `read` field is enough to recover the exact initialized
host entry, not merely the existence of some slot at the requested name. -/
theorem PublishedSlot.runtimeSlot
    {store : Wasm.Store Host} {name : Name} {slot : Nat}
    {kind : AbiKind} {c : ConcreteValue}
    (published : PublishedSlot store name slot kind c) :
    store.host.runtime.globals.find? name =
      some { name := name, kind := kind, value? := some c.toLaneValue } := by
  obtain ⟨actual, found, actualName, actualKind, actualValue⟩ :=
    ConcreteGlobals.read_success_inv published.read
  rw [found]
  congr 1
  cases actual
  simp_all

/-- A declared source hit selects an actual published physical slot whose
concrete value is related to the source value. -/
theorem SlotImage.slot_hit
    {ds : List (Name × AbiKind)} {am : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {store : Wasm.Store Host}
    {slot : Nat} {name : Name} {kind : AbiKind} {v : Spec.Value .bits32}
    (image : SlotImage ds am gs store)
    (selected : ds[slot]? = some (name, kind))
    (found : gs.lookup name = some v) :
    ∃ c, SpecValueRel am c v ∧ PublishedSlot store name slot kind c := by
  rcases image.atSlot slot name kind selected with ⟨absent, cold⟩ | ⟨actual, c, present, related, warm⟩
  · rw [absent] at found
    cases found
  · have same : actual = v := Option.some.inj (present.symm.trans found)
    subst actual
    exact ⟨c, related, warm⟩

/-- A declared source miss selects the exact cold physical slot. -/
theorem SlotImage.slot_miss
    {ds : List (Name × AbiKind)} {am : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {store : Wasm.Store Host}
    {slot : Nat} {name : Name} {kind : AbiKind}
    (image : SlotImage ds am gs store)
    (selected : ds[slot]? = some (name, kind))
    (absent : gs.lookup name = none) : EmptySlot store name slot kind := by
  rcases image.atSlot slot name kind selected with ⟨_, cold⟩ | ⟨v, c, present, _, warm⟩
  · exact cold
  · rw [absent] at present
    cases present

/-- Instance-level form used by the cached-call case. -/
theorem InstanceImage.slot_hit
    {art : HostedArtifact} {init : TargetInit} {am : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {store : Wasm.Store Host}
    {slot : Nat} {name : Name} {kind : AbiKind} {v : Spec.Value .bits32}
    (image : InstanceImage art init am gs store)
    (selected : (cacheDeclarations art.symbolic)[slot]? = some (name, kind))
    (found : gs.lookup name = some v) :
    ∃ c, SpecValueRel am c v ∧ PublishedSlot store name slot kind c :=
  image.slots.slot_hit selected found

/-- Instance-level source miss exposes the exact unpublished slot. -/
theorem InstanceImage.slot_miss
    {art : HostedArtifact} {init : TargetInit} {am : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {store : Wasm.Store Host}
    {slot : Nat} {name : Name} {kind : AbiKind}
    (image : InstanceImage art init am gs store)
    (selected : (cacheDeclarations art.symbolic)[slot]? = some (name, kind))
    (absent : gs.lookup name = none) : EmptySlot store name slot kind :=
  image.slots.slot_miss selected absent

end FirTalos.HostedSteps

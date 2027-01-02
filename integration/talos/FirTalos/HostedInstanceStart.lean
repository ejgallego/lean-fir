module

public import FirTalos.HostedInstanceImage
import all FirTalos.HostedCacheSource

/-!
# Initializing arbitrary hosted caches

Initialize each physical slot from the related input list. The fold preserves
previous writes, so a later declaration sees the untouched cold slot and a
previously initialized declaration keeps its exact value.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete
open FirTalos.HostedSteps (initializeCacheSlot)
open FirTalos.HostedSteps (initializeCacheSlots)
open private lookup_cache_rel lookup_none_cache_rel from FirTalos.HostedCacheSource

theorem cacheDeclarations_entryStore_empty
    (art : HostedArtifact) (init : Fir.Compiler.Contract.TargetInit)
    (externals : Fir.Wasm.Concrete.ConcreteExternalImpl)
    (i : Nat) (name : Name) (kind : AbiKind)
    (found : (cacheDeclarations art.symbolic)[i]? = some (name, kind)) :
    EmptySlot (entryStore art init externals) name i kind := by
  have valid := FirTalos.Correctness.adapt_source_valid art.adaptedFromSource
  have checked : FirTalos.Concrete.LazyCacheValidationFacts art.symbolic := {
    initializerUnique := Fir.Wasm.initializerNamesUnique_of_validateModule valid
    signatures := fun member =>
      Fir.Wasm.initializerResultKind_of_validateModule valid member }
  have namesAt : ((cacheDeclarations art.symbolic).map Prod.fst)[i]? = some name := by
    simpa using congrArg (Option.map Prod.fst) found
  have initializerAtList : art.symbolic.initializers.toList[i]? = some name := by
    rw [← cacheDeclarationNames art]
    exact namesAt
  have initializerAt : art.symbolic.initializers[i]? = some name := by
    simpa using initializerAtList
  obtain ⟨_, _, adaptedLayout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout art.adaptedFromSource
  have targetGlobals : art.adapted.wasmModule.globals = FirTalos.globalDecls art.symbolic := by
    rw [adaptedLayout]
  obtain ⟨_, signature, flagKind, valueKind⟩ :=
    (FirTalos.Concrete.LazyCacheValidationFacts.layout checked).slot initializerAt
  have flag : (entryStore art init externals).globals.globals[2 * i]? = some (.i32 0) := by
    simpa [entryStore, FirTalos.Concrete.initialStore] using
      (FirTalos.Concrete.initialStore_cacheFlag_zero targetGlobals flagKind)
  obtain ⟨physical, value⟩ :=
    FirTalos.Concrete.initialStore_cacheValue_present targetGlobals valueKind
  have value : (entryStore art init externals).globals.globals[2 * i + 1]? = some physical := by
    simpa [entryStore, FirTalos.Concrete.initialStore] using value
  have member : (name, kind) ∈ cacheDeclarations art.symbolic :=
    List.mem_of_getElem? found
  have namesUnique : ((cacheDeclarations art.symbolic).map Prod.fst).Nodup :=
    cacheDeclarationNames_unique art
  have hostGlobals :
      (FirTalos.Concrete.initialHost art.symbolic externals).runtime.globals =
        Fir.Wasm.Concrete.ConcreteGlobals.declare (cacheDeclarations art.symbolic) := rfl
  have hostNamesUnique :
      (((FirTalos.Concrete.initialHost art.symbolic externals).runtime.globals.staticLayout).map
        Prod.fst).Nodup := by
    rw [hostGlobals]
    simpa using namesUnique
  have hostMember :
      (name, kind) ∈
        (FirTalos.Concrete.initialHost art.symbolic externals).runtime.globals.staticLayout := by
    rw [hostGlobals, Fir.Wasm.Concrete.ConcreteGlobals.staticLayout_declare]
    exact member
  obtain ⟨slot, hostFound, hostKind⟩ :=
    Fir.Wasm.Concrete.ConcreteGlobals.find?_of_staticLayout_mem
      (globals := (FirTalos.Concrete.initialHost art.symbolic externals).runtime.globals)
      hostNamesUnique hostMember
  have slotName : slot.name = name := ConcreteGlobals.find?_slot_name hostFound
  have slotEmpty : slot.value? = none := by
    rw [hostGlobals] at hostFound
    exact Fir.Wasm.Concrete.ConcreteGlobals.find_declare_uninitialized hostFound
  have slotEq : slot = { name := name, kind := kind, value? := none } := by
    cases slot
    simp_all
  refine ⟨flag, ?_, ?_, ?_⟩
  · exact ⟨physical, value⟩
  · change (FirTalos.Concrete.initialHost art.symbolic externals).runtime.globals.find?
      name = some { name := name, kind := kind, value? := none }
    rw [hostFound, slotEq]
  · simp [entryStore, FirTalos.Concrete.initialStore,
      FirTalos.Concrete.initialHost]

private structure OffsetSlotImage (ds : List (Name × AbiKind)) (am : AddrMap)
    (gs : List (Name × Spec.Value .bits32)) (offset : Nat)
    (store : Wasm.Store Host) : Prop where
  atSlot : ∀ i n k, ds[i]? = some (n, k) →
    (gs.lookup n = none ∧ EmptySlot store n (offset + i) k) ∨
      ∃ v c, gs.lookup n = some v ∧ SpecValueRel am c v ∧
        PublishedSlot store n (offset + i) k c

private theorem initializeCacheSlot_rewrite
    {store : Wasm.Store Host} {index : Nat} {name : Name} {kind : AbiKind}
    {c : ConcreteValue}
    (cold : EmptySlot store name index kind)
    (compatible : kind.valueType = c.toLaneValue.valueType) :
    ∃ newGlobals,
      store.host.runtime.globals.write name kind c.toLaneValue = .ok newGlobals ∧
      newGlobals.find? name = some { name := name, kind := kind, value? := some c.toLaneValue } ∧
      (∀ other, other ≠ name →
        newGlobals.find? other = store.host.runtime.globals.find? other) ∧
      initializeCacheSlot store index name kind c =
        writeWasmGlobal
          (writeWasmGlobal
            { store with host := { store.host with
              runtime := { store.host.runtime with globals := newGlobals } } }
            (2 * index + 1) (physicalOfLane c.toLaneValue))
          (2 * index) (.i32 1) := by
  obtain ⟨newGlobals, write, updated, frame⟩ :=
    ConcreteGlobals.write_of_find cold.empty (by rfl)
  have decoded := decodePhysicalLane_physicalOfConcreteValue compatible
  refine ⟨newGlobals, write, ?_, frame, ?_⟩
  · simpa [cold.empty] using updated
  · simp [initializeCacheSlot, decoded, write]

private theorem initializeCacheSlot_warm
    {store : Wasm.Store Host} {index : Nat} {name : Name} {kind : AbiKind}
    {c : ConcreteValue}
    (cold : EmptySlot store name index kind)
    (compatible : kind.valueType = c.toLaneValue.valueType) :
    PublishedSlot (initializeCacheSlot store index name kind c) name index kind c := by
  obtain ⟨newGlobals, write, hostFound, _frame, operation⟩ :=
    initializeCacheSlot_rewrite cold compatible
  let valueStore := writeWasmGlobal
    { store with host := { store.host with
      runtime := { store.host.runtime with globals := newGlobals } } }
    (2 * index + 1) (physicalOfLane c.toLaneValue)
  obtain ⟨oldValue, oldAt⟩ := cold.value
  have valueAt : valueStore.globals.globals[2 * index + 1]? =
      some (physicalOfLane c.toLaneValue) := by
    unfold valueStore
    apply writeWasmGlobal_get_self
    simpa using oldAt
  have flagAt : valueStore.globals.globals[2 * index]? = some (.i32 0) := by
    unfold valueStore
    rw [writeWasmGlobal_get_ne (by omega)]
    exact cold.flag
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [operation]
    exact writeWasmGlobal_get_self flagAt
  · obtain ⟨old, oldAt⟩ := cold.value
    rw [operation, writeWasmGlobal_get_ne (by omega)]
    exact valueAt
  · rw [operation]
    change newGlobals.read name kind = .ok c.toLaneValue
    exact ConcreteGlobals.read_of_find hostFound rfl rfl
  · rw [operation]
    exact cold.healthy

private theorem initializeCacheSlot_preserves_empty
    {store : Wasm.Store Host} {index otherIndex : Nat} {name otherName : Name}
    {kind otherKind : AbiKind} {c : ConcreteValue}
    (writtenCold : EmptySlot store name index kind)
    (otherCold : EmptySlot store otherName otherIndex otherKind)
    (nameNe : otherName ≠ name) (indexNe : otherIndex ≠ index)
    (compatible : kind.valueType = c.toLaneValue.valueType) :
    EmptySlot (initializeCacheSlot store index name kind c)
      otherName otherIndex otherKind := by
  obtain ⟨newGlobals, _write, _hostFound, frame, operation⟩ :=
    initializeCacheSlot_rewrite writtenCold compatible
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [operation, writeWasmGlobal_get_ne (by omega), writeWasmGlobal_get_ne (by omega)]
    exact otherCold.flag
  · obtain ⟨old, oldAt⟩ := otherCold.value
    refine ⟨old, ?_⟩
    rw [operation, writeWasmGlobal_get_ne (by omega), writeWasmGlobal_get_ne (by omega)]
    exact oldAt
  · rw [operation]
    exact (frame otherName nameNe).trans otherCold.empty
  · rw [operation]
    exact otherCold.healthy

private theorem globals_find_of_read
    {globals : ConcreteGlobals} {name : Name} {kind : AbiKind} {lane : LaneValue}
    (read : globals.read name kind = .ok lane) :
    ∃ slot, globals.find? name = some slot ∧ slot.kind = kind ∧
      slot.value? = some lane := by
  cases found : globals.find? name with
  | none => simp [ConcreteGlobals.read, found] at read
  | some slot =>
      cases kindCheck : (slot.kind == kind) with
      | false => simp [ConcreteGlobals.read, found, kindCheck, Bind.bind, Except.bind] at read
      | true =>
          cases value : slot.value? with
          | none => simp [ConcreteGlobals.read, found, kindCheck, value] at read
          | some current =>
              have valueEq : current = lane := by
                simpa [ConcreteGlobals.read, found, kindCheck, value,
                  pure, Except.pure] using read
              refine ⟨slot, rfl, ?_, ?_⟩
              · exact beq_iff_eq.mp kindCheck
              · simp [value, valueEq]

private theorem initializeCacheSlot_preserves_published
    {store : Wasm.Store Host} {index otherIndex : Nat} {name otherName : Name}
    {kind otherKind : AbiKind} {c other : ConcreteValue}
    (writtenCold : EmptySlot store name index kind)
    (otherWarm : PublishedSlot store otherName otherIndex otherKind other)
    (nameNe : otherName ≠ name) (indexNe : otherIndex ≠ index)
    (compatible : kind.valueType = c.toLaneValue.valueType) :
    PublishedSlot (initializeCacheSlot store index name kind c)
      otherName otherIndex otherKind other := by
  obtain ⟨newGlobals, _write, _hostFound, frame, operation⟩ :=
    initializeCacheSlot_rewrite writtenCold compatible
  obtain ⟨slot, otherFound, otherKindEq, otherValueEq⟩ :=
    globals_find_of_read otherWarm.read
  have hostFound : newGlobals.find? otherName = some slot :=
    (frame otherName nameNe).trans otherFound
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [operation, writeWasmGlobal_get_ne (by omega), writeWasmGlobal_get_ne (by omega)]
    exact otherWarm.flag
  · rw [operation, writeWasmGlobal_get_ne (by omega), writeWasmGlobal_get_ne (by omega)]
    exact otherWarm.value
  · rw [operation]
    exact ConcreteGlobals.read_of_find hostFound otherKindEq otherValueEq
  · rw [operation]
    exact otherWarm.healthy

private theorem initializeCacheSlots_preserves_empty
    {ds : List (Name × AbiKind)} {offset otherIndex : Nat}
    {store : Wasm.Store Host} {otherName : Name} {otherKind : AbiKind}
    {caches : List (Name × ConcreteValue)}
    (unique : (ds.map Prod.fst).Nodup)
    (trackedCold : EmptySlot store otherName otherIndex otherKind)
    (cold : ∀ i n k, ds[i]? = some (n, k) → EmptySlot store n (offset + i) k)
    (disjoint : ∀ i n k, ds[i]? = some (n, k) →
      n ≠ otherName ∧ offset + i ≠ otherIndex)
    (compatible : ∀ n k c, (n, k) ∈ ds → caches.lookup n = some c →
      k.valueType = c.toLaneValue.valueType) :
    EmptySlot (initializeCacheSlots store ds caches offset)
      otherName otherIndex otherKind := by
  induction ds generalizing offset store with
  | nil =>
      simpa [initializeCacheSlots] using trackedCold
  | cons head rest ih =>
      rcases head with ⟨name, kind⟩
      have uniqueParts : name ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
        simpa [List.nodup_cons] using unique
      have headCold : EmptySlot store name offset kind := by
        simpa using cold 0 name kind (by simp)
      have restColdBase : ∀ i n k, rest[i]? = some (n, k) →
          EmptySlot store n (offset + 1 + i) k := by
        intro i n k selected
        have original := cold (i + 1) n k (by simpa using selected)
        have offsetEq : offset + (i + 1) = offset + 1 + i := by omega
        rw [offsetEq] at original
        exact original
      have restDisjoint : ∀ i n k, rest[i]? = some (n, k) →
          n ≠ otherName ∧ offset + 1 + i ≠ otherIndex := by
        intro i n k selected
        have original := disjoint (i + 1) n k (by simpa using selected)
        have offsetEq : offset + (i + 1) = offset + 1 + i := by omega
        rw [offsetEq] at original
        exact original
      have restUnique : (rest.map Prod.fst).Nodup := uniqueParts.2
      by_cases failed : store.host.failure?.isSome
      · have impossible : store.host.failure? = none := trackedCold.healthy
        simp [impossible] at failed
      · have healthy : store.host.failure?.isSome = false := by
          cases failure : store.host.failure? <;> simp_all
        cases hit : caches.lookup name with
        | none =>
            have tail := ih restUnique trackedCold restColdBase restDisjoint
              (by
                intro n k c member cacheHit
                exact compatible n k c (List.mem_cons_of_mem _ member) cacheHit)
            simpa [initializeCacheSlots, healthy, hit] using tail
        | some value =>
            have headCompatible : kind.valueType = value.toLaneValue.valueType := by
              apply compatible name kind value
              · simp
              · exact hit
            let afterHead := initializeCacheSlot store offset name kind value
            have trackedAfter : EmptySlot afterHead otherName otherIndex otherKind :=
              initializeCacheSlot_preserves_empty headCold trackedCold
                (disjoint 0 name kind (by simp)).1.symm
                (disjoint 0 name kind (by simp)).2.symm
                headCompatible
            have restColdAfter : ∀ i n k, rest[i]? = some (n, k) →
                EmptySlot afterHead n (offset + 1 + i) k := by
              intro i n k selected
              have coldHere := restColdBase i n k selected
              have pairMember : (n, k) ∈ rest := List.mem_of_getElem? selected
              have nameMember : n ∈ rest.map Prod.fst :=
                List.mem_map.mpr ⟨(n, k), pairMember, rfl⟩
              have nameNe : n ≠ name := by
                intro equal
                apply uniqueParts.1
                simpa [equal] using nameMember
              have indexNe : offset + 1 + i ≠ offset := by omega
              exact initializeCacheSlot_preserves_empty headCold coldHere
                nameNe indexNe headCompatible
            have tail := ih restUnique trackedAfter restColdAfter restDisjoint
              (by
                intro n k c member cacheHit
                exact compatible n k c (List.mem_cons_of_mem _ member) cacheHit)
            simpa [initializeCacheSlots, healthy, hit, afterHead] using tail

private theorem initializeCacheSlots_preserves_published
    {ds : List (Name × AbiKind)} {offset otherIndex : Nat}
    {store : Wasm.Store Host} {otherName : Name} {otherKind : AbiKind}
    {other : ConcreteValue} {caches : List (Name × ConcreteValue)}
    (unique : (ds.map Prod.fst).Nodup)
    (trackedWarm : PublishedSlot store otherName otherIndex otherKind other)
    (cold : ∀ i n k, ds[i]? = some (n, k) → EmptySlot store n (offset + i) k)
    (disjoint : ∀ i n k, ds[i]? = some (n, k) →
      n ≠ otherName ∧ offset + i ≠ otherIndex)
    (compatible : ∀ n k c, (n, k) ∈ ds → caches.lookup n = some c →
      k.valueType = c.toLaneValue.valueType) :
    PublishedSlot (initializeCacheSlots store ds caches offset)
      otherName otherIndex otherKind other := by
  induction ds generalizing offset store with
  | nil =>
      simpa [initializeCacheSlots] using trackedWarm
  | cons head rest ih =>
      rcases head with ⟨name, kind⟩
      have uniqueParts : name ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
        simpa [List.nodup_cons] using unique
      have headCold : EmptySlot store name offset kind := by
        simpa using cold 0 name kind (by simp)
      have restColdBase : ∀ i n k, rest[i]? = some (n, k) →
          EmptySlot store n (offset + 1 + i) k := by
        intro i n k selected
        have original := cold (i + 1) n k (by simpa using selected)
        have offsetEq : offset + (i + 1) = offset + 1 + i := by omega
        rw [offsetEq] at original
        exact original
      have restDisjoint : ∀ i n k, rest[i]? = some (n, k) →
          n ≠ otherName ∧ offset + 1 + i ≠ otherIndex := by
        intro i n k selected
        have original := disjoint (i + 1) n k (by simpa using selected)
        have offsetEq : offset + (i + 1) = offset + 1 + i := by omega
        rw [offsetEq] at original
        exact original
      have restUnique : (rest.map Prod.fst).Nodup := uniqueParts.2
      by_cases failed : store.host.failure?.isSome
      · cases failure : store.host.failure? with
        | none => simp [failure] at failed
        | some value =>
            have impossible := trackedWarm.healthy.symm.trans failure
            cases impossible
      · have healthy : store.host.failure?.isSome = false := by
          simp [trackedWarm.healthy]
        cases hit : caches.lookup name with
        | none =>
            have tail := ih restUnique trackedWarm restColdBase restDisjoint
              (by
                intro n k c member cacheHit
                exact compatible n k c (List.mem_cons_of_mem _ member) cacheHit)
            simpa [initializeCacheSlots, healthy, hit] using tail
        | some value =>
            have headCompatible : kind.valueType = value.toLaneValue.valueType := by
              apply compatible name kind value
              · simp
              · exact hit
            let afterHead := initializeCacheSlot store offset name kind value
            have trackedAfter : PublishedSlot afterHead otherName otherIndex otherKind other :=
              initializeCacheSlot_preserves_published headCold trackedWarm
                (disjoint 0 name kind (by simp)).1.symm
                (disjoint 0 name kind (by simp)).2.symm headCompatible
            have restColdAfter : ∀ i n k, rest[i]? = some (n, k) →
                EmptySlot afterHead n (offset + 1 + i) k := by
              intro i n k selected
              have coldHere := restColdBase i n k selected
              have pairMember : (n, k) ∈ rest := List.mem_of_getElem? selected
              have nameMember : n ∈ rest.map Prod.fst :=
                List.mem_map.mpr ⟨(n, k), pairMember, rfl⟩
              have nameNe : n ≠ name := by
                intro equal
                apply uniqueParts.1
                simpa [equal] using nameMember
              have indexNe : offset + 1 + i ≠ offset := by omega
              exact initializeCacheSlot_preserves_empty headCold coldHere
                nameNe indexNe headCompatible
            have tail := ih restUnique trackedAfter restColdAfter restDisjoint
              (by
                intro n k c member cacheHit
                exact compatible n k c (List.mem_cons_of_mem _ member) cacheHit)
            simpa [initializeCacheSlots, healthy, hit, afterHead] using tail

private theorem initializeCacheSlots_offset_slotImage
    {ds : List (Name × AbiKind)} {am : AddrMap}
    {gs : List (Name × Spec.Value .bits32)} {caches : List (Name × ConcreteValue)}
    {offset : Nat} {store : Wasm.Store Host}
    (unique : (ds.map Prod.fst).Nodup)
    (cold : ∀ i n k, ds[i]? = some (n, k) → EmptySlot store n (offset + i) k)
    (related : CachesRel am gs caches)
    (compatible : ∀ n k c, (n, k) ∈ ds → caches.lookup n = some c →
      k.valueType = c.toLaneValue.valueType) :
    OffsetSlotImage ds am gs offset (initializeCacheSlots store ds caches offset) := by
  induction ds generalizing offset store with
  | nil =>
      exact ⟨by intro i n k selected; simp at selected⟩
  | cons head rest ih =>
      rcases head with ⟨name, kind⟩
      have uniqueParts : name ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
        simpa [List.nodup_cons] using unique
      have headCold : EmptySlot store name offset kind := by
        simpa using cold 0 name kind (by simp)
      have restColdBase : ∀ i n k, rest[i]? = some (n, k) →
          EmptySlot store n (offset + 1 + i) k := by
        intro i n k selected
        have original := cold (i + 1) n k (by simpa using selected)
        have offsetEq : offset + (i + 1) = offset + 1 + i := by omega
        rw [offsetEq] at original
        exact original
      have restUnique : (rest.map Prod.fst).Nodup := uniqueParts.2
      have restCompatible : ∀ n k c, (n, k) ∈ rest → caches.lookup n = some c →
          k.valueType = c.toLaneValue.valueType := by
        intro n k c member cacheHit
        exact compatible n k c (List.mem_cons_of_mem _ member) cacheHit
      have restDisjoint : ∀ i n k, rest[i]? = some (n, k) →
          n ≠ name ∧ offset + 1 + i ≠ offset := by
        intro i n k selected
        have pairMember : (n, k) ∈ rest := List.mem_of_getElem? selected
        have nameMember : n ∈ rest.map Prod.fst :=
          List.mem_map.mpr ⟨(n, k), pairMember, rfl⟩
        have nameNe : n ≠ name := by
          intro equal
          apply uniqueParts.1
          simpa [equal] using nameMember
        have indexNe : offset + 1 + i ≠ offset := by omega
        exact ⟨nameNe, indexNe⟩
      have healthy : store.host.failure?.isSome = false := by
        cases failure : store.host.failure? <;> simp_all [headCold.healthy]
      cases source : gs.lookup name with
      | none =>
          have target : caches.lookup name = none := lookup_none_cache_rel related source
          have tail := ih restUnique restColdBase restCompatible
          let final := initializeCacheSlots store rest caches (offset + 1)
          have sameStore : initializeCacheSlots store ((name, kind) :: rest)
              caches offset = final := by
            simp [initializeCacheSlots, healthy, target, final]
          have headFinal : EmptySlot final name offset kind := by
            simpa [final] using initializeCacheSlots_preserves_empty restUnique headCold
              restColdBase restDisjoint restCompatible
          refine ⟨?_⟩
          intro i n k selected
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
              cases selected
              rw [sameStore]
              exact Or.inl ⟨source, headFinal⟩
          | succ i =>
              have selectedTail : rest[i]? = some (n, k) := by simpa using selected
              have tailResult := tail.atSlot i n k selectedTail
              have indexEq : offset + (i + 1) = offset + 1 + i := by omega
              rcases tailResult with coldTail | warmTail
              · exact Or.inl ⟨coldTail.1, by rw [sameStore, indexEq]; exact coldTail.2⟩
              · obtain ⟨v, c, found, valueRel, warm⟩ := warmTail
                exact Or.inr ⟨v, c, found, valueRel, by
                  rw [sameStore, indexEq]
                  exact warm⟩

      | some sourceValue =>
          obtain ⟨value, target, valueRel⟩ := lookup_cache_rel related source
          have headCompatible : kind.valueType = value.toLaneValue.valueType :=
            compatible name kind value (by simp) target
          let afterHead := initializeCacheSlot store offset name kind value
          have restColdAfter : ∀ i n k, rest[i]? = some (n, k) →
              EmptySlot afterHead n (offset + 1 + i) k := by
            intro i n k selected
            have coldHere := restColdBase i n k selected
            have disjointHere := restDisjoint i n k selected
            exact initializeCacheSlot_preserves_empty headCold coldHere
              disjointHere.1 disjointHere.2 headCompatible
          have tail := ih restUnique restColdAfter restCompatible
          have sameStore : initializeCacheSlots store ((name, kind) :: rest)
              caches offset = initializeCacheSlots afterHead rest caches (offset + 1) := by
            simp [initializeCacheSlots, healthy, target, afterHead]
          have headWarm := initializeCacheSlot_warm headCold headCompatible
          have headFinal : PublishedSlot
              (initializeCacheSlots afterHead rest caches (offset + 1))
              name offset kind value :=
            initializeCacheSlots_preserves_published restUnique headWarm
              restColdAfter restDisjoint restCompatible
          refine ⟨?_⟩
          intro i n k selected
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
              cases selected
              exact Or.inr ⟨sourceValue, value, source, valueRel, by
                rw [sameStore]
                exact headFinal⟩
          | succ i =>
              have selectedTail : rest[i]? = some (n, k) := by simpa using selected
              have tailResult := tail.atSlot i n k selectedTail
              have indexEq : offset + (i + 1) = offset + 1 + i := by omega
              rcases tailResult with coldTail | warmTail
              · exact Or.inl ⟨coldTail.1, by rw [sameStore, indexEq]; exact coldTail.2⟩
              · obtain ⟨v, c, found, valueRelTail, warm⟩ := warmTail
                exact Or.inr ⟨v, c, found, valueRelTail, by
                  rw [sameStore, indexEq]
                  exact warm⟩

theorem initializeInstance_slotImage
    (art : HostedArtifact) (init : Fir.Compiler.Contract.TargetInit)
    (externals : ConcreteExternalImpl) (am : AddrMap)
    (gs : List (Name × Spec.Value .bits32))
    (related : CachesRel am gs init.state.caches)
    (compatible : ∀ n k c, (n, k) ∈ cacheDeclarations art.symbolic →
      init.state.caches.lookup n = some c → k.valueType = c.toLaneValue.valueType) :
    SlotImage (cacheDeclarations art.symbolic) am gs
      (initializeInstance art init externals) := by
  have unique : ((cacheDeclarations art.symbolic).map Prod.fst).Nodup :=
    cacheDeclarationNames_unique art
  have cold : ∀ i n k, (cacheDeclarations art.symbolic)[i]? = some (n, k) →
      EmptySlot (entryStore art init externals) n i k := by
    intro i n k selected
    exact cacheDeclarations_entryStore_empty art init externals i n k selected
  have image := initializeCacheSlots_offset_slotImage (offset := 0) unique
    (by
      intro i n k selected
      simpa using cold i n k selected) related compatible
  refine ⟨?_⟩
  intro i n k selected
  simpa [initializeInstance] using image.atSlot i n k selected

/-- The typed source list and the input relation supply the contents and
physical types of the initial slots, in the order emitted by the adapter. -/
theorem initializeInstance_image
    (art : HostedArtifact) (init : Fir.Compiler.Contract.TargetInit)
    (externals : ConcreteExternalImpl) (am : AddrMap)
    (gs : List (Name × Spec.Value .bits32))
    (related : CachesRel am gs init.state.caches)
    (typed : CacheValues (cacheDeclarations art.symbolic) gs)
    (results : ∀ name kind, (name, kind) ∈ cacheDeclarations art.symbolic → kind ≠ .reuseToken) :
    InstanceImage art init am gs (initializeInstance art init externals) := by
  refine InstanceImage.start related typed (initializeInstance_slotImage art init externals am gs related ?_)
  intro name kind c declared hit
  exact typed.compatible_of_not_reuseToken related name kind c declared hit
    (results name kind declared)

end FirTalos.HostedSteps

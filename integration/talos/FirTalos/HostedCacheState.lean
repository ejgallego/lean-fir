module

public import FirTalos.HostedDirect

/-!
# Concrete instance cache state

Restore the caller's filled module cache slots in the typed host table and
the paired Wasm globals used by generated lazy-cache publication. The result
projection reads those physical pairs in source initializer order.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete

/-- Restore one already-persisted concrete cache value without re-persisting
its heap graph, then write the value global and initialized flag. -/
def initializationFailure (store : Wasm.Store Host)
    (failure : HostFailure) : Wasm.Store Host :=
  { store with host := { store.host with failure? := some failure } }

def initializeCacheSlot (store : Wasm.Store Host) (index : Nat)
    (name : Name) (kind : AbiKind) (value : ConcreteValue) : Wasm.Store Host :=
  let physical := physicalOfLane value.toLaneValue
  match decodePhysicalLane kind physical with
  | .error failure => initializationFailure store failure
  | .ok lane =>
      match store.host.runtime.globals.write name kind lane with
      | .error failure => initializationFailure store (.runtime failure.toTrap)
      | .ok globals =>
          let runtime := { store.host.runtime with globals }
          let store := { store with host := { store.host with runtime } }
          writeWasmGlobal (writeWasmGlobal store (2 * index + 1) physical)
            (2 * index) (.i32 1)

def initializeCacheSlots (store : Wasm.Store Host)
    (declarations : List (Name × AbiKind))
    (caches : List (Name × ConcreteValue)) (index : Nat := 0) : Wasm.Store Host :=
  match declarations with
  | [] => store
  | (name, kind) :: rest =>
      if store.host.failure?.isSome then store
      else
        let after := match caches.lookup name with
          | none => store
          | some value => initializeCacheSlot store index name kind value
        initializeCacheSlots after rest caches (index + 1)

/-- Construct the Talos store for an instance and install every supplied
filled cache whose name is declared by the compiled module. -/
def initializeInstance (art : HostedArtifact)
    (init : Fir.Compiler.Contract.TargetInit)
    (externals : ConcreteExternalImpl) : Wasm.Store Host :=
  initializeCacheSlots (entryStore art init externals)
    (cacheDeclarations art.symbolic) init.state.caches

def readDeclaredCachesFrom (declarations : List (Name × AbiKind))
    (store : Wasm.Store Host) (index : Nat) : List (Name × ConcreteValue) :=
  match declarations with
  | [] => []
  | (name, _) :: rest =>
      let tail := readDeclaredCachesFrom rest store (index + 1)
      match store.globals.globals[2 * index]?, store.globals.globals[2 * index + 1]? with
      | some (.i32 1), some physical =>
          match returnedLane physical with
          | some value => (name, value) :: tail
          | none => tail
      | _, _ => tail

def readDeclaredCaches (declarations : List (Name × AbiKind))
    (store : Wasm.Store Host) : List (Name × ConcreteValue) :=
  readDeclaredCachesFrom declarations store 0

/-- Read filled module cache slots in initializer order. Caller-provided
cache names that are not declared by this module pass through unchanged. -/
def readInstance (art : HostedArtifact) (init : Fir.Compiler.Contract.TargetInit)
    : CacheProjection :=
  fun store =>
    let declarations := cacheDeclarations art.symbolic
    readDeclaredCaches declarations store ++
      init.state.caches.filter fun cache =>
        decide (cache.1 ∉ (declarations.map Prod.fst))

private theorem cacheDeclarations_empty {art : HostedArtifact}
    (empty : art.symbolic.initializers = #[]) :
    cacheDeclarations art.symbolic = [] := by
  simp [cacheDeclarations, empty]

/-- With no module cache declarations, instance initialization is exactly
the production entry store. -/
theorem initializeInstance_empty {art : HostedArtifact}
    {init : Fir.Compiler.Contract.TargetInit}
    {externals : ConcreteExternalImpl}
    (empty : art.symbolic.initializers = #[]) :
    initializeInstance art init externals = entryStore art init externals := by
  unfold initializeInstance
  rw [cacheDeclarations_empty empty]
  rfl

/-- With no module cache declarations, the projection retains the caller's
cache list verbatim. -/
theorem readInstance_empty {art : HostedArtifact}
    {init : Fir.Compiler.Contract.TargetInit}
    (empty : art.symbolic.initializers = #[]) :
    readInstance art init = fun _ => init.state.caches := by
  funext store
  simp [readInstance, cacheDeclarations_empty empty, readDeclaredCaches,
    readDeclaredCachesFrom]

private theorem readDeclaredCachesFrom_names_mem
    {declarations : List (Name × AbiKind)} {store : Wasm.Store Host}
    {index : Nat} {cache : Name × ConcreteValue}
    (member : cache ∈ readDeclaredCachesFrom declarations store index) :
    cache.1 ∈ declarations.map Prod.fst := by
  induction declarations generalizing index cache with
  | nil => simp [readDeclaredCachesFrom] at member
  | cons declaration rest ih =>
      rcases declaration with ⟨name, kind⟩
      by_cases flag : store.globals.globals[2 * index]? = some (.i32 1)
      · cases physical : store.globals.globals[2 * index + 1]? with
        | none =>
            simp [readDeclaredCachesFrom, flag, physical] at member
            simp only [List.map_cons, List.mem_cons]
            exact Or.inr (ih member)
        | some lane =>
            cases decoded : returnedLane lane with
            | none =>
                simp [readDeclaredCachesFrom, flag, physical, decoded] at member
                simp only [List.map_cons, List.mem_cons]
                exact Or.inr (ih member)
            | some value =>
                simp only [readDeclaredCachesFrom, flag, physical, decoded,
                  List.mem_cons] at member
                rcases member with head | tail
                · simp [head]
                · simp only [List.map_cons, List.mem_cons]
                  exact Or.inr (ih tail)
      · cases physical : store.globals.globals[2 * index + 1]? with
        | none =>
            simp [readDeclaredCachesFrom, flag, physical] at member
            change cache.1 ∈ name :: List.map Prod.fst rest
            exact List.mem_cons_of_mem name (ih member)
        | some lane =>
            simp [readDeclaredCachesFrom, flag, physical] at member
            change cache.1 ∈ name :: List.map Prod.fst rest
            exact List.mem_cons_of_mem name (ih member)

private theorem readDeclaredCaches_names_mem
    {declarations : List (Name × AbiKind)} {store : Wasm.Store Host}
    {cache : Name × ConcreteValue}
    (member : cache ∈ readDeclaredCaches declarations store) :
    cache.1 ∈ declarations.map Prod.fst := by
  exact readDeclaredCachesFrom_names_mem member

/-- Every cache returned for an instance whose input slots are all declared
belongs to the module's cache declaration set. -/
theorem readInstance_slotted {art : HostedArtifact}
    {init : Fir.Compiler.Contract.TargetInit}
    (start : ∀ c ∈ init.state.caches,
      c.1 ∈ (cacheDeclarations art.symbolic).map Prod.fst) :
    ∀ s, ∀ c ∈ readInstance art init s,
      c.1 ∈ (cacheDeclarations art.symbolic).map Prod.fst := by
  intro store cache member
  simp only [readInstance, List.mem_append] at member
  rcases member with declared | passthrough
  · exact readDeclaredCaches_names_mem declared
  · have outside : ¬ cache.1 ∈ (cacheDeclarations art.symbolic).map Prod.fst := by
      simpa using (List.mem_filter.mp passthrough).2
    exact False.elim (outside (start cache (List.mem_filter.mp passthrough).1))

end FirTalos.HostedSteps

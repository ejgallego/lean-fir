import FirTalos.Binary.BinaryNamesProgram

/-!
# The host environment of a renamed module

The host keeps names in its state: the closure targets, the slots of the cached
constants, and the last application. Memory holds only numbers. Each import of
the renamed module does on the renamed state what the import at the same place
does on the original state (`resolveHosts_ren`).
-/

set_option autoImplicit false

namespace FirTalos.Renaming

section
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness FirTalos.Concrete Fir.Wasm.Concrete

attribute [local instance] keyBEq keyHash

variable {ρ : Name → Name}

abbrev HostStore := Wasm.Store FirTalos.Concrete.Host

/-- The state of the host with its names renamed: closure targets, the slots of
cached constants, and the last application. Memory holds no names. -/
def renHost (ρ : Name → Name) (h : FirTalos.Concrete.Host) : FirTalos.Concrete.Host :=
  { h with
    closureDispatch := h.closureDispatch.map ρ
    runtime := { h.runtime with globals := h.runtime.globals.map fun s => { s with name := ρ s.name } }
    closureApplication? := h.closureApplication?.map fun a => { a with function := ρ a.function } }

def renStore (ρ : Name → Name) (st : HostStore) : HostStore := { st with host := renHost ρ st.host }

def renResult (ρ : Name → Name) : Wasm.HostResult FirTalos.Concrete.Host → Wasm.HostResult FirTalos.Concrete.Host
  | .Return vs st => .Return vs (renStore ρ st)
  | .Trap st msg => .Trap (renStore ρ st) msg
  | .Throw st tag vs => .Throw (renStore ρ st) tag vs

def storeOf : Wasm.HostResult FirTalos.Concrete.Host → HostStore
  | .Return _ st | .Trap st _ | .Throw st _ _ => st

/-- The names of the host state are those of the module. -/
structure Named (m : Mod) (st : HostStore) : Prop where
  dispatch : st.host.closureDispatch = m.closureDispatch
  slots : st.host.runtime.globals.staticLayout = cacheDeclarations m
  application : ∀ a, st.host.closureApplication? = some a → a.function ∈ m.closureDispatch
  /-- The external functions do not look at the slots of cached constants. -/
  blind : ∀ q rt g, st.host.externals.call q { rt with globals := g } = st.host.externals.call q rt

/-- The parts of the host that hold names. -/
structure Kept (st st' : HostStore) : Prop where
  dispatch : st'.host.closureDispatch = st.host.closureDispatch
  slots : st'.host.runtime.globals = st.host.runtime.globals
  application : st'.host.closureApplication? = st.host.closureApplication?
  externals : st'.host.externals = st.host.externals

theorem Kept.named {m : Mod} {st st' : HostStore} (k : Kept st st') (h : Named m st) : Named m st' :=
  ⟨k.dispatch.trans h.dispatch, by rw [k.slots]; exact h.slots, by rw [k.application]; exact h.application,
    by rw [k.externals]; exact h.blind⟩

theorem heap_ren (st : HostStore) : (clearFailure (renStore ρ st)).host.runtime.heap = (clearFailure st).host.runtime.heap := rfl
theorem descriptors_ren (st : HostStore) :
    (clearFailure (renStore ρ st)).host.closureDescriptors = (clearFailure st).host.closureDescriptors := rfl

set_option maxHeartbeats 1000000 in
/-- An operation without a name does not see the renaming. -/
theorem nameless_ren {op : RuntimeOp} (h : nameless op = true) {fn : Wasm.HostFn FirTalos.Concrete.Host}
    (found : hostFn? op = some fn) (st : HostStore) (args : List Wasm.Value) :
    fn.invoke (renStore ρ st) args = renResult ρ (fn.invoke st args) ∧ Kept st (storeOf (fn.invoke st args)) := by
  cases op with
  | cacheSet | partialApply | closureMatches | closureProj => cases h
  | closureApply => cases found
  | literal v r =>
    cases v <;> cases found
    · simp only [naturalLiteralFn, naturalLiteralStep, heap_ren]
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [stringLiteralFn, stringLiteralStep, heap_ren]
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | scalarProj w o k =>
    simp only [hostFn?] at found
    split at found <;> cases found
    simp only [scalarProjFn, scalarProjStep, heap_ren]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | scalarSet w o k =>
    simp only [hostFn?] at found
    split at found <;> cases found
    simp only [scalarSetFn, scalarSetStep, heap_ren]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | box s r =>
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp found
    simp only [boxFn, boxStep, heap_ren]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | unbox s =>
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp found
    simp only [unboxFn, unboxStep, heap_ren]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _ =>
    cases found
    simp only [allocCtorFn, allocCtorStep, objectProjFn, objectProjStep, usizeProjFn, usizeProjStep, resetFn, resetStep,
      reuseFn, reuseStep, isSharedFn, isSharedStep, objectSetFn, objectSetStep, usizeSetFn, usizeSetStep, setTagFn,
      setTagStep, incrementFn, incrementStep, decrementFn, decrementStep, deleteFn, deleteStep, getTagFn, getTagStep,
      heap_ren, descriptors_ren]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end

section
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness FirTalos.Concrete Fir.Wasm.Concrete

open private BinaryNames.operation from Fir.Wasm.Emit.BinaryNames

attribute [local instance] keyBEq keyHash

variable {ρ : Name → Name}

/-! ### Closure tables -/

/-- A closure target has the same position in the renamed table. -/
theorem resolve_ren {D : Array Name} (once : (D.toList.map ρ).Nodup) {f : Name} (h : f ∈ D) :
    ClosureDispatchTable.resolve? (D.map ρ) (ρ f) = ClosureDispatchTable.resolve? D f := by
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp h
  have once' : (D.toList.map id).Nodup := by
    rw [List.map_id]; exact List.Pairwise.of_map (S := (· ≠ ·)) ρ (fun a b => mt (congrArg ρ)) once
  unfold ClosureDispatchTable.resolve?
  have one := findIdx_unique D id once' i lt
  have two := findIdx_unique D ρ once i lt
  refine Eq.trans ?_ (two.trans one.symm)
  exact TailCallRefinement.findIdx_map_eq _ _ _ _ fun _ => rfl

/-- A closure target has the same number, so a closure has the same words in memory. -/
theorem targetId_ren {D : Array Name} (once : (D.toList.map ρ).Nodup) {f : Name} (h : f ∈ D) :
    closureTargetId (D.map ρ) (ρ f) = closureTargetId D f := by
  unfold closureTargetId
  rw [resolve_ren once h]
  cases found : ClosureDispatchTable.resolve? D f with
  | some i => rfl
  | none =>
    unfold ClosureDispatchTable.resolve? at found
    have := Array.findIdx?_eq_none_iff.mp found f h
    simp at this

theorem lookup_ren (D : Array Name) (id : UInt32) :
    ClosureDispatchTable.lookup? (D.map ρ) id = (ClosureDispatchTable.lookup? D id).map ρ := by
  unfold ClosureDispatchTable.lookup?; exact Array.getElem?_map

theorem allocateClosure_ren {D : Array Name} (once : (D.toList.map ρ).Nodup) {f : Name} (h : f ∈ D)
    (s : MemoryState) (ds : ClosureDescriptorTable) (n : Nat) (ks : Array AbiKind) (vs : Array LaneValue) :
    allocateClosure s (D.map ρ) ds (ρ f) n ks vs = allocateClosure s D ds f n ks vs := by
  unfold allocateClosure
  rw [targetId_ren once h]

def renMeta (ρ : Name → Name) (md : ClosureMetadata) : ClosureMetadata := { md with function := ρ md.function }

theorem metadata_ren (D : Array Name) (s : MemoryState) (ds : ClosureDescriptorTable) (o : Word32) :
    readClosureMetadata s (D.map ρ) ds o = (readClosureMetadata s D ds o).map (renMeta ρ) := by
  unfold readClosureMetadata
  cases readClosureHeader s o with
  | error => rfl
  | ok header =>
    simp only [bind, Except.bind, lookup_ren]
    cases ClosureDispatchTable.lookup? D header.aux0 with
    | none => rfl
    | some f =>
      simp only [Option.map_some]
      cases ds.lookup? header.aux3 with
      | none => rfl
      | some ks => dsimp only; split <;> rfl

theorem metadata_target {D : Array Name} {s : MemoryState} {ds : ClosureDescriptorTable} {o : Word32}
    {md : ClosureMetadata} (ok : readClosureMetadata s D ds o = .ok md) : md.function ∈ D := by
  unfold readClosureMetadata at ok
  obtain ⟨header, _, ok⟩ := ok_bind ok
  split at ok
  · next f found =>
    split at ok
    · split at ok
      · cases ok; exact Array.mem_of_getElem? found
      · cases ok
    · cases ok
  · cases ok

theorem matches_ren {D : Array Name} (once : (D.toList.map ρ).Nodup) {f : Name} (h : f ∈ D)
    (s : MemoryState) (ds : ClosureDescriptorTable) (o : Word32) (n k : Nat) :
    closureMatches s (D.map ρ) ds o (ρ f) n k = closureMatches s D ds o f n k := by
  unfold closureMatches
  rw [metadata_ren]
  cases ok : readClosureMetadata s D ds o with
  | error => rfl
  | ok md =>
    have same : (ρ md.function == ρ f) = (md.function == f) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨fun eq => inj_of_nodup once (by simpa using metadata_target ok) (by simpa using h) eq, congrArg ρ⟩
    simp only [Except.map, bind, Except.bind, renMeta, same]

def renApp (ρ : Name → Name) (a : ClosureApplication) : ClosureApplication := { a with function := ρ a.function }

theorem take_ren (D : Array Name) (s : MemoryState) (ds : ClosureDescriptorTable) (o : Word32) :
    takeClosureApplication s (D.map ρ) ds o =
      (takeClosureApplication s D ds o).map fun r => (r.1, renApp ρ r.2) := by
  unfold takeClosureApplication
  rw [metadata_ren]
  cases readClosureMetadata s D ds o with
  | error => rfl
  | ok md =>
    simp only [Except.map, bind, Except.bind, renMeta]
    cases readClosureCaptures s o 0 md.captureKinds.toList with
    | error => rfl
    | ok cs =>
      dsimp only
      split
      · rfl
      split
      · rfl
      split
      · cases deleteObject s o <;> rfl
      cases readClosureOwnedReferences s o 0 md.captureKinds.toList with
      | error => rfl
      | ok owned =>
        dsimp only
        cases decrementReferenceOnce s o true ds with
        | error => rfl
        | ok s' =>
          dsimp only
          cases List.foldlM (fun state child => retainClosureCapture state child) s' owned <;> rfl

theorem take_target {D : Array Name} {s s' : MemoryState} {ds : ClosureDescriptorTable} {o : Word32}
    {a : ClosureApplication} (ok : takeClosureApplication s D ds o = .ok (s', a)) : a.function ∈ D := by
  unfold takeClosureApplication at ok
  obtain ⟨md, read, ok⟩ := ok_bind ok
  have target := metadata_target read
  obtain ⟨cs, _, ok⟩ := ok_bind ok
  dsimp only at ok
  split at ok
  · cases ok; exact target
  split at ok
  · cases ok
  split at ok
  · obtain ⟨_, _, ok⟩ := ok_bind ok; cases ok; exact target
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  cases ok; exact target

theorem project_ren {D : Array Name} (once : (D.toList.map ρ).Nodup) {f : Name} (h : f ∈ D)
    {a : ClosureApplication} (h' : a.function ∈ D) (o : Word32) (n k i : Nat) (kind : AbiKind) :
    (renApp ρ a).project o (ρ f) n k i kind = a.project o f n k i kind := by
  have same : (ρ a.function == ρ f) = (a.function == f) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun eq => inj_of_nodup once (by simpa using h') (by simpa using h) eq, congrArg ρ⟩
  unfold ClosureApplication.project
  simp only [renApp, same]

/-! ### Cached constants -/

def renSlots (ρ : Name → Name) (g : ConcreteGlobals) : ConcreteGlobals := g.map fun s => { s with name := ρ s.name }

/-- A write of a declared slot is the same write after the renaming. -/
theorem write_ren {g : ConcreteGlobals} (once : ((g.staticLayout.map (·.1)).map ρ).Nodup) {n : Name} {k : AbiKind}
    (h : (n, k) ∈ g.staticLayout) (v : LaneValue) :
    ConcreteGlobals.write (renSlots ρ g) (ρ n) k v = (ConcreteGlobals.write g n k v).map (renSlots ρ) := by
  induction g with
  | nil => cases h
  | cons s g ih =>
    have layout : ConcreteGlobals.staticLayout (s :: g) = (s.name, s.kind) :: ConcreteGlobals.staticLayout g := rfl
    rw [layout] at once h
    simp only [List.map_cons, List.nodup_cons] at once
    have ren : renSlots ρ (s :: g) = { s with name := ρ s.name } :: renSlots ρ g := rfl
    rw [ren]
    unfold ConcreteGlobals.write
    rcases List.mem_cons.mp h with eq | h
    · cases eq
      have k : (s.kind == s.kind) = true := beq_self_eq_true _
      simp only [ite_true, k]; rfl
    · have mem : ρ n ∈ (ConcreteGlobals.staticLayout g |>.map (·.1)).map ρ :=
        List.mem_map_of_mem (List.mem_map.mpr ⟨_, h, rfl⟩)
      have ne : ρ s.name ≠ ρ n := fun eq => once.1 (by rw [eq]; exact mem)
      have ne' : s.name ≠ n := fun eq => ne (by rw [eq])
      simp only [ne, ne', ite_false, ih once.2 h]
      cases ConcreteGlobals.write g n k v <;> rfl

/-! ### The operations with a name -/

theorem hostFn_ren {op : RuntimeOp} {fn : Wasm.HostFn FirTalos.Concrete.Host} (found : hostFn? op = some fn) :
    ∃ fn', hostFn? (renOp ρ op) = some fn' ∧ fn'.params = fn.params ∧ fn'.results = fn.results := by
  by_cases plain : nameless op = true
  · exact ⟨fn, by rw [renOp_nameless plain]; exact found, rfl, rfl⟩
  cases op with
  | cacheSet n k =>
    simp only [hostFn?] at found
    split at found <;> cases found
    next h => exact ⟨cacheSetFn (ρ n) k, by simp only [renOp, BinaryNames.operation, hostFn?, h, ite_true], rfl, rfl⟩
  | partialApply f a x ks r =>
    simp only [hostFn?] at found
    split at found <;> cases found
    next h => exact ⟨partialApplyFn (ρ f) a x ks r, by simp only [renOp, BinaryNames.operation, hostFn?, h, ite_true], rfl, rfl⟩
  | closureMatches f a x => cases found; exact ⟨closureMatchesFn (ρ f) a x, rfl, rfl, rfl⟩
  | closureProj f a x i r =>
    simp only [hostFn?] at found
    split at found <;> cases found
    next h => exact ⟨closureProjFn (ρ f) a x i r, by simp only [renOp, BinaryNames.operation, hostFn?, h, ite_true], rfl, rfl⟩
  | _ => exact absurd rfl plain

/-- Every operation does the same on the renamed state of the host. -/
theorem operation_ren {m : Mod} (S : Separate m ρ) (slots : (((cacheDeclarations m).map (·.1)).map ρ).Nodup)
    {op : RuntimeOp} (known : Declared m op) {fn fn' : Wasm.HostFn FirTalos.Concrete.Host}
    (found : hostFn? op = some fn) (found' : hostFn? (renOp ρ op) = some fn') {st : HostStore} (N : Named m st)
    (args : List Wasm.Value) :
    fn'.invoke (renStore ρ st) args = renResult ρ (fn.invoke st args) ∧ Named m (storeOf (fn.invoke st args)) := by
  by_cases plain : nameless op = true
  · rw [renOp_nameless plain, found] at found'
    cases found'
    obtain ⟨a, b⟩ := nameless_ren (ρ := ρ) plain found st args
    exact ⟨a, b.named N⟩
  have D : (clearFailure (renStore ρ st)).host.closureDispatch = m.closureDispatch.map ρ := by
    change st.host.closureDispatch.map ρ = _; rw [N.dispatch]
  have D' : (clearFailure st).host.closureDispatch = m.closureDispatch := N.dispatch
  have keep : ∀ {st'}, Kept st st' → Named m st' := fun k => k.named N
  cases op with
  | partialApply f a x ks r =>
    have h : f ∈ m.closureDispatch := known.1 f rfl
    simp only [hostFn?] at found
    split at found <;> cases found
    rename_i yes
    simp only [renOp, BinaryNames.operation, hostFn?, yes, ite_true] at found'
    cases found'
    simp only [partialApplyFn, partialApplyStep, heap_ren, descriptors_ren, D, D', allocateClosure_ren S.dispatch h]
    repeat' split
    all_goals exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
  | closureMatches f a x =>
    have h : f ∈ m.closureDispatch := known.1 f rfl
    cases found; cases found'
    simp only [closureMatchesFn, closureMatchesStep, heap_ren, descriptors_ren, D, D', matches_ren S.dispatch h, take_ren]
    split
    · split
      · split
        · exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
        · cases taken : takeClosureApplication (clearFailure st).host.runtime.heap m.closureDispatch
              (clearFailure st).host.closureDescriptors (Word32.ofUInt32 _) with
          | error => exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
          | ok r =>
            refine ⟨rfl, N.dispatch, N.slots, ?_, N.blind⟩
            intro a eq; cases eq; exact take_target taken
      · exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
  | closureProj f a x i r =>
    have h : f ∈ m.closureDispatch := known.1 f rfl
    simp only [hostFn?] at found
    split at found <;> cases found
    rename_i yes
    simp only [renOp, BinaryNames.operation, hostFn?, yes, ite_true] at found'
    cases found'
    have app : (clearFailure (renStore ρ st)).host.closureApplication? =
        (clearFailure st).host.closureApplication?.map (renApp ρ) := rfl
    simp only [closureProjFn, closureProjStep, app]
    split
    · cases at_ : (clearFailure st).host.closureApplication? with
      | none => exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
      | some y =>
        simp only [Option.map_some, project_ren S.dispatch h (N.application y at_)]
        split <;> exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
  | cacheSet n k =>
    have h : (n, k) ∈ cacheDeclarations m := known.2 n k rfl
    simp only [hostFn?] at found
    split at found <;> cases found
    rename_i yes
    simp only [renOp, BinaryNames.operation, hostFn?, yes, ite_true] at found'
    cases found'
    have G : (clearFailure (renStore ρ st)).host.runtime =
        { (clearFailure st).host.runtime with globals := renSlots ρ (clearFailure st).host.runtime.globals } := rfl
    have layout : (clearFailure st).host.runtime.globals.staticLayout = cacheDeclarations m := N.slots
    have write := fun v => write_ren (ρ := ρ) (g := (clearFailure st).host.runtime.globals) (n := n) (k := k)
      (by rw [layout]; exact slots) (by rw [layout]; exact h) v
    simp only [cacheSetFn, cacheSetStep, G, descriptors_ren, ConcreteRuntimeState.writeGlobal, write]
    split
    · split
      · next v _ =>
        cases persistGlobalValue (clearFailure st).host.runtime.heap k v (clearFailure st).host.closureDescriptors with
        | error => exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
        | ok heap =>
          cases w : (clearFailure st).host.runtime.globals.write n k v with
          | error => exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
          | ok g =>
            refine ⟨rfl, N.dispatch, ?_, N.application, N.blind⟩
            exact (ConcreteGlobals.staticLayout_write w).trans layout
      · exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨rfl, keep ⟨rfl, rfl, rfl, rfl⟩⟩
  | _ => exact absurd rfl plain

end

section
open Lean (Name FVarId)
open Fir.Wasm Fir.Wasm.Symbol Fir.Wasm.Emit FirTalos.Correctness FirTalos.Concrete Fir.Wasm.Concrete

open private resolveImports from FirTalos.ConcreteResolver

attribute [local instance] keyBEq keyHash

variable {ρ : Name → Name}

/-! ### The host environment of the renamed module -/

/-- The second function does on the renamed state what the first does. -/
def Follows (m : Mod) (ρ : Name → Name) (f f' : Wasm.HostFn FirTalos.Concrete.Host) : Prop :=
  f'.params = f.params ∧ f'.results = f.results ∧ ∀ st args, Named m st →
    f'.invoke (renStore ρ st) args = renResult ρ (f.invoke st args) ∧ Named m (storeOf (f.invoke st args))

theorem invoke_ren {m : Mod} {st : HostStore} (N : Named m st) (q : ConcreteExternalRequest) :
    st.host.externals.invoke q (renStore ρ st).host.runtime =
      (st.host.externals.invoke q st.host.runtime).map fun r =>
        ({ r.1 with globals := renSlots ρ r.1.globals }, r.2) := by
  have blind := N.blind q st.host.runtime (renSlots ρ st.host.runtime.globals)
  change (st.host.externals.call q { st.host.runtime with globals := renSlots ρ st.host.runtime.globals } >>= _) = _
  rw [blind]
  unfold ConcreteExternalImpl.invoke
  cases st.host.externals.call q st.host.runtime <;> rfl

theorem invoke_globals {e : ConcreteExternalImpl} {q : ConcreteExternalRequest} {rt : ConcreteRuntimeState}
    {r : ConcreteRuntimeState × LaneValue} (ok : e.invoke q rt = .ok r) : r.1.globals = rt.globals := by
  unfold ConcreteExternalImpl.invoke at ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  cases ok; rfl

theorem external_ren (m : Mod) (op : ExternalOperation) (k : AbiKind) :
    Follows m ρ (externalFn op k) (externalFn op k) := by
  refine ⟨rfl, rfl, fun st args N => ?_⟩
  have ext : (renStore ρ st).host.externals = st.host.externals := rfl
  simp only [externalFn, externalStep, ext, invoke_ren N]
  split
  · exact ⟨rfl, N.dispatch, N.slots, N.application, N.blind⟩
  · cases ran : st.host.externals.invoke _ st.host.runtime with
    | error => exact ⟨rfl, N.dispatch, N.slots, N.application, N.blind⟩
    | ok r =>
      simp only [Except.map]
      split
      · exact ⟨rfl, N.dispatch, (congrArg _ (invoke_globals ran)).trans N.slots, N.application, N.blind⟩
      · exact ⟨rfl, N.dispatch, N.slots, N.application, N.blind⟩

theorem externalVoid_ren (m : Mod) (op : ExternalOperation) :
    Follows m ρ (externalVoidFn op) (externalVoidFn op) := by
  refine ⟨rfl, rfl, fun st args N => ?_⟩
  have ext : (renStore ρ st).host.externals = st.host.externals := rfl
  simp only [externalVoidFn, externalVoidStep, ext, invoke_ren N]
  split
  · exact ⟨rfl, N.dispatch, N.slots, N.application, N.blind⟩
  · cases ran : st.host.externals.invoke _ st.host.runtime with
    | error => exact ⟨rfl, N.dispatch, N.slots, N.application, N.blind⟩
    | ok r =>
      simp only [Except.map]
      split
      · exact ⟨rfl, N.dispatch, (congrArg _ (invoke_globals ran)).trans N.slots, N.application, N.blind⟩
      · exact ⟨rfl, N.dispatch, N.slots, N.application, N.blind⟩

/-- The slots of a module have different names after the renaming. -/
theorem slots_apart {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ()) :
    (((cacheDeclarations m).map (·.1)).map ρ).Nodup := by
  obtain ⟨_, once, _⟩ := (data_iff _ _).mp (data_ren A ok)
  have once : (m.initializers.toList.map ρ).Nodup := by
    rw [renMod_eq] at once; dsimp only at once; rwa [Array.toList_map] at once
  refine once.sublist (List.Sublist.map ρ ?_)
  unfold cacheDeclarations
  induction m.initializers.toList with
  | nil => exact List.Sublist.refl _
  | cons n l ih =>
    rw [List.filterMap_cons]
    split
    · exact ih.cons _
    · next r eq =>
      obtain ⟨s, _, eq⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨k, _, eq⟩ := Option.bind_eq_some_iff.mp eq
      cases eq
      exact ih.cons_cons _

theorem resolveImports_ren {m : Mod} (S : Separate m ρ) (ok : validateModule m = .ok ()) (l : List Import) (i : Nat)
    (known : ∀ j ∈ l, ∀ op, j.key = .runtime op → Declared m op) {hs : List ResolvedHost} (res : resolveImports .frontier i l = .ok hs) :
    ∃ hs', resolveImports .frontier i (l.map (renImport ρ)) = .ok hs' ∧ hs'.length = hs.length ∧
      ∀ (k : Nat) (h : ResolvedHost), hs[k]? = some h → ∃ h' : ResolvedHost, hs'[k]? = some h' ∧ Follows m ρ h.function h'.function := by
  induction l generalizing i hs with
  | nil => cases res; exact ⟨[], rfl, rfl, fun k h eq => by simp at eq⟩
  | cons j l ih =>
    have ih := fun {hs} => ih (i + 1) (hs := hs) fun j h => known j (List.mem_cons_of_mem _ h)
    have build : ∀ {h h' : ResolvedHost} {t : List ResolvedHost}, resolveImports .frontier (i + 1) l = .ok t →
        ((resolveImports .frontier (i + 1) (l.map (renImport ρ)) >>= fun t => pure (h' :: t)) =
          resolveImports .frontier i ((j :: l).map (renImport ρ))) →
        Follows m ρ h.function h'.function → hs = h :: t → ∃ hs', resolveImports .frontier i ((j :: l).map (renImport ρ)) = .ok hs' ∧
          hs'.length = hs.length ∧ ∀ (k : Nat) (h : ResolvedHost), hs[k]? = some h →
            ∃ h' : ResolvedHost, hs'[k]? = some h' ∧ Follows m ρ h.function h'.function := by
      intro h h' t more eq follows same
      obtain ⟨t', more', len, rest⟩ := ih more
      subst same
      refine ⟨h' :: t', by rw [← eq, more']; rfl, by simp [len], fun k => ?_⟩
      cases k with
      | zero => intro h eq; cases eq; exact ⟨h', rfl, follows⟩
      | succ k => intro h eq; exact rest k h eq
    rw [resolveImports] at res
    dsimp only at res
    split at res
    · next op key =>
      have key' : (renImport ρ j).key = .runtime (renOp ρ op) := by rw [renImport_key, key]
      have sig : (renImport ρ j).signature = j.signature := (renImport_wire ρ j).2.1
      split at res
      · cases res
      next fine =>
      split at res
      case h_2 => cases res
      next fn found =>
      split at res
      · cases res
      next shape =>
      obtain ⟨t, more, res⟩ := ok_bind (x := resolveImports .frontier (i + 1) l) res
      cases res
      obtain ⟨fn', found', ps, rs⟩ := hostFn_ren (ρ := ρ) found
      refine build (h' := { key := (renImport ρ j).key, function := fn' }) more ?_ ⟨ps, rs, fun st args N =>
        operation_ren S (slots_apart S.toApart ok) (known j (by simp) op key) found found' N args⟩ rfl
      rw [List.map_cons, resolveImports]
      simp only [hostFnIn?, key', sig, renOp_signature, renOp_wellFormed, fine, found', ps, rs, shape, Bool.false_eq_true, ite_false]
      rfl
    · next n key =>
      have same : renImport ρ j = j := by unfold renImport; rw [key]
      split at res
      case h_2 => cases res
      next types ext =>
      split at res
      · cases res
      next size =>
      split at res
      · next none_ =>
        obtain ⟨t, more, res⟩ := ok_bind (x := resolveImports .frontier (i + 1) l) res
        cases res
        refine build (h' := ⟨j.key, externalVoidFn _⟩) more ?_ (externalVoid_ren m _) rfl
        rw [List.map_cons, resolveImports, same]
        simp only [key, ext, size, none_, Bool.false_eq_true, ite_false]
        rfl
      · next k one =>
        obtain ⟨t, more, res⟩ := ok_bind (x := resolveImports .frontier (i + 1) l) res
        cases res
        refine build (h' := ⟨j.key, externalFn _ k⟩) more ?_ (external_ren m _ _) rfl
        rw [List.map_cons, resolveImports, same]
        simp only [key, ext, size, one, Bool.false_eq_true, ite_false]
        rfl
      · cases res

/-- The environments of the two modules have the same slots, and each slot does the same. -/
theorem resolveHosts_ren {m : Mod} (S : Separate m ρ) (known : ∀ op ∈ m.runtimeOperations, Declared m op)
    (first : ∀ i ∈ m.imports, ∀ op, i.key = .runtime op → op ∈ m.runtimeOperations) {hs : FirTalos.Concrete.ResolvedHosts}
    (res : FirTalos.Concrete.resolveHosts m = .ok hs) :
    ∃ hs' : FirTalos.Concrete.ResolvedHosts, FirTalos.Concrete.resolveHosts (renMod m ρ) = .ok hs' ∧ hs'.env.funcs.length = hs.env.funcs.length ∧
      ∀ (k : Nat) f, hs.env.funcs[k]? = some f → ∃ f', hs'.env.funcs[k]? = some f' ∧ Follows m ρ f f' := by
  unfold FirTalos.Concrete.resolveHosts FirTalos.Concrete.resolveHostsIn at res
  split at res
  case h_2 => cases res
  next ok =>
  obtain ⟨l, imports, res⟩ := ok_bind res
  cases res
  obtain ⟨l', imports', len, each⟩ := resolveImports_ren S ok _ 0
    (fun j h op key => known op (first j (by simpa using h) op key)) imports
  refine ⟨⟨l'⟩, ?_, by simp [FirTalos.Concrete.ResolvedHosts.env, len], fun k f at_ => ?_⟩
  · unfold FirTalos.Concrete.resolveHosts FirTalos.Concrete.resolveHostsIn
    rw [valid_ren S ok]
    have is : (renMod m ρ).imports.toList = m.imports.toList.map (renImport ρ) := by
      rw [renMod_eq]; dsimp only; rw [Array.toList_map]
    rw [is, imports']; rfl
  · simp only [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map] at at_ ⊢
    obtain ⟨h, here, rfl⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨h', at_', follows⟩ := each k h here
    exact ⟨h'.function, by rw [at_']; rfl, follows⟩

/-- The first states of the two hosts. -/
theorem initialHost_ren {m : Mod} (A : Apart m ρ) (ok : validateModule m = .ok ()) (e : ConcreteExternalImpl) :
    FirTalos.Concrete.initialHost (renMod m ρ) e = renHost ρ (FirTalos.Concrete.initialHost m e) := by
  have slots : cacheDeclarations (renMod m ρ) = (cacheDeclarations m).map fun s => (ρ s.1, s.2) := by
    unfold cacheDeclarations
    have is : (renMod m ρ).initializers.toList = m.initializers.toList.map ρ := by
      rw [renMod_eq]; dsimp only; rw [Array.toList_map]
    rw [is]
    have known := initializers_known ok
    generalize m.initializers.toList = l at known
    induction l with
    | nil => rfl
    | cons n l ih =>
      obtain ⟨s, sig⟩ := known n (by simp)
      obtain ⟨k, found⟩ := resolved_of_signature sig
      have sig' : (renMod m ρ).callSignature? (.declaration (ρ n)) = some s := by
        rw [← sig]; exact signature_ren A found
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih fun n h => known n (List.mem_cons_of_mem _ h)]
      simp only [sig, sig', Option.bind_eq_bind, Option.bind_some]
      cases s.results[0]? <;> rfl
  have globals : ConcreteGlobals.declare ((cacheDeclarations m).map fun s => (ρ s.1, s.2)) =
      renSlots ρ (ConcreteGlobals.declare (cacheDeclarations m)) := by
    unfold ConcreteGlobals.declare renSlots
    rw [List.map_map, List.map_map]; rfl
  unfold FirTalos.Concrete.initialHost
  rw [slots, globals]
  rfl

theorem initialHost_named {m : Mod} {e : ConcreteExternalImpl}
    (blind : ∀ q rt g, e.call q { rt with globals := g } = e.call q rt) (w : Wasm.Module) :
    Named m (FirTalos.Concrete.initialStore m w e) := by
  refine ⟨rfl, ?_, fun a h => (nomatch h), blind⟩
  change ConcreteGlobals.staticLayout (ConcreteGlobals.declare (cacheDeclarations m)) = _
  unfold ConcreteGlobals.staticLayout ConcreteGlobals.declare
  rw [List.map_map]; exact List.map_id _

end

end FirTalos.Renaming

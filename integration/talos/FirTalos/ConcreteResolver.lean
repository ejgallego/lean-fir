import FirTalos.ConcreteRuntime

namespace FirTalos.Concrete

open Fir.Wasm

deriving instance ReflBEq, LawfulBEq for Signature

/-- Heap boxing uses the concrete boxed-scalar layout below. Floating lanes,
captures, caches, projections, and packed fields remain bit-exact; only an
explicit source `box` or `unbox` passes their bits through this enum. -/
private def boxedScalarKind? :
    AbiKind → Option Fir.Wasm.Concrete.BoxedScalarKind
  | .uint8 => some Fir.Wasm.Concrete.BoxedScalarKind.uint8
  | .uint16 => some Fir.Wasm.Concrete.BoxedScalarKind.uint16
  | .uint32 => some Fir.Wasm.Concrete.BoxedScalarKind.uint32
  | .uint64 => some Fir.Wasm.Concrete.BoxedScalarKind.uint64
  | .usize => some Fir.Wasm.Concrete.BoxedScalarKind.usize
  | .float32 => some Fir.Wasm.Concrete.BoxedScalarKind.float32
  | .float => some Fir.Wasm.Concrete.BoxedScalarKind.float
  | _ => none

private def packedScalarKind : AbiKind → Bool
  | .uint8 | .uint16 | .uint32 | .uint64 | .float32 | .float => true
  | _ => false

private def representedKind : AbiKind → Bool
  | _ => true

/-- Resolve one supported semantic runtime identity to the executable W6 host
that owns concrete linear memory. No semantic runtime or handle table is
available to any returned function. -/
def hostFn? : RuntimeOp → Option (Wasm.HostFn Host)
  | .literal value _ =>
      match value with
      | .nat value => some (naturalLiteralFn value)
      | .str value => some (stringLiteralFn value)
      | _ => none
  | .allocCtor info fields result => some (allocCtorFn info fields result)
  | .objectProj index _ => some (objectProjFn index)
  | .usizeProj index => some (usizeProjFn index)
  | .scalarProj width offset kind =>
      if packedScalarKind kind then some (scalarProjFn width offset kind) else none
  | .cacheSet declaration kind =>
      if representedKind kind then some (cacheSetFn declaration kind) else none
  | .partialApply function arity fixed fields result =>
      if fields.all representedKind && representedKind result then
        some (partialApplyFn function arity fixed fields result)
      else none
  | .closureApply _ _ => none
  | .closureMatches function arity fixed =>
      some (closureMatchesFn function arity fixed)
  | .closureProj function arity fixed index result =>
      if representedKind result then
        some (closureProjFn function arity fixed index result)
      else none
  | .reset objectFields => some (resetFn objectFields)
  | .reuse info updateHeader fields result =>
      some (reuseFn info updateHeader fields result)
  | .box scalar result =>
      (boxedScalarKind? scalar).map fun kind => boxFn kind result
  | .unbox scalar => (boxedScalarKind? scalar).map unboxFn
  | .isShared => some isSharedFn
  | .objectSet index field => some (objectSetFn index field)
  | .usizeSet index => some (usizeSetFn index)
  | .scalarSet width offset kind =>
      if packedScalarKind kind then some (scalarSetFn width offset kind) else none
  | .setTag tag => some (setTagFn tag)
  | .inc amount check => some (incrementFn amount check)
  | .dec amount check objectFields? =>
      some (decrementFn amount check objectFields?)
  | .delete => some deleteFn
  | .getTag => some getTagFn

/-- Every generated reset identity resolves to the count-indexed concrete
reset host. -/
@[simp] theorem hostFn?_reset (count : Nat) :
    hostFn? (.reset count) = some (resetFn count) := rfl

/-- Every concrete boxed-scalar kind resolves to its matching typed-unbox
host. This is the public proof boundary for the resolver's private scalar
classification table. -/
@[simp] theorem hostFn?_unbox_abiKind (kind : Fir.Wasm.Concrete.BoxedScalarKind) :
    hostFn? (.unbox kind.abiKind) = some (unboxFn kind) := by
  cases kind <;> rfl

/-- Every concrete boxed-scalar kind resolves to its matching boxing host.
The result kind remains an explicit part of the generated runtime identity. -/
@[simp] theorem hostFn?_box_abiKind
    (kind : Fir.Wasm.Concrete.BoxedScalarKind) (resultKind : AbiKind) :
    hostFn? (.box kind.abiKind resultKind) =
      some (boxFn kind resultKind) := by
  cases kind <;> rfl

/-- The concrete resolver implements exactly the four packed-integer scalar
setter kinds used by the W6 scalar-mutation refinement theorem. This public
boundary keeps the resolver's classification function private. -/
theorem hostFn?_scalarSet_of_packedInteger
    {slotIndex byteOffset : Nat} {kind : AbiKind}
    (supported :
      kind = .uint8 ∨ kind = .uint16 ∨ kind = .uint32 ∨ kind = .uint64) :
    hostFn? (.scalarSet slotIndex byteOffset kind) =
      some (scalarSetFn slotIndex byteOffset kind) := by
  rcases supported with rfl | rfl | rfl | rfl <;> rfl

/-- Every integer or floating packed scalar kind resolves to the same
bit-preserving, width-indexed projection host. -/
theorem hostFn?_scalarProj_of_packedScalar
    {slotIndex byteOffset : Nat} {kind : AbiKind}
    (supported :
      kind = .uint8 ∨ kind = .uint16 ∨ kind = .uint32 ∨
      kind = .uint64 ∨ kind = .float32 ∨ kind = .float) :
    hostFn? (.scalarProj slotIndex byteOffset kind) =
      some (scalarProjFn slotIndex byteOffset kind) := by
  rcases supported with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every integer or floating packed scalar kind resolves to the executable
setter that stores its exact physical bits in the checked packed region. -/
theorem hostFn?_scalarSet_of_packedScalar
    {slotIndex byteOffset : Nat} {kind : AbiKind}
    (supported :
      kind = .uint8 ∨ kind = .uint16 ∨ kind = .uint32 ∨
      kind = .uint64 ∨ kind = .float32 ∨ kind = .float) :
    hostFn? (.scalarSet slotIndex byteOffset kind) =
      some (scalarSetFn slotIndex byteOffset kind) := by
  rcases supported with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

inductive ResolverError where
  | invalidModule (error : SymbolicError)
  | malformedRuntimeImport (index : Nat)
  | unsupportedRuntimeImport (index : Nat) (operation : RuntimeOp)
  | malformedExternalImport (index : Nat) (declaration : Lean.Name)
  deriving Inhabited, BEq

/-- One positional import paired with the exact concrete executable selected
from its stable runtime identity. -/
structure ResolvedHost where
  key : ImportKey
  function : Wasm.HostFn Host

def ResolvedHost.contract (resolved : ResolvedHost) : Wasm.HostContract Host :=
  fun initial args result => result = resolved.function.invoke initial args

structure ResolvedHosts where
  hosts : List ResolvedHost

def ResolvedHosts.env (resolved : ResolvedHosts) : Wasm.HostEnv Host :=
  { funcs := resolved.hosts.map (·.function) }

def ResolvedHosts.spec (resolved : ResolvedHosts) : Wasm.HostSpec Host :=
  { contracts := resolved.hosts.map (·.contract) }

/-- The concrete runtime combines each generated value global and its Wasm
initialized flag into one typed optional slot. Derive those slots from the
same cached declarations used by lowering. -/
def cacheDeclarations (source : Fir.Wasm.Module) :
    List (Lean.Name × AbiKind) :=
  source.initializers.toList.filterMap fun name => do
    let signature ← source.callSignature? (.declaration name)
    let kind ← signature.results[0]?
    return (name, kind)

/-- Closure target ids are explicit, retained module metadata. Keeping the
source names in the host table lets checked closure metadata recover the exact
semantic declaration even after the runtime operation that first introduced a
target has been internalized. -/
def closureDispatch (source : Fir.Wasm.Module) :
    Fir.Wasm.Concrete.ClosureDispatchTable :=
  source.closureDispatch

/-- Capture descriptors are explicit, retained module metadata. Resident
`partialApply` helpers still write descriptor ids into closure headers after
their corresponding runtime imports have disappeared. -/
def closureDescriptors (source : Fir.Wasm.Module) :
    Fir.Wasm.Concrete.ClosureDescriptorTable :=
  source.closureDescriptors

/-- Prepare host-owned runtime state for a validated module. Physical Wasm
globals remain in Talos's store; this table is the typed concrete counterpart
used by `cacheSet`. -/
def initialHost (source : Fir.Wasm.Module)
    (externals : Fir.Wasm.Concrete.ConcreteExternalImpl :=
      rejectExternalImpl) : Host :=
  { runtime := {
      globals := Fir.Wasm.Concrete.ConcreteGlobals.declare
        (cacheDeclarations source) }
    closureDispatch := closureDispatch source
    closureDescriptors := closureDescriptors source
    externals }

def initialStore (source : Fir.Wasm.Module) (target : Wasm.Module)
    (externals : Fir.Wasm.Concrete.ConcreteExternalImpl :=
      rejectExternalImpl) :
    Wasm.Store Host :=
  { target.initialStore (α := Host) with host := initialHost source externals }

private def resolveImports (index : Nat) :
    List Import → Except ResolverError (List ResolvedHost)
  | [] => .ok []
  | sourceImport :: imports => do
      let resolved ←
        match sourceImport.key with
        | .runtime operation =>
            if sourceImport.signature != operation.signature || !operation.abiWellFormed then
              throw (.malformedRuntimeImport index)
            let some function := hostFn? operation |
              throw (.unsupportedRuntimeImport index operation)
            if function.params != operation.signature.params.toList.map FirTalos.abiKind ||
                function.results !=
                  operation.signature.results.toList.map FirTalos.abiKind then
              throw (.malformedRuntimeImport index)
            pure { key := sourceImport.key, function }
        | .external declaration =>
            let some types := sourceImport.externalTypes? |
              throw (.malformedExternalImport index declaration)
            if types.params.size != sourceImport.signature.params.size then
              throw (.malformedExternalImport index declaration)
            let operation : ExternalOperation := {
              name := declaration
              paramTypes := types.params
              resultType := types.result
              signature := sourceImport.signature }
            match sourceImport.signature.results.toList with
            | [] =>
                pure {
                  key := sourceImport.key
                  function := externalVoidFn operation }
            | [resultKind] =>
                pure {
                  key := sourceImport.key
                  function := externalFn operation resultKind }
            | _ =>
                throw (.malformedExternalImport index declaration)
      return resolved :: (← resolveImports (index + 1) imports)

private theorem resolveImports_cons_runtime_eq_ok
    {index : Nat} {imp : Import} {rest : List Import} {resolved : List ResolvedHost}
    {operation : RuntimeOp}
    (hkey : imp.key = .runtime operation)
    (h : resolveImports index (imp :: rest) = .ok resolved) :
    ∃ function tail,
      imp.signature = operation.signature ∧
      hostFn? operation = some function ∧
      resolveImports (index + 1) rest = .ok tail ∧
      resolved = { key := imp.key, function } :: tail := by
  simp only [resolveImports, hkey, Bind.bind, Except.bind, pure, Except.pure,
    throw] at h
  split at h
  · simp at h
  · rename_i hsig
    have sigEq : imp.signature = operation.signature :=
      (by simpa [Bool.or_eq_true, bne_iff_ne] using hsig :
        imp.signature = operation.signature ∧ operation.abiWellFormed = true).1
    cases hfn : hostFn? operation with
    | none => simp [hfn] at h
    | some function =>
        simp only [hfn] at h
        split at h
        · simp at h
        · cases htail : resolveImports (index + 1) rest with
          | error e => simp [htail] at h
          | ok tail =>
              simp only [htail, Except.ok.injEq] at h
              exact ⟨function, tail, sigEq, rfl, rfl, by simpa [hkey] using h.symm⟩

private theorem resolveImports_cons_external_eq_ok
    {index : Nat} {imp : Import} {rest : List Import} {resolved : List ResolvedHost}
    {declaration : Lean.Name}
    (hkey : imp.key = .external declaration)
    (h : resolveImports index (imp :: rest) = .ok resolved) :
    ∃ types resultKind? tail,
      imp.externalTypes? = some types ∧
      imp.signature.results =
        (match resultKind? with | none => #[] | some k => #[k]) ∧
      types.params.size = imp.signature.params.size ∧
      resolveImports (index + 1) rest = .ok tail ∧
      resolved = {
        key := imp.key
        function := match resultKind? with
          | none => externalVoidFn {
              name := declaration
              paramTypes := types.params
              resultType := types.result
              signature := imp.signature }
          | some resultKind => externalFn {
              name := declaration
              paramTypes := types.params
              resultType := types.result
              signature := imp.signature } resultKind } :: tail := by
  simp only [resolveImports, hkey, Bind.bind, Except.bind, pure, Except.pure,
    throw] at h
  cases htypes : imp.externalTypes? with
  | none => simp [htypes] at h
  | some types =>
      simp only [htypes] at h
      split at h
      · simp at h
      · rename_i hparams
        have paramsEq : types.params.size = imp.signature.params.size := by
          simpa using hparams
        cases hres : imp.signature.results.toList with
        | nil =>
            simp only [hres] at h
            cases htail : resolveImports (index + 1) rest with
            | error e => simp [htail] at h
            | ok tail =>
                simp only [htail, Except.ok.injEq] at h
                exact ⟨types, none, tail, rfl,
                  Array.toList_inj.mp (by simpa using hres), paramsEq, rfl,
                  by simpa [hkey] using h.symm⟩
        | cons resultKind restRes =>
            cases restRes with
            | nil =>
                simp only [hres] at h
                cases htail : resolveImports (index + 1) rest with
                | error e => simp [htail] at h
                | ok tail =>
                    simp only [htail, Except.ok.injEq] at h
                    exact ⟨types, some resultKind, tail, rfl,
                      Array.toList_inj.mp (by simpa using hres), paramsEq, rfl,
                      by simpa [hkey] using h.symm⟩
            | cons _ _ =>
                simp [hres] at h

/-- Validate and resolve every source import in declaration order. A successful
result is sufficient to instantiate the adapted Talos module with the W6
linear-memory host; unsupported fragment cases fail before execution. -/
def resolveHosts (source : Fir.Wasm.Module) : Except ResolverError ResolvedHosts := do
  match validateModule source with
  | .ok _ => pure ()
  | .error error => throw (.invalidModule error)
  return { hosts := ← resolveImports 0 source.imports.toList }

theorem ResolvedHosts.satisfies (resolved : ResolvedHosts) (module : Wasm.Module)
    (aligned : module.imports.length = resolved.hosts.length) :
    resolved.env.Satisfies module resolved.spec := by
  intro i hi
  have hresolved : i < resolved.hosts.length := by omega
  let host := resolved.hosts[i]
  refine ⟨host.function, host.contract, ?_, ?_, ?_⟩
  · simp [ResolvedHosts.env, host, hresolved]
  · simp [ResolvedHosts.spec, host, hresolved]
  · intro store args
    rfl

private theorem resolveImports_keys {index : Nat}
    {imports : List Import} {resolved : List ResolvedHost}
    (h : resolveImports index imports = .ok resolved) :
    resolved.map (·.key) = imports.map (·.key) := by
  induction imports generalizing index resolved with
  | nil =>
    simp only [resolveImports, Except.ok.injEq] at h
    subst resolved
    rfl
  | cons imp rest ih =>
    cases hkey : imp.key with
    | runtime operation =>
        obtain ⟨_, tail, _, _, htail, rfl⟩ :=
          resolveImports_cons_runtime_eq_ok hkey h
        simp only [List.map_cons]
        exact congrArg (imp.key :: ·) (ih htail)
    | external declaration =>
        obtain ⟨_, _, tail, _, _, _, htail, rfl⟩ :=
          resolveImports_cons_external_eq_ok hkey h
        simp only [List.map_cons]
        exact congrArg (imp.key :: ·) (ih htail)
/-- Successful concrete resolution retains every positional import identity,
including repeated identities; it does not deduplicate or reorder imports. -/
theorem resolveHosts_preserves_import_keys
    {source : Fir.Wasm.Module} {hosts : ResolvedHosts}
    (resolved : resolveHosts source = .ok hosts) :
    hosts.hosts.map (·.key) = source.imports.toList.map (·.key) := by
  cases valid : validateModule source <;>
    simp [resolveHosts, valid, Bind.bind, Except.bind, pure, Except.pure,
      throw] at resolved
  cases selected : resolveImports 0 source.imports.toList <;>
    simp [selected] at resolved
  subst hosts
  exact resolveImports_keys selected

/-- Host count is derived from exact positional identities, not supplied by a
client attempting to instantiate a compiler theorem. -/
theorem resolveHosts_preserves_import_count
    {source : Fir.Wasm.Module} {hosts : ResolvedHosts}
    (resolved : resolveHosts source = .ok hosts) :
    hosts.hosts.length = source.imports.size := by
  simpa using congrArg List.length (resolveHosts_preserves_import_keys resolved)

/-- Select the concrete host at the original import slot. This records exact
identity and position; operation-contract correspondence is a separate fact. -/
theorem resolveHosts_import_key_at
    {source : Fir.Wasm.Module} {hosts : ResolvedHosts}
    (resolved : resolveHosts source = .ok hosts)
    {index : Nat} {sourceImport : Import}
    (found : source.imports[index]? = some sourceImport) :
    ∃ host, hosts.hosts[index]? = some host ∧ host.key = sourceImport.key := by
  have keyAt := congrArg (fun keys => keys[index]?)
    (resolveHosts_preserves_import_keys resolved)
  simp only [List.getElem?_map, Array.getElem?_toList, found, Option.map_some] at keyAt
  cases selected : hosts.hosts[index]? with
  | none => simp [selected] at keyAt
  | some host =>
    exact ⟨host, rfl, by simpa [selected] using keyAt⟩

private theorem resolveImports_runtime_at {offset : Nat}
    {imports : List Import} {resolved : List ResolvedHost}
    (h : resolveImports offset imports = .ok resolved)
    {index : Nat} {sourceImport : Import} {operation : RuntimeOp}
    (found : imports[index]? = some sourceImport)
    (runtime : sourceImport.key = .runtime operation) :
    ∃ host, resolved[index]? = some host ∧
      hostFn? operation = some host.function ∧
      sourceImport.signature = operation.signature := by
  induction imports generalizing offset resolved index with
  | nil => simp at found
  | cons imp rest ih =>
    cases hkey : imp.key with
    | runtime actualOp =>
        obtain ⟨function, tail, sigEq, hfn, htail, rfl⟩ :=
          resolveImports_cons_runtime_eq_ok hkey h
        cases index with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at found
            subst sourceImport
            rw [hkey] at runtime
            cases runtime
            exact ⟨_, rfl, hfn, sigEq⟩
        | succ index =>
            simp only [List.getElem?_cons_succ] at found ⊢
            exact ih htail found
    | external declaration =>
        obtain ⟨_, _, tail, _, _, _, htail, rfl⟩ :=
          resolveImports_cons_external_eq_ok hkey h
        cases index with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at found
            subst sourceImport
            rw [hkey] at runtime
            cases runtime
        | succ index =>
            simp only [List.getElem?_cons_succ] at found ⊢
            exact ih htail found

/-- Successful concrete resolution selects the actual executable runtime host
at the original import slot, with the exact semantic signature. This is the
contract-selection fact beyond positional key preservation. -/
theorem resolveHosts_runtime_at
    {source : Fir.Wasm.Module} {hosts : ResolvedHosts}
    (resolved : resolveHosts source = .ok hosts)
    {index : Nat} {sourceImport : Import} {operation : RuntimeOp}
    (found : source.imports[index]? = some sourceImport)
    (runtime : sourceImport.key = .runtime operation) :
    ∃ host, hosts.hosts[index]? = some host ∧
      hostFn? operation = some host.function ∧
      sourceImport.signature = operation.signature := by
  cases valid : validateModule source <;>
    simp [resolveHosts, valid, Bind.bind, Except.bind, pure, Except.pure,
      throw] at resolved
  cases selected : resolveImports 0 source.imports.toList <;>
    simp [selected] at resolved
  subst hosts
  exact resolveImports_runtime_at selected (by simpa using found) runtime

private theorem resolveImports_external_at {offset : Nat}
    {imports : List Import} {resolved : List ResolvedHost}
    (h : resolveImports offset imports = .ok resolved)
    {index : Nat} {sourceImport : Import} {name : Lean.Name}
    (found : imports[index]? = some sourceImport)
    (external : sourceImport.key = .external name) :
    ∃ types resultKind? host,
      sourceImport.externalTypes? = some types ∧
      sourceImport.signature.results =
        (match resultKind? with | none => #[] | some k => #[k]) ∧
      types.params.size = sourceImport.signature.params.size ∧
      resolved[index]? = some host ∧
      host.function = (match resultKind? with
        | none => externalVoidFn {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature }
        | some resultKind => externalFn {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature } resultKind) := by
  induction imports generalizing offset resolved index with
  | nil => simp at found
  | cons imp rest ih =>
    cases hkey : imp.key with
    | runtime operation =>
        obtain ⟨_, tail, _, _, htail, rfl⟩ :=
          resolveImports_cons_runtime_eq_ok hkey h
        cases index with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at found
            subst sourceImport
            rw [hkey] at external
            cases external
        | succ index =>
            simp only [List.getElem?_cons_succ] at found ⊢
            exact ih htail found
    | external declaration =>
        obtain ⟨types, resultKind?, tail, htypes, hres, paramsEq, htail, rfl⟩ :=
          resolveImports_cons_external_eq_ok hkey h
        cases index with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at found
            subst sourceImport
            rw [hkey] at external
            cases external
            exact ⟨types, resultKind?, _, htypes, hres, paramsEq, rfl, rfl⟩
        | succ index =>
            simp only [List.getElem?_cons_succ] at found ⊢
            exact ih htail found

/-- Successful resolution selects the external host built from the exact
source import metadata at its original position, supporting both zero-result
(`void`) and single-result validated external imports. -/
theorem resolveHosts_external_at
    {source : Fir.Wasm.Module} {hosts : ResolvedHosts}
    (resolved : resolveHosts source = .ok hosts)
    {index : Nat} {sourceImport : Import} {name : Lean.Name}
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external name) :
    ∃ types resultKind? host,
      sourceImport.externalTypes? = some types ∧
      sourceImport.signature.results =
        (match resultKind? with | none => #[] | some k => #[k]) ∧
      types.params.size = sourceImport.signature.params.size ∧
      hosts.hosts[index]? = some host ∧
      host.function = (match resultKind? with
        | none => externalVoidFn {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature }
        | some resultKind => externalFn {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature } resultKind) := by
  cases valid : validateModule source <;>
    simp [resolveHosts, valid, Bind.bind, Except.bind, pure, Except.pure,
      throw] at resolved
  cases selected : resolveImports 0 source.imports.toList <;>
    simp [selected] at resolved
  subst hosts
  exact resolveImports_external_at selected (by simpa using found) external

end FirTalos.Concrete

module

public import Lean.Compiler.LCNF.Specialize
public import Lean.EnvExtension
import Lean.Compiler.IR.CompilerM
import all Lean.Compiler.ClosedTermCache
import all Lean.Compiler.LCNF.Specialize
import all Lean.Compiler.NameDemangling
import all Lean.ConstTrie
import all Lean.Environment

public section

namespace Fir.Wasm.Emit.CompilerPrivate

open Lean
open Lean.Compiler

/--
Recover the caller contexts embedded by Lean's generic LCNF specializer.

`LCNF.Specialize.mkSpecDecl` names a specialization by appending `._at_.`,
the declaration currently being compiled, and a `spec_N` component to the
specialized declaration's name. Reuse Lean's demangler primitives so FIR
follows that compiler convention instead of parsing a rendered name.

Candidates are returned from the innermost context out. Callers still require
source-environment validation.
-/
def specializationCallerCandidates (name : Name) : Array Name := Id.run do
  let parts := Lean.Name.Demangle.nameToNameParts name
  let mut candidates : Array Name := #[]
  for index in [:parts.size] do
    unless parts[index]! == .str "_at_" do continue
    let start := index + 1
    let mut stop := start
    while h : stop < parts.size do
      if Lean.Name.Demangle.isSpecIndex parts[stop] then break
      stop := stop + 1
    if stop == start || stop == parts.size then continue
    let candidate := Lean.Name.Demangle.namePartsToName
      (parts.extract start stop)
    unless candidate.isAnonymous || candidates.contains candidate do
      candidates := candidates.push candidate
  return candidates.reverse

/-- Recover the generic declaration before each `._at_.` caller marker. -/
def specializationCalleeCandidates (name : Name) : Array Name := Id.run do
  let parts := Lean.Name.Demangle.nameToNameParts name
  let mut candidates : Array Name := #[]
  for index in [:parts.size] do
    unless parts[index]! == .str "_at_" do continue
    if index == 0 then continue
    let candidate := Lean.Name.Demangle.namePartsToName (parts.extract 0 index)
    unless candidate.isAnonymous || candidates.contains candidate do
      candidates := candidates.push candidate
  return candidates.reverse

private def erasePrivateHeader? : Name → Option Name
  | name@(.str parent component) =>
      if name == Lean.privateHeader then
        some .anonymous
      else
        return .str (← erasePrivateHeader? parent) component
  | _ => none

/--
Recover the module component of a Lean private declaration name.

Lean constructs private declarations as `_private.<module>.0.<user-name>`.
Use `privatePrefix?` to find that structural boundary, then remove exactly
Lean's `privateHeader`; do not infer module ownership from rendered-name
prefixes. This is useful for generated specializations whose leading private
prefix belongs to the generic callee while a caller embedded after `._at_.`
belongs to another module.
-/
def privateNameModule? (name : Name) : Option Name := do
  let .num parent 0 ← Lean.privatePrefix? name | none
  let moduleName ← erasePrivateHeader? parent
  guard !moduleName.isAnonymous
  return moduleName

private partial def sourceDeclarationAncestor? (sourceNames : Std.HashSet Name) (name : Name) :
    Option Name :=
  if sourceNames.contains name then
    some name
  else if name.isAnonymous then
    none
  else
    sourceDeclarationAncestor? sourceNames name.getPrefix

private def generatedNameOwnedBy (env : Environment)
    (sourceRoots sourceNames : Std.HashSet Name) (name : Name) : Bool := Id.run do
  let callers := specializationCallerCandidates name
  if !callers.isEmpty then
    return callers.any sourceRoots.contains
  if (env.getModuleIdxFor? name).isNone then return false
  return (sourceDeclarationAncestor? sourceNames name).any sourceRoots.contains

-- Lean 4.37 indexes module provenance in its imported tries. Edit just the
-- indexed path, including the single-module subtrees that modifyAt skips.
-- Leave a valueless node rather than deleting an edge: the name can itself
-- be the prefix of a different (still imported) declaration.
private def eraseConstEntry (path : Array Name) : Nat → ConstTrie α → ConstTrie α
  | 0, tree => .inner tree.key tree.children
  | i + 1, tree =>
    match Lean.findChildIdx? tree.children ConstTrie.key path[i]! with
    | none => tree
    | some j => .mk tree.key tree.val?
      (tree.children.modify j (eraseConstEntry path i))

private def eraseImportedEntry (path : Array Name) : Nat → ImportedTree α → ImportedTree α
  | i, .mod index tree => .mod index (eraseConstEntry path i tree)
  | 0, .merged key _ children => .merged key none children
  | 0, .lazy key _ children => .lazy key none children
  | i + 1, .merged key entry children =>
    match Lean.findChildIdx? children ImportedTree.key path[i]! with
    | none => .merged key entry children
    | some j => .merged key entry (children.modify j (eraseImportedEntry path i))
  | i + 1, .lazy key entry children =>
    let children := children.get
    match Lean.findChildIdx? children ImportedTree.key path[i]! with
    | none => .merged key entry children
    | some j => .merged key entry (children.modify j (eraseImportedEntry path i))

-- Check both a shared-prefix node and a single-module subtree. A removed name
-- may be a prefix of declarations that still carry their original module IDs.
#guard
  let imported := ImportedConsts.mergeModuleTreesLazy
    #[(7, ConstTrie.ofNames #[`root, `root.left, `root.left.child]),
      (8, ConstTrie.ofNames #[`root.right])]
  let sharedPath := Lean.prefixesOf `root
  let localPath := Lean.prefixesOf `root.left
  let tree := eraseImportedEntry localPath localPath.size
    (eraseImportedEntry sharedPath sharedPath.size imported.tree)
  let modified : ImportedConsts Unit := { tree }
  (imported.findEntry? `root).map Prod.snd == some 7 &&
  (modified.findEntry? `root).isNone && (modified.findEntry? `root.left).isNone &&
  (modified.findEntry? `root.left.child).map Prod.snd == some 7 &&
  (modified.findEntry? `root.right).map Prod.snd == some 8

/--
Forget precisely the compiler state generated on behalf of the source roots
being recompiled. Upstream never imports a module's own saved LCNF phases while
compiling it; FIR's source view does, so leaving these entries visible makes a
fresh root resolve stale `_redArg`, closed-term, or specialization declarations
from the imported module.

The roots themselves are hidden as well: otherwise recursive calls consult the
imported mono declaration and can be rewritten to a stale `_redArg` child. An
ordinary generated descendant belongs to its nearest real source declaration
in the owning module's `constNames` index. Do not search `env.constants`:
compiler-generated closed terms are themselves environment constants and
would stop that search too early. Do not use a plain name prefix either:
nested source declarations such as a `where` helper compile independently.
Specializations instead use the caller provenance encoded by Lean after
`._at_.`; their apparent module may be the private namespace of the generic
callee, so it is not an ownership constraint.
Unrelated helpers from the same module remain imported. They are ordinary
dependencies of this synthetic unit and can be discovered and compiled in a
later unit. This is intentionally rooted in Lean's generated-name conventions,
not in a textual suffix list.

Candidate mappings come from the selected modules' olean and IR declarations
and the two compiler caches. RC1 builds the imported-extra trie from the IR
part when available, so the olean's `extraConstNames` alone misses helpers
such as `Array.appendList._redArg`. The per-module IR declaration rows supply
the additional names without scanning the imported tries.

The synthetic FIR unit cannot reuse an imported specialization or closed-term
cache entry: unlike Lean's native linker, it has no object code containing the
generated declaration named by that entry. A specialization key may also name
a helper owned by an unrelated imported caller. Preserve unrelated declaration
mappings for direct dependencies, but start both caches empty so Lean generates
helpers in the selected source unit and repopulates the caches normally during
that compilation.
-/
def forgetGeneratedCompilerModuleMappings (env : Environment)
    (moduleIndices : Array ModuleIdx) (sourceRoots : Array Name) : BaseIO Environment := do
  let sourceRootSet := sourceRoots.foldl
    (init := Std.HashSet.emptyWithCapacity sourceRoots.size) (·.insert ·)
  let sourceNames := moduleIndices.foldl
    (init := Std.HashSet.emptyWithCapacity (moduleIndices.size * 128))
    fun names moduleIndex =>
      env.header.moduleData[moduleIndex]!.constNames.foldl (·.insert ·) names
  -- Inductives/constructors own persisted representation metadata, not cached
  -- function bodies. A constructor can also be an extern source root (e.g. for
  -- boxed-wrapper generation); retain its defining-module identity in every
  -- erasure path so upstream metadata queries still resolve imported entries.
  let hasTypeMetadata := fun name => match env.find? name with
    | some (.inductInfo _) | some (.ctorInfo _) => true
    | _ => false
  let isOwned := fun name =>
    !hasTypeMetadata name && generatedNameOwnedBy env sourceRootSet sourceNames name
  let evict := sourceRoots.foldl (init := Std.HashSet.emptyWithCapacity sourceRoots.size)
    fun names name => if hasTypeMetadata name then names else names.insert name
  let evict := moduleIndices.foldl (init := evict)
    fun names moduleIndex =>
      let moduleData := env.header.moduleData[moduleIndex]!
      let addOwned := fun names name => if isOwned name then names.insert name else names
      let names := moduleData.extraConstNames.foldl addOwned names
      (Lean.IR.declMapExt.getModuleIREntries env moduleIndex).foldl
        (fun names decl => addOwned names decl.name) names
  let evict := SMap.fold
    (fun names _ name => if isOwned name then names.insert name else names)
    evict (LCNF.Specialize.specCacheExt.getState env)
  let oldClosedCache := Lean.closedTermCacheExt.getState env
  let evict := oldClosedCache.map.foldl (init := evict)
    fun names _ name => if isOwned name then names.insert name else names
  let privateBase := env.base.private
  let mut constants := privateBase.constants
  let mut extras := privateBase.importedExtraConsts
  let mut constantsChanged := false
  let mut extrasChanged := false
  for name in evict do
    let path := Lean.prefixesOf name
    if let some info := constants.map₁.find? name then
      -- Only the imported identity is being reset. Keep the kernel-checked
      -- declaration visible to the synthetic compiler unit as a local entry.
      constants := { constants with
        map₁.tree := eraseImportedEntry path path.size constants.map₁.tree
        map₂ := constants.map₂.insert name info }
      constantsChanged := true
    if (extras.find? name).isSome then
      extras := { extras with tree := eraseImportedEntry path path.size extras.tree }
      extrasChanged := true
  -- The original caches describe immutable imported trees, including warmed
  -- hits. Clone neither their contents nor the process-global cache lifetime.
  if constantsChanged then
    constants := { constants with map₁ := ← constants.map₁.withCache }
  if extrasChanged then
    extras ← extras.withCache
  let env := { env with
    base.private.constants := constants
    base.private.importedExtraConsts := extras }
  let env := SimplePersistentEnvExtension.setState
    LCNF.Specialize.specCacheExt env {}
  return Lean.closedTermCacheExt.setState (asyncMode := .sync) env {}

/-- Match `leanir`'s target-module import phase without exposing Lean's private
`ImportState.moduleNameMap` field to the ordinary FIR source module. -/
def setTargetRuntimePhase (state : ImportState) (moduleName : Name) : ImportState :=
  { state with moduleNameMap := state.moduleNameMap.modify moduleName fun data =>
      if data.module == moduleName then { data with irPhases := .runtime } else data }

/-- Match `leanir`'s direct-import header after privately importing its target
module. Lean keeps the nested environment fields private, so this small bridge
is kept beside the specialization-cache bridge above. -/
def setTargetDirectImports (environment : Environment) (moduleIndex : ModuleIdx) :
    Option Environment := do
  let moduleData ← environment.header.moduleData[moduleIndex]?
  return { environment with base.private.header.imports := moduleData.imports }

end Fir.Wasm.Emit.CompilerPrivate

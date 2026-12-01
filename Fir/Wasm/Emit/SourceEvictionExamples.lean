module

meta import Fir.Wasm.Emit.CompilerPrivate
import all Fir.Wasm.Emit.SourceEvictionFixture
meta import Lean.Elab.Command
import all Lean.ConstTrie
import all Lean.Environment

/-! Inspect the raw RC1 origins in a test module so the production driver
does not have to expose Lean-private environment fields. -/

open Lean Elab Command

private def belowCompactOwner (path : Array Name) : Nat → ImportedTree α → Bool
  | i, .mod .. => i > 0
  | 0, _ => false
  | i + 1, .merged _ _ children =>
    (Lean.findChildIdx? children ImportedTree.key path[i]!).any
      fun child => belowCompactOwner path i children[child]!
  | i + 1, .lazy _ _ children =>
    let children := children.get
    (Lean.findChildIdx? children ImportedTree.key path[i]!).any
      fun child => belowCompactOwner path i children[child]!

private def importedOrigins (env : Environment) (name : Name) :
    Option ModuleIdx × Option ModuleIdx :=
  (env.base.private.constants.map₁.findConstModIdxCached? name,
   env.base.private.importedExtraConsts.findExtraModIdxCached? name)

run_cmd liftCoreM do
  let imported ← getEnv
  -- Frontend imports may use the global memo table. Force the owned-cache
  -- path on these same real imported tries so retaining an old cache fails.
  let constants ← imported.base.private.constants.map₁.withCache
  let extras ← imported.base.private.importedExtraConsts.withCache
  let env := { imported with
    base.private.constants.map₁ := constants
    base.private.importedExtraConsts := extras }
  let root := ``FirSourceEvictionFixture.selected
  let nested := ``FirSourceEvictionFixture.selected.nested
  let boxed := Name.str root "_boxed"
  let nestedBoxed := Name.str nested "_boxed"
  let absent := Name.str root "absent"
  let some owner := env.getModuleIdxFor? root |
    throwError "selective reset fixture must have an imported owner"
  let ownerOf := some owner
  -- The private import supplies real definitions in both indices, plus
  -- compiler-only boxed wrappers. The nested definition owns its own wrapper.
  let checks :=
    #[(root, (ownerOf, ownerOf), (none, none)),
      (nested, (ownerOf, ownerOf), (ownerOf, ownerOf)),
      (boxed, (none, ownerOf), (none, none)),
      (nestedBoxed, (none, ownerOf), (none, ownerOf)),
      (absent, (none, none), (none, none))]
  let privateBase := env.base.private
  let rootPath := Lean.prefixesOf root
  let boxPath := Lean.prefixesOf boxed
  unless belowCompactOwner rootPath rootPath.size privateBase.constants.map₁.tree &&
      belowCompactOwner boxPath boxPath.size privateBase.importedExtraConsts.tree do
    throwError "selective reset fixture must exercise a name below .mod in both tries"
  -- Read both memoized tries for each name, including misses, before the reset.
  for (name, original, _) in checks do
    let origins := importedOrigins env name
    unless origins == original do
      throwError "unexpected initial origins for {name} (constant: {origins.1.isSome}, compiler-only: {origins.2.isSome})"
  let some (.defnInfo before) := env.find? root |
    throwError "selective reset fixture has no checked body"
  let reset ← Fir.Wasm.Emit.CompilerPrivate.forgetGeneratedCompilerModuleMappings
    env #[owner] #[root]
  for (name, original, expected) in checks do
    unless importedOrigins reset name == expected &&
        reset.getModuleIdxFor? name == (expected.1 <|> expected.2) &&
        importedOrigins env name == original &&
        env.getModuleIdxFor? name == (original.1 <|> original.2) do
      throwError "selective reset did not preserve the two snapshots for {name}"
  for info in #[reset.find? root, reset.base.private.find? root,
      reset.toKernelEnv.find? root, reset.base.private.constants.map₂.find? root, env.find? root] do
    let some (.defnInfo after) := info |
      throwError "selective reset lost the logical ConstantInfo"
    unless after == before do
      throwError "selective reset changed the logical ConstantInfo"

  logInfo "warm RC1 reset preserved both origin snapshots and the checked ConstantInfo"

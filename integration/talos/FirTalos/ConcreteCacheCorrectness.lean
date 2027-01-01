module

public import FirTalos.ConcreteRuntime

@[expose] public section

namespace FirTalos.Concrete

open Fir.Wasm
open Fir.LeanIR.Impure
open Fir.Wasm.Concrete
open FirTalos.Correctness

/-- The lowerer and Talos adapter expose the exact lazy-cache program consumed
by the concrete hit/miss proofs below. This theorem keeps the proof boundary
anchored to `compileLetValue`, rather than to a hand-written Wasm fragment. -/
theorem compileCachedLetValue_adapted
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (fvarId : Lean.FVarId) (type : Lean.Expr) (name : Lean.Name)
    (target : Lean.Compiler.LCNF.Decl .impure)
    (resultKind targetResultKind : AbiKind)
    (cacheIndex declarationId cacheSetId : Nat)
    (kindEq : Fir.Wasm.checkedAbiKind type = .ok resultKind)
    (targetEq : context.program.findDecl? name = some target)
    (targetResultEq :
      Fir.Wasm.effectiveDeclarationResultKind? target = some targetResultKind)
    (paramsEq : target.params.isEmpty = true)
    (cacheEq :
      context.cachedDeclarations.findIdx? (· == name) = some cacheIndex)
    (declarationFound :
      callIndex? sourceModule (.declaration name) = some declarationId)
    (cacheSetFound :
      callIndex? sourceModule (.runtime (.cacheSet name targetResultKind)) =
        some cacheSetId) :
    let decl : Lean.Compiler.LCNF.LetDecl .impure := {
      fvarId
      binderName := fvarId.name
      type
      value := .fap name #[] }
    Fir.Wasm.compileLetValue context decl = .ok [
        .globalGet (2 * cacheIndex) .uint32,
        .ifElse [] [
          .call (.declaration name),
          .call (.runtime (.cacheSet name targetResultKind)),
          .globalSet (2 * cacheIndex + 1) targetResultKind,
          .i32Const .uint32 1,
          .globalSet (2 * cacheIndex) .uint32],
        .globalGet (2 * cacheIndex + 1) targetResultKind] ∧
      instructions sourceModule sourceFunction labels [
        .globalGet (2 * cacheIndex) .uint32,
        .ifElse [] [
          .call (.declaration name),
          .call (.runtime (.cacheSet name targetResultKind)),
          .globalSet (2 * cacheIndex + 1) targetResultKind,
          .i32Const .uint32 1,
          .globalSet (2 * cacheIndex) .uint32],
        .globalGet (2 * cacheIndex + 1) targetResultKind] = .ok [
          .globalGet (2 * cacheIndex),
          .iff 0 0 [] [
            .call declarationId,
            .call cacheSetId,
            .globalSet (2 * cacheIndex + 1),
            .const 1,
            .globalSet (2 * cacheIndex)],
          .globalGet (2 * cacheIndex + 1)] := by
  dsimp
  constructor
  · exact Fir.Wasm.compileLetValue_fap_cached context fvarId type name target
      resultKind targetResultKind cacheIndex kindEq targetEq targetResultEq
      paramsEq cacheEq
  · simp [instructions, instruction, declarationFound, cacheSetFound]
    rfl

/--
Successful lowering of a cached nullary declaration determines its cache
slot and exact symbolic instruction sequence.

This is an inversion theorem for the production compiler result. In
particular, the cache index is recovered from `compileLetValue`; it is not an
execution certificate supplied by a source evaluation.
-/
theorem compileCachedLetValue_inv
    (context : Fir.Wasm.Context)
    (decl : Lean.Compiler.LCNF.LetDecl .impure)
    (name : Lean.Name)
    (target : Lean.Compiler.LCNF.Decl .impure)
    (resultKind : AbiKind)
    (valueCode : List Fir.Wasm.Instruction)
    (valueEq : decl.value = .fap name #[])
    (kindEq : Fir.Wasm.checkedAbiKind decl.type = .ok resultKind)
    (targetEq : context.program.findDecl? name = some target)
    (paramsEq : target.params.isEmpty = true)
    (valueCompiled : Fir.Wasm.compileLetValue context decl = .ok valueCode) :
    ∃ targetResultKind cacheIndex,
      Fir.Wasm.effectiveDeclarationResultKind? target =
          some targetResultKind ∧
      context.cachedDeclarations.findIdx? (· == name) = some cacheIndex ∧
      valueCode = [
        .globalGet (2 * cacheIndex) .uint32,
        .ifElse [] [
          .call (.declaration name),
          .call (.runtime (.cacheSet name targetResultKind)),
          .globalSet (2 * cacheIndex + 1) targetResultKind,
          .i32Const .uint32 1,
          .globalSet (2 * cacheIndex) .uint32],
        .globalGet (2 * cacheIndex + 1) targetResultKind] := by
  cases targetResultEq :
      Fir.Wasm.effectiveDeclarationResultKind? target with
  | none =>
      simp [Fir.Wasm.compileLetValue, Fir.Wasm.letValueKind, valueEq, kindEq,
        Fir.Wasm.compileArgs, targetEq, targetResultEq, paramsEq]
        at valueCompiled
      nomatch valueCompiled
  | some targetResultKind =>
    cases cacheEq : context.cachedDeclarations.findIdx? (· == name) with
    | none =>
        simp [Fir.Wasm.compileLetValue, Fir.Wasm.letValueKind, valueEq, kindEq,
          Fir.Wasm.compileArgs, targetEq, targetResultEq, paramsEq, cacheEq]
          at valueCompiled
        nomatch valueCompiled
    | some cacheIndex =>
        have compiledExpected :
            Fir.Wasm.compileLetValue context decl = .ok [
              .globalGet (2 * cacheIndex) .uint32,
              .ifElse [] [
                .call (.declaration name),
                .call (.runtime (.cacheSet name targetResultKind)),
                .globalSet (2 * cacheIndex + 1) targetResultKind,
                .i32Const .uint32 1,
                .globalSet (2 * cacheIndex) .uint32],
              .globalGet (2 * cacheIndex + 1) targetResultKind] := by
          simp [Fir.Wasm.compileLetValue, Fir.Wasm.letValueKind, valueEq,
            kindEq, Fir.Wasm.compileArgs, targetEq, targetResultEq, paramsEq,
            cacheEq]
        rw [compiledExpected] at valueCompiled
        injection valueCompiled with codeEq
        exact ⟨targetResultKind, cacheIndex, rfl, rfl, codeEq.symm⟩

/--
Successful Talos adaptation of the canonical cached sequence determines both
call indices and the exact executable Wasm block.

Together with `compileCachedLetValue_inv`, this makes the static indices
consequences of the actual compiler pipeline rather than extra assumptions of
the cache simulation theorem.
-/
theorem adaptCachedLetValue_inv
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (name : Lean.Name) (resultKind : AbiKind) (cacheIndex : Nat)
    (targetValue : Wasm.Program)
    (valueAdapted :
      instructions sourceModule sourceFunction labels [
        .globalGet (2 * cacheIndex) .uint32,
        .ifElse [] [
          .call (.declaration name),
          .call (.runtime (.cacheSet name resultKind)),
          .globalSet (2 * cacheIndex + 1) resultKind,
          .i32Const .uint32 1,
          .globalSet (2 * cacheIndex) .uint32],
        .globalGet (2 * cacheIndex + 1) resultKind] = .ok targetValue) :
    ∃ declarationId cacheSetId,
      callIndex? sourceModule (.declaration name) = some declarationId ∧
      callIndex? sourceModule (.runtime (.cacheSet name resultKind)) =
        some cacheSetId ∧
      targetValue = [
        .globalGet (2 * cacheIndex),
        .iff 0 0 [] [
          .call declarationId,
          .call cacheSetId,
          .globalSet (2 * cacheIndex + 1),
          .const 1,
          .globalSet (2 * cacheIndex)],
        .globalGet (2 * cacheIndex + 1)] := by
  cases declarationFound : callIndex? sourceModule (.declaration name) with
  | none =>
      simp [instructions, instruction, declarationFound] at valueAdapted
      nomatch valueAdapted
  | some declarationId =>
      cases cacheSetFound :
          callIndex? sourceModule (.runtime (.cacheSet name resultKind)) with
      | none =>
          simp [instructions, instruction, declarationFound, cacheSetFound]
            at valueAdapted
          nomatch valueAdapted
      | some cacheSetId =>
          have adaptedExpected :
              instructions sourceModule sourceFunction labels [
                .globalGet (2 * cacheIndex) .uint32,
                .ifElse [] [
                  .call (.declaration name),
                  .call (.runtime (.cacheSet name resultKind)),
                  .globalSet (2 * cacheIndex + 1) resultKind,
                  .i32Const .uint32 1,
                  .globalSet (2 * cacheIndex) .uint32],
                .globalGet (2 * cacheIndex + 1) resultKind] = .ok [
                  .globalGet (2 * cacheIndex),
                  .iff 0 0 [] [
                    .call declarationId,
                    .call cacheSetId,
                    .globalSet (2 * cacheIndex + 1),
                    .const 1,
                    .globalSet (2 * cacheIndex)],
                  .globalGet (2 * cacheIndex + 1)] := by
            simp [instructions, instruction, declarationFound, cacheSetFound]
            rfl
          rw [adaptedExpected] at valueAdapted
          injection valueAdapted with targetEq
          exact ⟨declarationId, cacheSetId, rfl, rfl, targetEq.symm⟩

/--
Joint compiler/adapter inversion for a successful cached nullary lowering.

The returned cache and call indices, symbolic code, and executable code are
all recovered from the two production success equations. This is the
compiler-facing boundary used by structural cache simulation.
-/
theorem compileCachedLetValue_adapted_inv
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (decl : Lean.Compiler.LCNF.LetDecl .impure)
    (name : Lean.Name)
    (target : Lean.Compiler.LCNF.Decl .impure)
    (resultKind : AbiKind)
    (valueCode : List Fir.Wasm.Instruction)
    (targetValue : Wasm.Program)
    (valueEq : decl.value = .fap name #[])
    (kindEq : Fir.Wasm.checkedAbiKind decl.type = .ok resultKind)
    (targetEq : context.program.findDecl? name = some target)
    (paramsEq : target.params.isEmpty = true)
    (valueCompiled : Fir.Wasm.compileLetValue context decl = .ok valueCode)
    (valueAdapted :
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue) :
    ∃ targetResultKind cacheIndex declarationId cacheSetId,
      Fir.Wasm.effectiveDeclarationResultKind? target =
          some targetResultKind ∧
      context.cachedDeclarations.findIdx? (· == name) = some cacheIndex ∧
      callIndex? sourceModule (.declaration name) = some declarationId ∧
      callIndex? sourceModule (.runtime (.cacheSet name targetResultKind)) =
        some cacheSetId ∧
      valueCode = [
        .globalGet (2 * cacheIndex) .uint32,
        .ifElse [] [
          .call (.declaration name),
          .call (.runtime (.cacheSet name targetResultKind)),
          .globalSet (2 * cacheIndex + 1) targetResultKind,
          .i32Const .uint32 1,
          .globalSet (2 * cacheIndex) .uint32],
        .globalGet (2 * cacheIndex + 1) targetResultKind] ∧
      targetValue = [
        .globalGet (2 * cacheIndex),
        .iff 0 0 [] [
          .call declarationId,
          .call cacheSetId,
          .globalSet (2 * cacheIndex + 1),
          .const 1,
          .globalSet (2 * cacheIndex)],
        .globalGet (2 * cacheIndex + 1)] := by
  obtain ⟨targetResultKind, cacheIndex, targetResultEq, cacheEq,
      valueCodeEq⟩ :=
    compileCachedLetValue_inv context decl name target resultKind valueCode
      valueEq kindEq targetEq paramsEq valueCompiled
  rw [valueCodeEq] at valueAdapted
  obtain ⟨declarationId, cacheSetId, declarationFound, cacheSetFound,
      targetValueEq⟩ :=
    adaptCachedLetValue_inv sourceModule sourceFunction labels name
      targetResultKind cacheIndex targetValue valueAdapted
  exact ⟨targetResultKind, cacheIndex, declarationId, cacheSetId,
    targetResultEq, cacheEq, declarationFound, cacheSetFound, valueCodeEq,
    targetValueEq⟩

/-- The proof package required from one compiler-generated zero-argument
declaration before its result may be published through the lazy cache.

The declaration body itself starts with empty source locals and an empty
callee operand stack. The compiler core proves an explicit return; the
adapter's validation-only terminal suffix is recorded separately so it can be
installed at the direct-call boundary without weakening compositional WPs. -/
def CachedDeclarationBodyWP
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (sourceRuntime : RuntimeState)
    (sourceCode : Lean.Compiler.LCNF.Code .impure)
    (targetFunction : Wasm.Function)
    (initial afterCall : Wasm.Store Host)
    (witness : RefinementWitness)
    (physical : Wasm.Value) : Prop :=
  targetFunction.numParams = 0 ∧
    targetFunction.results.length = 1 ∧
      ∃ targetBody,
        targetFunction.body =
            targetBody ++ functionTerminal sourceModule sourceFunction ∧
        CodeWP context sourceModule sourceFunction [] module hostEnv
          sourceRuntime [] sourceCode targetBody initial
          (targetFunction.toLocals [])
          witness []
          (ExactReturnControlPost afterCall physical)

/-- A per-declaration body package supplies the store-specific, fuel-free
termination theorem expected by generated direct calls. -/
theorem CachedDeclarationBodyWP.terminatesWith
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {sourceRuntime : RuntimeState}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {targetFunction : Wasm.Function}
    {functionIndex : Nat}
    {initial afterCall : Wasm.Store Host}
    {witness : RefinementWitness}
    {physical : Wasm.Value}
    (body :
      CachedDeclarationBodyWP context sourceModule sourceFunction module
        hostEnv sourceRuntime sourceCode targetFunction initial afterCall
        witness physical)
    (notImport : module.imports[functionIndex]? = none)
    (found :
      module.funcs[functionIndex - module.imports.length]? =
        some targetFunction)
    (tail : List Wasm.Value) :
    Wasm.TerminatesWith hostEnv module functionIndex initial tail
      (fun final results =>
        final = afterCall ∧ results = physical :: tail) := by
  obtain ⟨paramsEq, resultEq, targetBody, bodyEq, correct⟩ := body
  apply CodeWP.toConcreteTerminatesWith_of_suffix
    (Q := ExactReturnControlPost afterCall physical) notImport found bodyEq
  · intro nextStore nextLocals impossible
    simp [ExactReturnControlPost] at impossible
  · intro continuation returned
    subst continuation
    simp [ConcreteFunctionBodyPost, resultEq, paramsEq]
  · simpa [paramsEq] using correct

/-- The exact two-global postcondition established by generated cache
publication. It is factored out of the miss proof so the next invocation can
consume the populated flag and cached value through the hit rule directly. -/
theorem cachePublication_globals
    {afterCache valueStore : Wasm.Store Host}
    {physical oldValue oldFlag : Wasm.Value}
    {valueIndex flagIndex : Nat}
    (hValue : afterCache.globals.globals[valueIndex]? = some oldValue)
    (valueStoreEq : valueStore =
      writeWasmGlobal afterCache valueIndex physical)
    (hFlag : valueStore.globals.globals[flagIndex]? = some oldFlag)
    (different : valueIndex ≠ flagIndex) :
    let publishedStore :=
      writeWasmGlobal valueStore flagIndex (.i32 1)
    publishedStore.globals.globals[flagIndex]? = some (.i32 1) ∧
      publishedStore.globals.globals[valueIndex]? = some physical := by
  constructor
  · exact writeWasmGlobal_get_self hFlag
  · rw [writeWasmGlobal_get_ne different.symm, valueStoreEq]
    exact writeWasmGlobal_get_self hValue

/-- Close the complete generated lazy-miss block from one declaration's
`CodeWP` package. This removes the manually supplied `TerminatesWith` premise
from cache clients while reusing the existing concrete persistence, host-call,
two-global publication, reload, and destination-local proofs unchanged. -/
theorem lazyMissBodySimulates_of_bodyWP_cacheSet
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {sourceRuntime : RuntimeState}
    {sourceCode : Lean.Compiler.LCNF.Code .impure}
    {targetFunction : Wasm.Function}
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {spec : Wasm.HostSpec Host}
    {declarationId cacheSetId : Nat} {imp : Wasm.ImportDecl}
    {declaration : Lean.Name} {kind : AbiKind}
    {targetStore afterCall afterCache valueStore : Wasm.Store Host}
    {targetLocals nextLocals : Wasm.Locals}
    {witness : RefinementWitness}
    {physical oldValue oldFlag : Wasm.Value}
    {valueIndex flagIndex resultIndex : Nat}
    (body :
      CachedDeclarationBodyWP context sourceModule sourceFunction module
        hostEnv sourceRuntime sourceCode targetFunction targetStore afterCall
        witness physical)
    (notImport : module.imports[declarationId]? = none)
    (functionFound :
      module.funcs[declarationId - module.imports.length]? =
        some targetFunction)
    (hImp : module.imports[cacheSetId]? = some imp)
    (hSat : hostEnv.Satisfies module spec)
    (hi : cacheSetId < module.imports.length)
    (hContract : spec.contracts[cacheSetId]? =
      some (cacheSetContract declaration kind))
    (hParams : imp.params.length = 1)
    (hResults : imp.results.length = 1)
    (operation : cacheSetStep declaration kind afterCall [physical] =
      .Return [physical] afterCache)
    (hValue : afterCache.globals.globals[valueIndex]? = some oldValue)
    (valueStoreEq : valueStore =
      writeWasmGlobal afterCache valueIndex physical)
    (hFlag : valueStore.globals.globals[flagIndex]? = some oldFlag)
    (different : valueIndex ≠ flagIndex)
    (hSet : targetLocals.set? resultIndex physical = some nextLocals) :
    LazyMissBodySimulates module hostEnv
      [.call declarationId, .call cacheSetId, .globalSet valueIndex,
        .const 1, .globalSet flagIndex]
      valueIndex resultIndex targetStore
      (writeWasmGlobal valueStore flagIndex (.i32 1))
      targetLocals nextLocals := by
  apply lazyMissBodySimulates_of_call_cacheSet
    (declarationCall := fun tail =>
      body.terminatesWith notImport functionFound tail)
    hImp hSat hi hContract hParams hResults operation hValue valueStoreEq
    hFlag different hSet

end FirTalos.Concrete

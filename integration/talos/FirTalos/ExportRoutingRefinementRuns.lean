module

public import FirTalos.ExportRoutingRefinementStart
import all FirTalos.HostedBackend

/-!
# Execution of a compiled export on the pre-pass protocol

Entry legality and the related start supply the argument count used by
the tail-call simulation. Neither the input nor the intermediate routed
module has to pass a second target validation.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Compiler Fir.Compiler.Contract Fir.LeanIR Fir.LeanIR.Spec Fir.Wasm
open FirTalos
open private checkedParamRows from FirTalos.HostedBackend

private theorem mapM_length {α β ε : Type} (f : α → Except ε β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys → ys.length = xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro ys ok
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ys
    rfl
  | cons x rest ih =>
    intro ys ok
    rw [List.mapM_cons] at ok
    cases head : f x with
    | error err => simp [head, Bind.bind, Except.bind] at ok
    | ok value =>
      cases tail : rest.mapM f with
      | error err => simp [head, tail, Bind.bind, Except.bind] at ok
      | ok tailValues =>
        simp only [head, tail, Bind.bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at ok
        cases ok
        simp [ih tailValues tail]

private theorem checkedParamRows_length
    (program : Fir.LeanIR.ImpureProgram)
    (declaration : Lean.Compiler.LCNF.Decl .impure)
    (params : List (Lean.Compiler.LCNF.Param .impure))
    {rows : List (FVarId × Fir.Wasm.AbiKind)}
    (ok : checkedParamRows program declaration params = .ok rows) :
    rows.length = params.length := by
  unfold checkedParamRows at ok
  exact mapM_length (fun parameter => do
    let kind ← Fir.Wasm.checkedDeclarationParamKind program declaration parameter
    pure (parameter.fvarId, kind)) params rows ok

theorem legal_arity
    {mod : Fir.LeanIR.Spec.Module} {entry : Name} {entries : Array Name}
    {slots : List Name} {src : Spec.ExternalOracle .bits32} {H : HeapRelation}
    {input : SourceInput} {init : TargetInit}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (legal : LegalInput mod entry slots src H HostedAbiMatches art.abi input)
    (related : RelatedStart H art input init) :
    init.args.size = (show HostedAbi from art.abi).params.length := by
  rcases related with ⟨_, addrMap, _, trace⟩
  obtain ⟨declaration, found, inputs⟩ := legal.args.params
  have paramLength : declaration.params.toList.length = input.args.toList.length := inputs.length
  have abiSpec : sourceEntryAbi? mod.program entry = some (show HostedAbi from art.abi) := legal.abi
  have abiLength :
      (show HostedAbi from art.abi).params.length = declaration.params.toList.length := by
    unfold sourceEntryAbi? at abiSpec
    rw [found] at abiSpec
    cases rows : checkedParamRows mod.program declaration declaration.params.toList with
    | error err => simp [Except.toOption, rows] at abiSpec
    | ok parameterRows =>
    cases effective : Fir.Wasm.effectiveDeclarationResultKind? declaration with
      | some kind =>
        have abiEq :
            ({ params := parameterRows.map (abiKind ∘ Prod.snd), results := [abiKind kind] } : HostedAbi) =
              (show HostedAbi from art.abi) := by
          have abiOpt := (by simpa [Except.toOption, rows, effective] using abiSpec)
          exact Option.some.inj abiOpt
        have paramsEq :
            (show HostedAbi from art.abi).params = parameterRows.map (abiKind ∘ Prod.snd) := by
          exact (congrArg (fun abi : HostedAbi => abi.params) abiEq).symm
        rw [paramsEq, List.length_map]
        exact checkedParamRows_length mod.program declaration declaration.params.toList rows
      | none =>
        cases results : Fir.Wasm.resultKinds declaration.type with
        | error err =>
          simp [Except.toOption, rows, effective, results] at abiSpec
        | ok kinds =>
          have abiEq :
              ({ params := parameterRows.map (abiKind ∘ Prod.snd),
                  results := kinds.toList.map abiKind } : HostedAbi) =
                (show HostedAbi from art.abi) := by
            have abiOpt := (by simpa [Except.toOption, rows, effective, results] using abiSpec)
            exact Option.some.inj abiOpt
          have paramsEq :
              (show HostedAbi from art.abi).params = parameterRows.map (abiKind ∘ Prod.snd) := by
            exact (congrArg (fun abi : HostedAbi => abi.params) abiEq).symm
          rw [paramsEq, List.length_map]
          exact checkedParamRows_length mod.program declaration declaration.params.toList rows
  have traceLength : init.args.size = input.args.size := trace.1
  calc
    init.args.size = input.args.size := traceLength
    _ = input.args.toList.length := by simp
    _ = declaration.params.toList.length := paramLength.symm
    _ = (show HostedAbi from art.abi).params.length := abiLength.symm

open FirTalos.Correctness FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.TailCallRefinement Fir.Wasm.Emit.CachedExport

/-- Include the initialized instance, the public entry row and the exact
cache projection in the comparison of all maximal behaviors. -/
theorem Reordered.instances (reuse : FirTalos.Concrete.Hosting)
    {mod : Fir.LeanIR.Spec.Module} {entry : Name} {entries : Array Name}
    {m n : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry}
    (h : Reordered art m n res)
    {pre : AdaptedModule} (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    {slots : List Name} {src : Spec.ExternalOracle .bits32} {H : HeapRelation}
    {input : SourceInput} {init : TargetInit}
    (legal : LegalInput mod entry slots src H HostedAbiMatches art.abi input)
    (related : RelatedStart H art input init) (services : HostServices) (oracle : TargetOracle) :
    MatchingRuns (RawMatch services oracle init)
      (instanceRunsIn reuse services oracle art.artifact art.exportSymbol init)
      (protocolInstanceFromIn reuse (plan m entries) m pre.wasmModule art.exportSymbol.sourceIndex
        services oracle init) := by
  have count := h.arity (legal_arity art legal related)
  obtain ⟨restore,project⟩ := route_tail_start h.valid h.routed h.elim h.output layout
    init (services.externals oracle)
  let store := (plan m entries).reserve pre.wasmModule.imports.length
    (restoreInput m pre.wasmModule init (services.externals oracle))
  unfold instanceRunsIn protocolInstanceFromIn
  simp only [restore, project]
  cases store.host.failure?.isSome with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact route_tail_raw reuse h.valid h.routed h.elim h.output layout services oracle art.exportSymbol
      init store (projectInput m init) count
  | true =>
    simp only [↓reduceIte]
    refine ⟨?_,?_,?_⟩
    · rintro _ rfl
      exact ⟨_,rfl,Or.inl rfl⟩
    · rintro _ rfl
      exact ⟨_,rfl,Or.inl rfl⟩
    · rintro _ _ rfl rfl
      exact Or.inl rfl

end FirTalos.ExportRoutingRefinement

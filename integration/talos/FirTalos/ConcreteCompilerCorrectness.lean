module

public import FirTalos.ConcreteSupportedExportCorrectness
public import FirTalos.ConcreteReuseCapacityCorrectness

@[expose] public section

namespace FirTalos.Concrete

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure
open Fir.Wasm.Concrete
open FirTalos.Correctness

/--
Inversion of the real two-stage compiler for a source return.

This theorem extracts the local kind and numeric slot from successful
`compileCode` plus Talos adaptation. It is compiler verification, not an
independently supplied translation certificate.
-/
theorem CodeAdapted.return_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {result : FVarId}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels (.return result)
        target) :
    ∃ kind resultIndex,
      Fir.Wasm.getLocal context result =
          .ok (.localGet result, kind) ∧
        findFVar? (functionBindings sourceFunction) result =
          some resultIndex ∧
        (functionBindings sourceFunction)[resultIndex]?.map Prod.snd =
          some kind ∧
        target = [.localGet resultIndex, .ret] := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases kindFound :
      Fir.Wasm.findLocalKind? context.localKinds result with
  | none =>
      have localError :
          Fir.Wasm.getLocal context result =
            .error (.unknownVariable result) := by
        simp [Fir.Wasm.getLocal, kindFound]
      rw [localError] at core
      change some (Except.error (CompileError.unknownVariable result)) =
        some (Except.ok symbolic) at core
      have impossible :
          Except.error (CompileError.unknownVariable result) =
            Except.ok symbolic :=
        Option.some.inj core
      contradiction
  | some kind =>
      have localCompiled :
          Fir.Wasm.getLocal context result =
            .ok (.localGet result, kind) := by
        simp [Fir.Wasm.getLocal, kindFound]
      rw [localCompiled] at core
      change some (Except.ok [.localGet result, .ret]) =
        some (Except.ok symbolic) at core
      injection core with symbolicEq
      injection symbolicEq with symbolicEq
      subst symbolic
      obtain ⟨alignedIndex, alignedFound, kindAt⟩ :=
        localsAligned localCompiled
      simp only [instructions, instruction] at targetCompiled
      change
        findFVar?
            (sourceFunction.params.toList ++ sourceFunction.locals.toList)
            result =
          some alignedIndex at alignedFound
      rw [alignedFound] at targetCompiled
      simp at targetCompiled
      have targetEq : [.localGet alignedIndex, .ret] = target :=
        Except.ok.inj targetCompiled
      subst target
      exact ⟨kind, alignedIndex, localCompiled, alignedFound, kindAt, rfl⟩

/--
Inversion of the real two-stage compiler at an arbitrary direct `let`.

Successful whole-body compilation determines separately compiled and adapted
value and continuation fragments, together with the adapter-selected numeric
destination local. This is the inverse of `codeAdapted_let`; it exposes facts
computed by the executable compiler and adapter rather than asking clients for
a syntax-directed translation certificate.
-/
theorem CodeAdapted.let_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {decl : LCNF.LetDecl .impure}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.let decl continuation) target) :
    ∃ valueCode restCode targetValue targetRest resultIndex,
      Fir.Wasm.compileLetValue context decl = .ok valueCode ∧
        Fir.Wasm.compileCode context continuation = .ok restCode ∧
        instructions sourceModule sourceFunction labels valueCode =
          .ok targetValue ∧
        instructions sourceModule sourceFunction labels restCode =
          .ok targetRest ∧
        findFVar? (functionBindings sourceFunction) decl.fvarId =
          some resultIndex ∧
        target = targetValue ++ .localSet resultIndex :: targetRest := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases valueResult : Fir.Wasm.compileLetValue context decl with
  | error error =>
      rw [valueResult] at core
      change some (Except.error error) = some (Except.ok symbolic) at core
      have impossible :
          Except.error error = Except.ok symbolic :=
        Option.some.inj core
      cases impossible
  | ok valueCode =>
      rw [valueResult] at core
      cases restResult :
          Fir.Wasm.compileCodeCore context continuation with
      | none =>
          rw [restResult] at core
          change none = some (Except.ok symbolic) at core
          cases core
      | some result =>
          cases result with
          | error error =>
              rw [restResult] at core
              change
                some (Except.error error) = some (Except.ok symbolic) at core
              have impossible :
                  Except.error error = Except.ok symbolic :=
                Option.some.inj core
              cases impossible
          | ok restCode =>
              rw [restResult] at core
              change
                some (Except.ok
                  (valueCode ++ [.localSet decl.fvarId] ++ restCode)) =
                    some (Except.ok symbolic) at core
              injection core with symbolicEq
              injection symbolicEq with symbolicEq
              subst symbolic
              have restCompiled :
                  Fir.Wasm.compileCode context continuation =
                    .ok restCode :=
                Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restResult
              simp only [List.append_assoc] at targetCompiled
              cases valueAdapted :
                  instructions sourceModule sourceFunction labels valueCode with
              | error error =>
                  rw [FirTalos.Correctness.instructions_append,
                    valueAdapted] at targetCompiled
                  change Except.error error = Except.ok target at targetCompiled
                  cases targetCompiled
              | ok targetValue =>
                  rw [FirTalos.Correctness.instructions_append,
                    valueAdapted] at targetCompiled
                  cases resultFound :
                      findFVar? (functionBindings sourceFunction) decl.fvarId with
                  | none =>
                      change
                        findFVar?
                            (sourceFunction.params.toList ++
                              sourceFunction.locals.toList)
                            decl.fvarId = none at resultFound
                      simp [instructions, instruction, resultFound]
                        at targetCompiled
                      change
                        Except.error (AdapterError.unknownLocal decl.fvarId) =
                          Except.ok target at targetCompiled
                      cases targetCompiled
                  | some resultIndex =>
                      change
                        findFVar?
                            (sourceFunction.params.toList ++
                              sourceFunction.locals.toList)
                            decl.fvarId = some resultIndex at resultFound
                      cases restAdapted :
                          instructions sourceModule sourceFunction labels
                            restCode with
                      | error error =>
                          simp [instructions, instruction, resultFound,
                            restAdapted] at targetCompiled
                          change
                            Except.error error = Except.ok target
                              at targetCompiled
                          cases targetCompiled
                      | ok targetRest =>
                          have targetEq :
                              targetValue ++ .localSet resultIndex :: targetRest =
                                target := by
                            simp [instructions, instruction, resultFound,
                              restAdapted] at targetCompiled
                            change
                              Except.ok
                                  (targetValue ++
                                    .localSet resultIndex :: targetRest) =
                                Except.ok target at targetCompiled
                            exact Except.ok.inj targetCompiled
                          exact ⟨valueCode, restCode, targetValue, targetRest,
                            resultIndex, rfl, restCompiled, valueAdapted,
                            restAdapted, rfl, targetEq.symm⟩

/--
Inversion of production join-point introduction through both lowering stages.

The continuation executes inside the newly emitted block and is therefore
adapted with the named label in scope.  The join body is the code after that
block; it is compiled with the same source join declaration but adapted at the
outer physical label depth.  This asymmetry is the executable block/branch
protocol used by the structured simulation.
-/
theorem CodeAdapted.jp_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {decl : LCNF.FunDecl .impure}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.jp decl continuation) target) :
    let joinContext : Fir.Wasm.Context :=
      { context with joins := (decl.fvarId, decl) :: context.joins }
    ∃ targetEntry targetBody,
      CodeAdapted joinContext sourceModule sourceFunction
          (some decl.fvarId :: labels) continuation targetEntry ∧
        CodeAdapted joinContext sourceModule sourceFunction labels decl.value
          targetBody ∧
        target = .block 0 0 targetEntry :: targetBody := by
  dsimp only
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  let joinContext : Fir.Wasm.Context :=
    { context with joins := (decl.fvarId, decl) :: context.joins }
  cases entryCore : Fir.Wasm.compileCodeCore joinContext continuation with
  | none =>
      rw [entryCore] at core
      cases core
  | some entryResult =>
      cases entryResult with
      | error error =>
          rw [entryCore] at core
          cases core
      | ok entryCode =>
          rw [entryCore] at core
          cases bodyCore : Fir.Wasm.compileCodeCore joinContext decl.value with
          | none =>
              rw [bodyCore] at core
              cases core
          | some bodyResult =>
              cases bodyResult with
              | error error =>
                  rw [bodyCore] at core
                  cases core
              | ok bodyCode =>
                  rw [bodyCore] at core
                  injection core with symbolicEq
                  injection symbolicEq with symbolicEq
                  subst symbolic
                  have entryCompiled :
                      Fir.Wasm.compileCode joinContext continuation =
                        .ok entryCode :=
                    Fir.Wasm.finishCompileResult_eq_ok_iff.mpr entryCore
                  have bodyCompiled :
                      Fir.Wasm.compileCode joinContext decl.value =
                        .ok bodyCode :=
                    Fir.Wasm.finishCompileResult_eq_ok_iff.mpr bodyCore
                  cases entryAdapted :
                      instructions sourceModule sourceFunction
                        (some decl.fvarId :: labels) entryCode with
                  | error error =>
                      simp [instructions, instruction, entryAdapted]
                        at targetCompiled
                      simp only [Bind.bind, Except.bind, Functor.map,
                        Except.map, pure, Except.pure] at targetCompiled
                      cases targetCompiled
                  | ok targetEntry =>
                      cases bodyAdapted :
                          instructions sourceModule sourceFunction labels
                            bodyCode with
                      | error error =>
                          simp [instructions, instruction, entryAdapted,
                            bodyAdapted] at targetCompiled
                          simp only [Bind.bind, Except.bind, Functor.map,
                            Except.map, pure, Except.pure] at targetCompiled
                          cases targetCompiled
                      | ok targetBody =>
                          have targetEq :
                              .block 0 0 targetEntry :: targetBody = target := by
                            simp [instructions, instruction, entryAdapted,
                              bodyAdapted, Bind.bind, Except.bind, Functor.map,
                              Except.map, pure, Except.pure] at targetCompiled
                            exact targetCompiled
                          exact ⟨targetEntry, targetBody,
                            ⟨entryCode, entryCompiled, entryAdapted⟩,
                            ⟨bodyCode, bodyCompiled, bodyAdapted⟩,
                            targetEq.symm⟩

/--
Inversion of the real compiler at a persistent increment.

Persistent ownership operations are erased by lowering, so successful
compilation and adaptation of the whole node is exactly successful compilation
and adaptation of its continuation.
-/
theorem CodeAdapted.incPersistent_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId : FVarId}
    {amount : Nat}
    {check : Bool}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.inc objectId amount check true continuation) target) :
    CodeAdapted context sourceModule sourceFunction labels continuation
      target := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp at core
  exact ⟨symbolic, Fir.Wasm.finishCompileResult_eq_ok_iff.mpr core,
    targetCompiled⟩

/--
Inversion of the real compiler at a persistent decrement.

As for persistent increments, the compiler emits no target instruction, so the
same symbolic and adapted programs compile the continuation.
-/
theorem CodeAdapted.decPersistent_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId : FVarId}
    {amount : Nat}
    {check : Bool}
    {objectFields? : Option Nat}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.dec objectId amount check true objectFields? continuation) target) :
    CodeAdapted context sourceModule sourceFunction labels continuation
      target := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp at core
  exact ⟨symbolic, Fir.Wasm.finishCompileResult_eq_ok_iff.mpr core,
    targetCompiled⟩

/--
A case node containing only its default alternative compiles and adapts to
exactly that selected branch. This is an inverse compiler fact: no
target-level branch witness is supplied by the caller.
-/
theorem CodeAdapted.defaultOnlyCases_selected
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {cases : LCNF.Cases .impure}
    {selected : LCNF.Code .impure}
    {target : Wasm.Program}
    (onlyDefault : cases.alts.toList = [.default selected])
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels (.cases cases)
        target) :
    CodeAdapted context sourceModule sourceFunction labels selected target := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  refine ⟨symbolic, ?_, targetCompiled⟩
  apply Fir.Wasm.finishCompileResult_eq_ok_iff.mpr
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  rw [onlyDefault] at core
  simpa [Fir.Wasm.compileCaseFallbackWithM,
    Fir.Wasm.compileCaseChainWithM, Fir.Wasm.isDefaultAlt] using core

/--
Recover the public fallback compiler result from a successful recursive-core
result. This is the reverse direction of the lowering bridge needed for
certificate-free case inversion.
-/
theorem compileCaseFallback_eq_ok_of_core
    {context : Fir.Wasm.Context}
    {alts : List (LCNF.Alt .impure)}
    {fallback : List Fir.Wasm.Instruction}
    (core :
      Fir.Wasm.compileCaseFallbackWithM
          (Fir.Wasm.compileCodeCore context) alts =
        some (.ok fallback)) :
    Fir.Wasm.compileCaseFallback context alts = .ok fallback := by
  unfold Fir.Wasm.compileCaseFallback
  unfold Fir.Wasm.compileCaseFallbackWithM at core ⊢
  generalize foundEq :
      alts.find? Fir.Wasm.isDefaultAlt = found at core ⊢
  cases found with
  | none =>
      change some (Except.ok [.unreachable]) =
        some (Except.ok fallback) at core
      simp only [Option.some.injEq, Except.ok.injEq] at core
      subst fallback
      rfl
  | some alt =>
      cases alt with
      | alt _ _ _ impossible => nomatch impossible
      | ctorAlt info code =>
          change some (Except.ok [.unreachable]) =
            some (Except.ok fallback) at core
          simp only [Option.some.injEq, Except.ok.injEq] at core
          subst fallback
          rfl
      | default code =>
          exact Fir.Wasm.finishCompileResult_eq_ok_iff.mpr core

/--
Recover the public constructor-chain compiler result from its successful
recursive-core execution. The proof follows the executable alternatives list
and introduces no independent target description.
-/
theorem compileCaseChain_eq_ok_of_core
    {context : Fir.Wasm.Context}
    {discr : FVarId}
    {alts : List (LCNF.Alt .impure)}
    {fallback result : List Fir.Wasm.Instruction}
    (core :
      Fir.Wasm.compileCaseChainWithM
          (Fir.Wasm.compileCodeCore context)
          (Fir.Wasm.caseDiscriminatorMode context discr)
          discr alts fallback =
        some (.ok result)) :
    Fir.Wasm.compileCaseChain context discr alts fallback = .ok result := by
  induction alts generalizing result with
  | nil =>
      rw [Fir.Wasm.compileCaseChainWithM.eq_def] at core
      change some (Except.ok fallback) = some (Except.ok result) at core
      simp only [Option.some.injEq, Except.ok.injEq] at core
      subst result
      change
        Fir.Wasm.compileCaseChainWithM
            (Fir.Wasm.compileCode context)
            (Fir.Wasm.caseDiscriminatorMode context discr)
            discr [] fallback =
          .ok fallback
      rw [Fir.Wasm.compileCaseChainWithM.eq_def]
      rfl
  | cons alt alts ih =>
      cases alt with
      | alt _ _ _ impossible => nomatch impossible
      | default code =>
          rw [Fir.Wasm.compileCaseChainWithM.eq_def] at core
          change
            Fir.Wasm.compileCaseChainWithM
                (Fir.Wasm.compileCode context)
                (Fir.Wasm.caseDiscriminatorMode context discr)
                discr (.default code :: alts) fallback =
              .ok result
          rw [Fir.Wasm.compileCaseChainWithM.eq_def]
          exact ih core
      | ctorAlt info code =>
          rw [Fir.Wasm.compileCaseChainWithM.eq_def] at core
          cases fitsEq :
              Fir.Wasm.caseConstructorTagFits
                (Fir.Wasm.caseDiscriminatorMode context discr) info with
          | false =>
              simp only [fitsEq, Bool.false_eq_true, ↓reduceIte] at core
              change
                some (Except.error (Fir.Wasm.CompileError.malformed
                  s!"constructor tag {info.cidx} does not fit the case discriminator ABI")) =
                    some (Except.ok result) at core
              cases core
          | true =>
              simp only [fitsEq, ↓reduceIte] at core
              cases thenCore :
                  Fir.Wasm.compileCodeCore context code with
              | none =>
                  rw [thenCore] at core
                  cases core
              | some thenResult =>
                  cases thenResult with
                  | error error =>
                      rw [thenCore] at core
                      cases core
                  | ok thenBody =>
                      cases elseCore :
                          Fir.Wasm.compileCaseChainWithM
                            (Fir.Wasm.compileCodeCore context)
                            (Fir.Wasm.caseDiscriminatorMode context discr)
                            discr alts fallback with
                      | none =>
                          rw [thenCore, elseCore] at core
                          cases core
                      | some elseResult =>
                          cases elseResult with
                          | error error =>
                              rw [thenCore, elseCore] at core
                              cases core
                          | ok elseBody =>
                              rw [thenCore, elseCore] at core
                              injection core with resultEq
                              injection resultEq with resultEq
                              subst result
                              have thenCompiled :
                                  Fir.Wasm.compileCode context code =
                                    .ok thenBody :=
                                Fir.Wasm.finishCompileResult_eq_ok_iff.mpr
                                  thenCore
                              have elseCompiled :
                                  Fir.Wasm.compileCaseChain context discr alts
                                      fallback =
                                    .ok elseBody :=
                                ih elseCore
                              have elseCompiled' :
                                  Fir.Wasm.compileCaseChainWithM
                                      (Fir.Wasm.compileCode context)
                                      (Fir.Wasm.caseDiscriminatorMode context
                                        discr)
                                      discr alts fallback =
                                    .ok elseBody :=
                                elseCompiled
                              change
                                Fir.Wasm.compileCaseChainWithM
                                    (Fir.Wasm.compileCode context)
                                    (Fir.Wasm.caseDiscriminatorMode context
                                      discr)
                                    discr (.ctorAlt info code :: alts)
                                    fallback =
                                  .ok
                                    (Fir.Wasm.caseTagTest
                                        (Fir.Wasm.caseDiscriminatorMode context
                                          discr)
                                        discr info ++
                                      [Fir.Wasm.caseTagEq
                                          (Fir.Wasm.caseDiscriminatorMode
                                            context discr),
                                        .ifElse thenBody elseBody])
                              rw [Fir.Wasm.compileCaseChainWithM.eq_def]
                              simp only [fitsEq, ↓reduceIte]
                              rw [thenCompiled, elseCompiled']
                              rfl

/--
Generic inverse for production case compilation and Talos adaptation.
Successful `CodeAdapted (.cases cases)` yields the actual compiled fallback and
constructor-chain relation; clients do not supply either witness.
-/
theorem CodeAdapted.cases_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {cases : LCNF.Cases .impure}
    {target : Wasm.Program}
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels (.cases cases)
        target) :
    CasesAdapted context sourceModule sourceFunction labels cases target := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases fallbackCore :
      Fir.Wasm.compileCaseFallbackWithM
        (Fir.Wasm.compileCodeCore context) cases.alts.toList with
  | none =>
      rw [fallbackCore] at core
      cases core
  | some fallbackResult =>
      cases fallbackResult with
      | error error =>
          rw [fallbackCore] at core
          cases core
      | ok fallback =>
          rw [fallbackCore] at core
          change
            Fir.Wasm.compileCaseChainWithM
                (Fir.Wasm.compileCodeCore context)
                (Fir.Wasm.caseDiscriminatorMode context cases.discr)
                cases.discr cases.alts.toList fallback =
              some (.ok symbolic) at core
          exact
            ⟨fallback,
              compileCaseFallback_eq_ok_of_core fallbackCore,
              symbolic,
              compileCaseChain_eq_ok_of_core core,
              targetCompiled⟩

/-- Invert the empty adapted case chain to its adapted fallback. -/
theorem CaseChainAdapted.nil_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {discr : FVarId}
    {fallback : List Fir.Wasm.Instruction}
    {target : Wasm.Program}
    (adapted :
      CaseChainAdapted context sourceModule sourceFunction labels discr []
        fallback target) :
    instructions sourceModule sourceFunction labels fallback = .ok target := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  change
    Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
        (Fir.Wasm.caseDiscriminatorMode context discr)
        discr [] fallback =
      .ok symbolic at compiled
  rw [Fir.Wasm.compileCaseChainWithM.eq_def] at compiled
  injection compiled with symbolicEq
  subst symbolic
  exact targetCompiled

/-- Defaults do not contribute a test to an adapted constructor chain. -/
theorem CaseChainAdapted.default_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {discr : FVarId}
    {code : LCNF.Code .impure}
    {alts : List (LCNF.Alt .impure)}
    {fallback : List Fir.Wasm.Instruction}
    {target : Wasm.Program}
    (adapted :
      CaseChainAdapted context sourceModule sourceFunction labels discr
        (.default code :: alts) fallback target) :
    CaseChainAdapted context sourceModule sourceFunction labels discr alts
      fallback target := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  refine ⟨symbolic, ?_, targetCompiled⟩
  change
    Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
        (Fir.Wasm.caseDiscriminatorMode context discr)
        discr (.default code :: alts) fallback =
      .ok symbolic at compiled
  rw [Fir.Wasm.compileCaseChainWithM.eq_def] at compiled
  exact compiled

/--
Invert one adapted object-constructor test.

The executable chain compiler supplies the branch bodies and suffix; the
numeric adapter supplies the shared discriminator/import indices and exact
Talos `if`. No target component is an input to the theorem.
-/
theorem CaseChainAdapted.objectConstructor_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {discr : FVarId}
    {info : LCNF.CtorInfo}
    {code : LCNF.Code .impure}
    {alts : List (LCNF.Alt .impure)}
    {fallback : List Fir.Wasm.Instruction}
    {target : Wasm.Program}
    (modeEq :
      Fir.Wasm.caseDiscriminatorMode context discr = .objectTag)
    (fits : Fir.Wasm.constructorTagFitsUInt64 info = true)
    (adapted :
      CaseChainAdapted context sourceModule sourceFunction labels discr
        (.ctorAlt info code :: alts) fallback target) :
    ∃ thenTarget elseTarget discrIndex getTagIndex,
      CodeAdapted context sourceModule sourceFunction (none :: labels) code
          thenTarget ∧
      CaseChainAdapted context sourceModule sourceFunction (none :: labels)
          discr alts fallback elseTarget ∧
      findFVar? (functionBindings sourceFunction) discr = some discrIndex ∧
      callIndex? sourceModule (.runtime .getTag) = some getTagIndex ∧
      target =
        [.localGet discrIndex, .call getTagIndex,
          .constI64 (UInt64.ofNat info.cidx), .eqI64,
          .iff 0 0 thenTarget elseTarget] := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  change
    Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
        (Fir.Wasm.caseDiscriminatorMode context discr)
        discr (.ctorAlt info code :: alts) fallback =
      .ok symbolic at compiled
  rw [Fir.Wasm.compileCaseChainWithM.eq_def] at compiled
  simp only [Fir.Wasm.caseConstructorTagFits, modeEq, fits, ↓reduceIte]
    at compiled
  cases thenCompiled : Fir.Wasm.compileCode context code with
  | error error =>
      rw [thenCompiled] at compiled
      cases compiled
  | ok thenBody =>
      cases elseCompiled :
          Fir.Wasm.compileCaseChain context discr alts fallback with
      | error error =>
          change
            Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
                (Fir.Wasm.caseDiscriminatorMode context discr)
                discr alts fallback =
              .error error at elseCompiled
          have elseCompiled' :
              Fir.Wasm.compileCaseChainWithM
                  (Fir.Wasm.compileCode context) .objectTag
                  discr alts fallback =
                .error error := by
            simpa only [modeEq] using elseCompiled
          rw [thenCompiled, elseCompiled'] at compiled
          cases compiled
      | ok elseBody =>
          change
            Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
                (Fir.Wasm.caseDiscriminatorMode context discr)
                discr alts fallback =
              .ok elseBody at elseCompiled
          have elseCompiled' :
              Fir.Wasm.compileCaseChainWithM
                  (Fir.Wasm.compileCode context) .objectTag
                  discr alts fallback =
                .ok elseBody := by
            simpa only [modeEq] using elseCompiled
          rw [thenCompiled, elseCompiled'] at compiled
          injection compiled with symbolicEq
          subst symbolic
          cases discrFound :
              findFVar? (functionBindings sourceFunction) discr with
          | none =>
              change findFVar?
                (sourceFunction.params.toList ++ sourceFunction.locals.toList)
                discr = none at discrFound
              simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction, discrFound,
                Bind.bind, Except.bind, Pure.pure, Except.pure]
                at targetCompiled
          | some discrIndex =>
              change findFVar?
                (sourceFunction.params.toList ++ sourceFunction.locals.toList)
                discr = some discrIndex at discrFound
              cases getTagFound :
                  callIndex? sourceModule (.runtime .getTag) with
              | none =>
                  simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                    discrFound, getTagFound, Bind.bind, Except.bind,
                    Pure.pure, Except.pure] at targetCompiled
              | some getTagIndex =>
                  cases thenAdapted :
                      instructions sourceModule sourceFunction (none :: labels)
                        thenBody with
                  | error error =>
                      simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                        discrFound, getTagFound, thenAdapted, Bind.bind,
                        Except.bind, Pure.pure, Except.pure] at targetCompiled
                  | ok thenTarget =>
                      cases elseAdapted :
                          instructions sourceModule sourceFunction (none :: labels)
                            elseBody with
                      | error error =>
                          simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                            discrFound, getTagFound, thenAdapted, elseAdapted,
                            Bind.bind, Except.bind, Pure.pure, Except.pure]
                            at targetCompiled
                      | ok elseTarget =>
                          simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                            discrFound, getTagFound, thenAdapted, elseAdapted,
                            Bind.bind, Except.bind, Pure.pure, Except.pure]
                            at targetCompiled
                          exact
                            ⟨thenTarget, elseTarget, discrIndex, getTagIndex,
                              ⟨thenBody, thenCompiled, thenAdapted⟩,
                              ⟨elseBody, elseCompiled, elseAdapted⟩,
                              rfl, rfl, targetCompiled.symm⟩

/--
Invert one adapted scalar `UInt8` constructor test.

Production compilation supplies the branch bodies and suffix. Numeric
adaptation supplies the discriminator local and exact direct compare/`if`;
there is no runtime `getTag` import in this discriminator mode.
-/
theorem CaseChainAdapted.scalarUInt8Constructor_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {discr : FVarId}
    {info : LCNF.CtorInfo}
    {code : LCNF.Code .impure}
    {alts : List (LCNF.Alt .impure)}
    {fallback : List Fir.Wasm.Instruction}
    {target : Wasm.Program}
    (modeEq :
      Fir.Wasm.caseDiscriminatorMode context discr = .scalarUInt8)
    (fits : Fir.Wasm.constructorTagFitsUInt8 info = true)
    (adapted :
      CaseChainAdapted context sourceModule sourceFunction labels discr
        (.ctorAlt info code :: alts) fallback target) :
    ∃ thenTarget elseTarget discrIndex,
      CodeAdapted context sourceModule sourceFunction (none :: labels) code
          thenTarget ∧
      CaseChainAdapted context sourceModule sourceFunction (none :: labels)
          discr alts fallback elseTarget ∧
      findFVar? (functionBindings sourceFunction) discr = some discrIndex ∧
      target =
        [.localGet discrIndex, .const (UInt32.ofNat info.cidx), .eq,
          .iff 0 0 thenTarget elseTarget] := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  change
    Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
        (Fir.Wasm.caseDiscriminatorMode context discr)
        discr (.ctorAlt info code :: alts) fallback =
      .ok symbolic at compiled
  rw [Fir.Wasm.compileCaseChainWithM.eq_def] at compiled
  simp only [Fir.Wasm.caseConstructorTagFits, modeEq, fits, ↓reduceIte]
    at compiled
  cases thenCompiled : Fir.Wasm.compileCode context code with
  | error error =>
      rw [thenCompiled] at compiled
      cases compiled
  | ok thenBody =>
      cases elseCompiled :
          Fir.Wasm.compileCaseChain context discr alts fallback with
      | error error =>
          change
            Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
                (Fir.Wasm.caseDiscriminatorMode context discr)
                discr alts fallback =
              .error error at elseCompiled
          have elseCompiled' :
              Fir.Wasm.compileCaseChainWithM
                  (Fir.Wasm.compileCode context) .scalarUInt8
                  discr alts fallback =
                .error error := by
            simpa only [modeEq] using elseCompiled
          rw [thenCompiled, elseCompiled'] at compiled
          cases compiled
      | ok elseBody =>
          change
            Fir.Wasm.compileCaseChainWithM (Fir.Wasm.compileCode context)
                (Fir.Wasm.caseDiscriminatorMode context discr)
                discr alts fallback =
              .ok elseBody at elseCompiled
          have elseCompiled' :
              Fir.Wasm.compileCaseChainWithM
                  (Fir.Wasm.compileCode context) .scalarUInt8
                  discr alts fallback =
                .ok elseBody := by
            simpa only [modeEq] using elseCompiled
          rw [thenCompiled, elseCompiled'] at compiled
          injection compiled with symbolicEq
          subst symbolic
          cases discrFound :
              findFVar? (functionBindings sourceFunction) discr with
          | none =>
              change findFVar?
                (sourceFunction.params.toList ++ sourceFunction.locals.toList)
                discr = none at discrFound
              simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction, discrFound,
                Bind.bind, Except.bind, Pure.pure, Except.pure]
                at targetCompiled
          | some discrIndex =>
              change findFVar?
                (sourceFunction.params.toList ++ sourceFunction.locals.toList)
                discr = some discrIndex at discrFound
              cases thenAdapted :
                  instructions sourceModule sourceFunction (none :: labels)
                    thenBody with
              | error error =>
                  simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                    discrFound, thenAdapted, Bind.bind, Except.bind,
                    Pure.pure, Except.pure] at targetCompiled
              | ok thenTarget =>
                  cases elseAdapted :
                      instructions sourceModule sourceFunction (none :: labels)
                        elseBody with
                  | error error =>
                      simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                        discrFound, thenAdapted, elseAdapted, Bind.bind,
                        Except.bind, Pure.pure, Except.pure] at targetCompiled
                  | ok elseTarget =>
                      simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                        discrFound, thenAdapted, elseAdapted, Bind.bind,
                        Except.bind, Pure.pure, Except.pure] at targetCompiled
                      exact
                        ⟨thenTarget, elseTarget, discrIndex,
                          ⟨thenBody, thenCompiled, thenAdapted⟩,
                          ⟨elseBody, elseCompiled, elseAdapted⟩,
                          rfl, targetCompiled.symm⟩

/--
Invert production compilation and adaptation of a singleton constructor case.
The selected arm, discriminator local, concrete `getTag` import, and exact
generated test are recovered from the compiler result; none is supplied by a
source evaluation or a translation certificate.
-/
theorem CodeAdapted.singleObjectConstructorCases_eq
    {context : Fir.Wasm.Context} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {labels : LabelContext}
    {cases : LCNF.Cases .impure} {info : LCNF.CtorInfo}
    {selected : LCNF.Code .impure} {target : Wasm.Program}
    (altsEq : cases.alts.toList = [.ctorAlt info selected])
    (modeEq : Fir.Wasm.caseDiscriminatorMode context cases.discr = .objectTag)
    (fits : Fir.Wasm.constructorTagFitsUInt64 info = true)
    (adapted : CodeAdapted context sourceModule sourceFunction labels
      (.cases cases) target) :
    ∃ selectedTarget discrIndex getTagIndex,
      CodeAdapted context sourceModule sourceFunction (none :: labels) selected
          selectedTarget ∧
      findFVar? (functionBindings sourceFunction) cases.discr =
        some discrIndex ∧
      callIndex? sourceModule (.runtime .getTag) = some getTagIndex ∧
      target = [.localGet discrIndex, .call getTagIndex,
        .constI64 (UInt64.ofNat info.cidx), .eqI64,
        .iff 0 0 selectedTarget [.unreachable]] := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  rw [altsEq] at core
  simp only [Fir.Wasm.compileCaseFallbackWithM,
    Fir.Wasm.compileCaseChainWithM, Fir.Wasm.isDefaultAlt,
    Fir.Wasm.caseConstructorTagFits, modeEq, fits, ↓reduceIte] at core
  cases selectedCore : Fir.Wasm.compileCodeCore context selected with
  | none =>
      rw [selectedCore] at core
      change none = some (Except.ok symbolic) at core
      cases core
  | some selectedResult =>
      cases selectedResult with
      | error error =>
          rw [selectedCore] at core
          change some (Except.error error) = some (Except.ok symbolic) at core
          cases core
      | ok selectedCode =>
          rw [selectedCore] at core
          injection core with symbolicEq
          injection symbolicEq with symbolicEq
          subst symbolic
          have selectedCompiled :
              Fir.Wasm.compileCode context selected = .ok selectedCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr selectedCore
          cases discrFound :
              findFVar? (functionBindings sourceFunction) cases.discr with
          | none =>
              change findFVar?
                (sourceFunction.params.toList ++ sourceFunction.locals.toList)
                cases.discr = none at discrFound
              simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction, discrFound,
                Bind.bind, Except.bind, Pure.pure, Except.pure]
                at targetCompiled
          | some discrIndex =>
              change findFVar?
                (sourceFunction.params.toList ++ sourceFunction.locals.toList)
                cases.discr = some discrIndex at discrFound
              cases getTagFound :
                  callIndex? sourceModule (.runtime .getTag) with
              | none =>
                  simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                    discrFound, getTagFound, Bind.bind, Except.bind,
                    Pure.pure, Except.pure] at targetCompiled
              | some getTagIndex =>
                  cases selectedAdapted :
                      instructions sourceModule sourceFunction (none :: labels)
                        selectedCode with
                  | error error =>
                      simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                        discrFound, getTagFound, selectedAdapted,
                        Bind.bind, Except.bind, Pure.pure, Except.pure]
                        at targetCompiled
                  | ok selectedTarget =>
                      simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions, instruction,
                        discrFound, getTagFound, selectedAdapted,
                        Bind.bind, Except.bind, Pure.pure, Except.pure]
                        at targetCompiled
                      exact ⟨selectedTarget, discrIndex, getTagIndex,
                        ⟨selectedCode, selectedCompiled, selectedAdapted⟩,
                        rfl, rfl, targetCompiled.symm⟩

/--
Invert production compilation and adaptation of two ordered object-constructor
arms followed by a default. All three adapted branch targets and the complete
nested test are recovered from the executable compiler and adapter.
-/
theorem CodeAdapted.twoObjectConstructorDefaultCases_eq
    {context : Fir.Wasm.Context} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {labels : LabelContext}
    {cases : LCNF.Cases .impure}
    {firstInfo secondInfo : LCNF.CtorInfo}
    {firstBranch secondBranch defaultBranch : LCNF.Code .impure}
    {target : Wasm.Program}
    (altsEq : cases.alts.toList =
      [.ctorAlt firstInfo firstBranch, .ctorAlt secondInfo secondBranch,
        .default defaultBranch])
    (modeEq : Fir.Wasm.caseDiscriminatorMode context cases.discr = .objectTag)
    (firstFits : Fir.Wasm.constructorTagFitsUInt64 firstInfo = true)
    (secondFits : Fir.Wasm.constructorTagFitsUInt64 secondInfo = true)
    (adapted : CodeAdapted context sourceModule sourceFunction labels
      (.cases cases) target) :
    ∃ firstTarget secondTarget defaultTarget discrIndex getTagIndex,
      CodeAdapted context sourceModule sourceFunction (none :: labels) firstBranch
          firstTarget ∧
      CodeAdapted context sourceModule sourceFunction
          (none :: none :: labels) secondBranch
          secondTarget ∧
      CodeAdapted context sourceModule sourceFunction
          (none :: none :: labels) defaultBranch
          defaultTarget ∧
      findFVar? (functionBindings sourceFunction) cases.discr =
        some discrIndex ∧
      callIndex? sourceModule (.runtime .getTag) = some getTagIndex ∧
      target =
        [.localGet discrIndex, .call getTagIndex,
          .constI64 (UInt64.ofNat firstInfo.cidx), .eqI64,
          .iff 0 0 firstTarget
            [.localGet discrIndex, .call getTagIndex,
              .constI64 (UInt64.ofNat secondInfo.cidx), .eqI64,
              .iff 0 0 secondTarget defaultTarget]] := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  rw [altsEq] at core
  simp only [Fir.Wasm.compileCaseFallbackWithM,
    Fir.Wasm.compileCaseChainWithM, Fir.Wasm.isDefaultAlt,
    List.find?,
    Fir.Wasm.caseConstructorTagFits, modeEq, firstFits, secondFits,
    ↓reduceIte] at core
  cases defaultCore : Fir.Wasm.compileCodeCore context defaultBranch with
  | none =>
      rw [defaultCore] at core
      cases core
  | some defaultResult =>
      cases defaultResult with
      | error error =>
          rw [defaultCore] at core
          cases core
      | ok defaultCode =>
          cases firstCore :
              Fir.Wasm.compileCodeCore context firstBranch with
          | none =>
              rw [defaultCore, firstCore] at core
              cases core
          | some firstResult =>
              cases firstResult with
              | error error =>
                  rw [defaultCore, firstCore] at core
                  cases core
              | ok firstCode =>
                  cases secondCore :
                      Fir.Wasm.compileCodeCore context secondBranch with
                  | none =>
                      rw [defaultCore, firstCore, secondCore] at core
                      cases core
                  | some secondResult =>
                      cases secondResult with
                      | error error =>
                          rw [defaultCore, firstCore, secondCore] at core
                          cases core
                      | ok secondCode =>
                          rw [defaultCore, firstCore, secondCore] at core
                          injection core with symbolicEq
                          injection symbolicEq with symbolicEq
                          subst symbolic
                          have firstCompiled :
                              Fir.Wasm.compileCode context firstBranch =
                                .ok firstCode :=
                            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr firstCore
                          have secondCompiled :
                              Fir.Wasm.compileCode context secondBranch =
                                .ok secondCode :=
                            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr secondCore
                          have defaultCompiled :
                              Fir.Wasm.compileCode context defaultBranch =
                                .ok defaultCode :=
                            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr
                              defaultCore
                          cases discrFound :
                              findFVar?
                                (functionBindings sourceFunction)
                                cases.discr with
                          | none =>
                              change findFVar?
                                (sourceFunction.params.toList ++
                                  sourceFunction.locals.toList)
                                cases.discr = none at discrFound
                              simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions,
                                instruction, discrFound, Bind.bind,
                                Except.bind, Pure.pure, Except.pure]
                                at targetCompiled
                          | some discrIndex =>
                              change findFVar?
                                (sourceFunction.params.toList ++
                                  sourceFunction.locals.toList)
                                cases.discr = some discrIndex at discrFound
                              cases getTagFound :
                                  callIndex? sourceModule
                                    (.runtime .getTag) with
                              | none =>
                                  simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq, instructions,
                                    instruction, discrFound, getTagFound,
                                    Bind.bind, Except.bind, Pure.pure,
                                    Except.pure] at targetCompiled
                              | some getTagIndex =>
                                  cases firstAdapted :
                                      instructions sourceModule sourceFunction
                                        (none :: labels) firstCode with
                                  | error error =>
                                      simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq,
                                        instructions, instruction, discrFound,
                                        getTagFound, firstAdapted, Bind.bind,
                                        Except.bind, Pure.pure, Except.pure]
                                        at targetCompiled
                                  | ok firstTarget =>
                                      cases secondAdapted :
                                          instructions sourceModule
                                            sourceFunction
                                              (none :: none :: labels)
                                              secondCode with
                                      | error error =>
                                          simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq,
                                            instructions, instruction,
                                            discrFound, getTagFound,
                                            firstAdapted, secondAdapted,
                                            Bind.bind, Except.bind, Pure.pure,
                                            Except.pure] at targetCompiled
                                      | ok secondTarget =>
                                          cases defaultAdapted :
                                              instructions sourceModule
                                                sourceFunction
                                                (none :: none :: labels)
                                                defaultCode with
                                          | error error =>
                                              simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq,
                                                instructions, instruction,
                                                discrFound, getTagFound,
                                                firstAdapted, secondAdapted,
                                                defaultAdapted, Bind.bind,
                                                Except.bind, Pure.pure,
                                                Except.pure] at targetCompiled
                                          | ok defaultTarget =>
                                              simp [Fir.Wasm.caseTagTest, Fir.Wasm.caseTagEq,
                                                instructions, instruction,
                                                discrFound, getTagFound,
                                                firstAdapted, secondAdapted,
                                                defaultAdapted, Bind.bind,
                                                Except.bind, Pure.pure,
                                                Except.pure] at targetCompiled
                                              exact
                                                ⟨firstTarget, secondTarget,
                                                  defaultTarget, discrIndex,
                                                  getTagIndex,
                                                  ⟨firstCode, firstCompiled,
                                                    firstAdapted⟩,
                                                  ⟨secondCode, secondCompiled,
                                                    secondAdapted⟩,
                                                  ⟨defaultCode,
                                                    defaultCompiled,
                                                    defaultAdapted⟩,
                                                  rfl, rfl,
                                                  targetCompiled.symm⟩

/-- Invert one successful adapter sequence step. -/
theorem instructions_cons_eq_ok
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {head : Fir.Wasm.Instruction}
    {rest : List Fir.Wasm.Instruction} {target : Wasm.Program}
    (adapted :
      instructions sourceModule sourceFunction labels (head :: rest) =
        .ok target) :
    ∃ targetHead targetRest,
      instruction sourceModule sourceFunction labels head = .ok targetHead ∧
        instructions sourceModule sourceFunction labels rest =
          .ok targetRest ∧
        target = targetHead :: targetRest := by
  cases headAdapted :
      instruction sourceModule sourceFunction labels head with
  | error error =>
      have impossible :
          Except.error error = Except.ok target := by
        simpa [instructions, headAdapted, pure, Except.pure, Bind.bind,
          Except.bind] using adapted
      cases impossible
  | ok targetHead =>
      cases restAdapted :
          instructions sourceModule sourceFunction labels rest with
      | error error =>
          have impossible :
              Except.error error = Except.ok target := by
            simpa [instructions, headAdapted, restAdapted, pure, Except.pure,
              Bind.bind, Except.bind] using adapted
          cases impossible
      | ok targetRest =>
          have targetEq : targetHead :: targetRest = target := by
            simpa [instructions, headAdapted, restAdapted, pure, Except.pure,
              Bind.bind, Except.bind] using adapted
          exact ⟨targetHead, targetRest, rfl, rfl, targetEq.symm⟩

/-- Invert successful adaptation across an arbitrary symbolic instruction
append. The target split is the exact homomorphic split used by argument-prefix
assembly; it contains no execution premise. -/
theorem instructions_append_eq_ok
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {left right : List Fir.Wasm.Instruction} {target : Wasm.Program}
    (adapted :
      instructions sourceModule sourceFunction labels (left ++ right) =
        .ok target) :
    ∃ targetLeft targetRight,
      instructions sourceModule sourceFunction labels left = .ok targetLeft ∧
        instructions sourceModule sourceFunction labels right =
          .ok targetRight ∧
        target = targetLeft ++ targetRight := by
  cases leftAdapted :
      instructions sourceModule sourceFunction labels left with
  | error error =>
      rw [FirTalos.Correctness.instructions_append, leftAdapted] at adapted
      contradiction
  | ok targetLeft =>
      rw [FirTalos.Correctness.instructions_append, leftAdapted] at adapted
      cases rightAdapted :
          instructions sourceModule sourceFunction labels right with
      | error error =>
          rw [rightAdapted] at adapted
          contradiction
      | ok targetRight =>
          rw [rightAdapted] at adapted
          exact ⟨targetLeft, targetRight, rfl, rfl,
            (Except.ok.inj adapted).symm⟩

/--
Syntax-directed characterization of the argument code and ABI kinds emitted
by `compileArg`.  The relation is deliberately independent of target
numbering: numeric locals are fixed later by successful Talos adaptation.
-/
inductive ConstructorArgsCompiled (context : Fir.Wasm.Context) :
    List (LCNF.Arg .impure) → List Fir.Wasm.Instruction →
      List AbiKind → Prop where
  | nil : ConstructorArgsCompiled context [] [] []
  | erased
      (rest : ConstructorArgsCompiled context args argumentCode fieldKinds) :
      ConstructorArgsCompiled context (.erased :: args)
        (.i32Const .erased 0 :: argumentCode) (.erased :: fieldKinds)
  | fvar
      (kindFound :
        Fir.Wasm.findLocalKind? context.localKinds fvarId = some kind)
      (rest : ConstructorArgsCompiled context args argumentCode fieldKinds) :
      ConstructorArgsCompiled context (.fvar fvarId :: args)
        (.localGet fvarId :: argumentCode) (kind :: fieldKinds)

/--
Syntax-directed characterization of the argument code emitted by
`compileDeclarationArguments`.

Unlike `ConstructorArgsCompiled`, the `canonicalErased` constructor records
that a declaration-level `void` slot may replace any compiler-selected source
argument by the canonical physical zero.  Source-semantic typing at `.erased`
is required later, at the execution boundary; this static relation contains
only production compiler facts.
-/
inductive DeclarationArgsCompiled (context : Fir.Wasm.Context) :
    List (LCNF.Arg .impure) → List Fir.Wasm.Instruction →
      List AbiKind → Prop where
  | nil : DeclarationArgsCompiled context [] [] []
  | canonicalErased
      (arg : LCNF.Arg .impure)
      (rest : DeclarationArgsCompiled context args argumentCode kinds) :
      DeclarationArgsCompiled context (arg :: args)
        (.i32Const .erased 0 :: argumentCode) (.erased :: kinds)
  | fvar
      (kindFound :
        Fir.Wasm.findLocalKind? context.localKinds fvarId = some kind)
      (rest : DeclarationArgsCompiled context args argumentCode kinds) :
      DeclarationArgsCompiled context (.fvar fvarId :: args)
        (.localGet fvarId :: argumentCode) (kind :: kinds)

/--
The source-order physical constructor operands produced by compiled arguments
refine the corresponding evaluated source values at their compiler-selected
ABI kinds. This relation is target-numbering independent and contains no
allocation or execution witness.
-/
inductive ConstructorArgumentsRelated (witness : RefinementWitness) :
    List AbiKind → List Wasm.Value → List Value → Prop where
  | nil : ConstructorArgumentsRelated witness [] [] []
  | cons
      (head : PhysicalValueRel witness kind physical semantic)
      (rest :
        ConstructorArgumentsRelated witness kinds physicals semanticValues) :
      ConstructorArgumentsRelated witness (kind :: kinds)
        (physical :: physicals) (semantic :: semanticValues)

/-- Compiled argument refinement preserves source/ABI arity. -/
theorem ConstructorArgumentsRelated.semanticLength
    {witness : RefinementWitness} {kinds : List AbiKind}
    {physicals : List Wasm.Value} {semanticValues : List Value}
    (related :
      ConstructorArgumentsRelated witness kinds physicals semanticValues) :
    semanticValues.length = kinds.length := by
  induction related with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Compiled argument refinement preserves physical/ABI arity. -/
theorem ConstructorArgumentsRelated.physicalLength
    {witness : RefinementWitness} {kinds : List AbiKind}
    {physicals : List Wasm.Value} {semanticValues : List Value}
    (related :
      ConstructorArgumentsRelated witness kinds physicals semanticValues) :
    physicals.length = kinds.length := by
  induction related with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Independently related argument rows concatenate without changing their
source order or physical Wasm lanes. -/
theorem ConstructorArgumentsRelated.append
    {witness : RefinementWitness}
    {leftKinds rightKinds : List AbiKind}
    {leftPhysical rightPhysical : List Wasm.Value}
    {leftSemantic rightSemantic : List Value}
    (left : ConstructorArgumentsRelated witness leftKinds leftPhysical
      leftSemantic)
    (right : ConstructorArgumentsRelated witness rightKinds rightPhysical
      rightSemantic) :
    ConstructorArgumentsRelated witness (leftKinds ++ rightKinds)
      (leftPhysical ++ rightPhysical) (leftSemantic ++ rightSemantic) := by
  induction left with
  | nil => simpa using right
  | cons head rest ih => exact .cons head ih

/-- Resolve one semantic argument position to the ABI kind and physical lane
related at the same position. -/
theorem ConstructorArgumentsRelated.resolveAt
    {witness : RefinementWitness}
    {kinds : List AbiKind} {physicals : List Wasm.Value}
    {semanticValues : List Value}
    (related :
      ConstructorArgumentsRelated witness kinds physicals semanticValues)
    {index : Nat} {semantic : Value}
    (semanticFound : semanticValues[index]? = some semantic) :
    ∃ kind physical,
      kinds[index]? = some kind ∧
        physicals[index]? = some physical ∧
          PhysicalValueRel witness kind physical semantic := by
  induction related generalizing index with
  | nil => simp at semanticFound
  | @cons kind physical headSemantic kinds physicals semanticValues
      head rest ih =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero] at semanticFound
          have semanticEq : semantic = headSemantic :=
            (Option.some.inj semanticFound).symm
          subst semantic
          exact ⟨kind, physical, rfl, rfl, head⟩
      | succ index =>
          simp only [List.getElem?_cons_succ] at semanticFound
          obtain ⟨resolvedKind, resolvedPhysical, kindFound, physicalFound,
              valueRelated⟩ := ih semanticFound
          exact ⟨resolvedKind, resolvedPhysical, by simpa using kindFound,
            by simpa using physicalFound, valueRelated⟩

/-- Pointwise ABI refinement transports an already-related physical argument
row to the declaration's expected parameter kinds without changing either the
physical operands or their semantic values. -/
private theorem ConstructorArgumentsRelated.ofListRefines
    {witness : RefinementWitness}
    {actual expected : List AbiKind}
    {physicals : List Wasm.Value} {semanticValues : List Value}
    (related :
      ConstructorArgumentsRelated witness actual physicals semanticValues)
    (sizes : actual.length = expected.length)
    (pointwise :
      (actual.zip expected).all
          (fun pair => pair.fst.refines pair.snd) = true) :
    ConstructorArgumentsRelated witness expected physicals semanticValues := by
  induction related generalizing expected with
  | nil =>
      cases expected with
      | nil => exact .nil
      | cons expectedKind expectedKinds => simp at sizes
  | @cons actualKind physical semantic actualKinds physicals semanticValues
      head rest ih =>
      cases expectedList : expected with
      | nil => simp [expectedList] at sizes
      | cons expectedKind expectedKinds =>
          have splitPointwise :
              actualKind.refines expectedKind = true ∧
                (actualKinds.zip expectedKinds).all
                    (fun pair => pair.fst.refines pair.snd) = true := by
            simpa [expectedList] using pointwise
          have headRefines : actualKind.refines expectedKind = true := by
            exact splitPointwise.1
          have tailRefines :
              (actualKinds.zip expectedKinds).all
                  (fun pair => pair.fst.refines pair.snd) = true := by
            exact splitPointwise.2
          have tailSizes : actualKinds.length = expectedKinds.length := by
            simpa [expectedList] using sizes
          have tail := ih (expected := expectedKinds) tailSizes tailRefines
          exact .cons (head.ofRefines headRefines) tail

/-- Pointwise ABI refinement transports an already-related physical argument
row to the declaration's expected parameter kinds without changing either the
physical operands or their semantic values. -/
theorem ConstructorArgumentsRelated.ofKindsRefine
    {witness : RefinementWitness}
    {actual expected : Array AbiKind}
    {physicals : List Wasm.Value} {semanticValues : List Value}
    (related :
      ConstructorArgumentsRelated witness actual.toList physicals
        semanticValues)
    (refines : Fir.Wasm.kindsRefine actual expected = true) :
    ConstructorArgumentsRelated witness expected.toList physicals
      semanticValues := by
  simp only [Fir.Wasm.kindsRefine, Bool.and_eq_true] at refines
  have sizes : actual.toList.length = expected.toList.length := by
    have sizeEq : actual.size = expected.size := beq_iff_eq.mp refines.1
    simpa using sizeEq
  have pointwise :
      (actual.toList.zip expected.toList).all
          (fun pair => pair.fst.refines pair.snd) = true := by
    have allRefines := refines.2
    rw [← Array.all_toList] at allRefines
    simpa only [Array.toList_zip] using allRefines
  exact related.ofListRefines sizes pointwise

/-- Semantic consumer typing transports an already-related physical argument
row to the exact parameter ABI without requiring a directional comparison of
the compiler carriers.

This is the general boundary needed for Lean's compatible object family: a
physical `.tobject` argument may enter an `.object` parameter exactly when its
source value is semantically known to be heap-backed. The theorem changes
neither the physical values nor the source values. -/
theorem ConstructorArgumentsRelated.ofSemanticValuesAtAbi
    {witness : RefinementWitness}
    {actual expected : List AbiKind}
    {physicals : List Wasm.Value} {semanticValues : List Value}
    (related :
      ConstructorArgumentsRelated witness actual physicals semanticValues)
    (typed : SemanticValuesAtAbi expected semanticValues) :
    ConstructorArgumentsRelated witness expected physicals semanticValues := by
  induction related generalizing expected with
  | nil =>
      cases typed
      exact .nil
  | cons head rest ih =>
      cases typed with
      | cons typedHead typedRest =>
          exact .cons (head.ofSemanticValueAtAbi typedHead) (ih typedRest)

/-- Pointwise array refinement exposes the relation at any pair of successful
lookups. This is the index-shaped form used by generated closure projections. -/
theorem kindsRefine_getElem
    {actual expected : Array AbiKind}
    {index : Nat} {actualKind expectedKind : AbiKind}
    (refines : Fir.Wasm.kindsRefine actual expected = true)
    (actualAt : actual[index]? = some actualKind)
    (expectedAt : expected[index]? = some expectedKind) :
    actualKind.refines expectedKind = true := by
  simp only [Fir.Wasm.kindsRefine, Bool.and_eq_true] at refines
  have actualLt := (Array.getElem?_eq_some_iff.mp actualAt).1
  have expectedLt := (Array.getElem?_eq_some_iff.mp expectedAt).1
  have zipLt : index < (actual.zip expected).size := by
    simp only [Array.size_zip]
    omega
  have pointwise := Array.all_eq_true.mp refines.2 index zipLt
  rw [Array.getElem_zip] at pointwise
  have actualEq : actual[index] = actualKind := by
    exact Option.some.inj
      ((Array.getElem?_eq_getElem actualLt).symm.trans actualAt)
  have expectedEq : expected[index] = expectedKind := by
    exact Option.some.inj
      ((Array.getElem?_eq_getElem expectedLt).symm.trans expectedAt)
  simpa [actualEq, expectedEq] using pointwise

/--
An object-field ABI kind rules out every non-i32 physical lane. The remaining
word is exactly the one related to the source field.
-/
theorem PhysicalValueRel.objectFieldWord
    {witness : RefinementWitness} {kind : AbiKind}
    {physical : Wasm.Value} {semantic : Value}
    (related : PhysicalValueRel witness kind physical semantic)
    (objectField : kind.isObjectField = true) :
    ∃ word,
      physical = .i32 (UInt32.ofNat word.value) ∧
        ValueRel witness kind (.word32 word) semantic := by
  cases related with
  | word32 valueRelated =>
      exact ⟨_, rfl, valueRelated⟩
  | word64 valueRelated =>
      cases valueRelated <;> simp [AbiKind.isObjectField] at objectField
  | float32Bits valueRelated =>
      cases valueRelated <;> simp [AbiKind.isObjectField] at objectField
  | float64Bits valueRelated =>
      cases valueRelated <;> simp [AbiKind.isObjectField] at objectField

/--
The compiled/evaluated argument relation constructively decodes every
object-field operand and preserves its pointwise source-value refinement.
-/
theorem ConstructorArgumentsRelated.decodeObjectWords
    {witness : RefinementWitness} {fieldKinds : List AbiKind}
    {physicalArgs : List Wasm.Value} {semanticArgs : List Value}
    (related :
      ConstructorArgumentsRelated witness fieldKinds physicalArgs semanticArgs)
    (valid : fieldKinds.all AbiKind.isObjectField = true)
    (start : Nat) :
    ∃ fields,
      decodeConstructorWords start physicalArgs = .ok fields ∧
        fields.length = fieldKinds.length ∧
        ∀ (index : Nat) (kind : AbiKind) (value : Value),
          fieldKinds[index]? = some kind →
          semanticArgs[index]? = some value →
          ∃ word, fields[index]? = some word ∧
            ValueRel witness kind (.word32 word) value := by
  induction related generalizing start with
  | nil =>
      exact ⟨[], by simp [decodeConstructorWords], rfl, by
        intro index kind value kindAt
        simp at kindAt⟩
  | @cons kind physical semantic kinds physicals semanticValues head rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at valid
      obtain ⟨word, physicalEq, headRelated⟩ :=
        head.objectFieldWord valid.1
      obtain ⟨fields, decoded, lengthEq, fieldsRelated⟩ :=
        ih valid.2 (start + 1)
      subst physical
      refine ⟨word :: fields, ?_, by simp [lengthEq], ?_⟩
      · simp [decodeConstructorWords, decoded]
      · intro index actualKind value kindAt valueAt
        cases index with
        | zero =>
            simp at kindAt valueAt
            subst actualKind
            subst value
            exact ⟨word, by simp, headRelated⟩
        | succ index =>
            simp at kindAt valueAt
            obtain ⟨field, fieldAt, fieldRelated⟩ :=
              fieldsRelated index actualKind value kindAt valueAt
            exact ⟨field, by simpa, fieldRelated⟩

/--
The ABI-indexed relation produced by `compileArgs` constructively decodes the
entire Talos operand prefix into W6 lanes. This is the general external-call
counterpart of `decodeObjectWords`: all supported ABI kinds are retained, and
the decoded list remains pointwise related to the evaluated source arguments.
-/
theorem ConstructorArgumentsRelated.decodePhysicalLanes
    {witness : RefinementWitness} {kinds : List AbiKind}
    {physicalArgs : List Wasm.Value} {semanticArgs : List Value}
    (related :
      ConstructorArgumentsRelated witness kinds physicalArgs semanticArgs)
    (start : Nat) :
    ∃ lanes,
      FirTalos.Concrete.decodePhysicalLanes start kinds physicalArgs =
          .ok lanes ∧
        lanes.length = kinds.length ∧
        semanticArgs.length = kinds.length ∧
        ∀ (index : Nat) (kind : AbiKind) (lane : LaneValue) (value : Value),
          kinds[index]? = some kind →
          lanes[index]? = some lane →
          semanticArgs[index]? = some value →
          ValueRel witness kind lane value := by
  induction related generalizing start with
  | nil =>
      exact ⟨[], by simp [FirTalos.Concrete.decodePhysicalLanes], rfl, rfl, by
        intro index kind lane value kindAt
        simp at kindAt⟩
  | @cons kind physical semantic kinds physicals semanticValues head rest ih =>
      obtain ⟨headLane, headDecoded, headRelated⟩ :=
        FirTalos.Concrete.decodePhysicalLane_of_related head
      obtain ⟨lanes, tailDecoded, lanesLength, semanticLength, lanesRelated⟩ :=
        ih (start + 1)
      refine ⟨headLane :: lanes, ?_, by simp [lanesLength],
        by simp [semanticLength], ?_⟩
      · simp [FirTalos.Concrete.decodePhysicalLanes, headDecoded, tailDecoded,
          Bind.bind, Except.bind, pure, Except.pure]
      · intro index actualKind lane value kindAt laneAt valueAt
        cases index with
        | zero =>
            simp at kindAt laneAt valueAt
            subst actualKind
            subst lane
            subst value
            exact headRelated
        | succ index =>
            simp at kindAt laneAt valueAt
            exact lanesRelated index actualKind lane value
              kindAt laneAt valueAt

theorem ConstructorArgsCompiled.append
    {context : Fir.Wasm.Context}
    {leftArgs rightArgs : List (LCNF.Arg .impure)}
    {leftCode rightCode : List Fir.Wasm.Instruction}
    {leftKinds rightKinds : List AbiKind}
    (left :
      ConstructorArgsCompiled context leftArgs leftCode leftKinds)
    (right :
      ConstructorArgsCompiled context rightArgs rightCode rightKinds) :
    ConstructorArgsCompiled context (leftArgs ++ rightArgs)
      (leftCode ++ rightCode) (leftKinds ++ rightKinds) := by
  induction left with
  | nil =>
      simpa using right
  | erased rest ih =>
      simpa [List.append_assoc] using
        ConstructorArgsCompiled.erased ih
  | fvar kindFound rest ih =>
      simpa [List.append_assoc] using
        ConstructorArgsCompiled.fvar kindFound ih

theorem DeclarationArgsCompiled.append
    {context : Fir.Wasm.Context}
    {leftArgs rightArgs : List (LCNF.Arg .impure)}
    {leftCode rightCode : List Fir.Wasm.Instruction}
    {leftKinds rightKinds : List AbiKind}
    (left : DeclarationArgsCompiled context leftArgs leftCode leftKinds)
    (right : DeclarationArgsCompiled context rightArgs rightCode rightKinds) :
    DeclarationArgsCompiled context (leftArgs ++ rightArgs)
      (leftCode ++ rightCode) (leftKinds ++ rightKinds) := by
  induction left with
  | nil => simpa using right
  | canonicalErased arg rest ih =>
      simpa [List.append_assoc] using
        DeclarationArgsCompiled.canonicalErased arg ih
  | fvar kindFound rest ih =>
      simpa [List.append_assoc] using
        DeclarationArgsCompiled.fvar kindFound ih

/-- Every successful declaration-aware single-argument compilation has one
of the two proof-relevant source shapes above. -/
private theorem declarationArgCompiled_of_compile
    {context : Fir.Wasm.Context} {param : LCNF.Param .impure}
    {arg : LCNF.Arg .impure} {argument : List Fir.Wasm.Instruction}
    {kind : AbiKind}
    (compiled :
      Fir.Wasm.compileDeclarationArgument context param arg =
        .ok (argument, kind)) :
    DeclarationArgsCompiled context [arg] argument [kind] := by
  cases arg with
  | erased =>
      cases paramKind : Fir.Wasm.checkedAbiKind? param.type with
      | error error =>
          simp [Fir.Wasm.compileDeclarationArgument, Fir.Wasm.compileArg,
            paramKind, Bind.bind, Except.bind] at compiled
      | ok kindOption =>
          cases kindOption with
          | none =>
              simp [Fir.Wasm.compileDeclarationArgument, Fir.Wasm.compileArg,
                paramKind, Bind.bind, Except.bind, pure, Except.pure] at compiled
              obtain ⟨rfl, rfl⟩ := compiled
              exact .canonicalErased .erased .nil
          | some expected =>
              simp [Fir.Wasm.compileDeclarationArgument, Fir.Wasm.compileArg,
                paramKind, Bind.bind, Except.bind, pure, Except.pure] at compiled
              obtain ⟨rfl, rfl⟩ := compiled
              exact .canonicalErased .erased .nil
  | fvar fvarId =>
      cases kindFound :
          Fir.Wasm.findLocalKind? context.localKinds fvarId with
      | none =>
          simp [Fir.Wasm.compileDeclarationArgument, Fir.Wasm.compileArg,
            kindFound, Bind.bind, Except.bind] at compiled
      | some actual =>
          cases paramKind : Fir.Wasm.checkedAbiKind? param.type with
          | error error =>
              simp [Fir.Wasm.compileDeclarationArgument, Fir.Wasm.compileArg,
                kindFound, paramKind, Bind.bind, Except.bind] at compiled
          | ok kindOption =>
            cases kindOption with
            | none =>
                have pairEq :
                    ([.i32Const .erased 0], .erased) = (argument, kind) := by
                  have compiled' :
                      (Except.ok ([.i32Const .erased 0], .erased) :
                          Except Fir.Wasm.CompileError
                            (List Fir.Wasm.Instruction × AbiKind)) =
                        .ok (argument, kind) := by
                    simpa [Fir.Wasm.compileDeclarationArgument,
                      Fir.Wasm.compileArg, kindFound, paramKind, Bind.bind,
                      Except.bind, pure, Except.pure] using compiled
                  exact Except.ok.inj compiled'
                injection pairEq with codeEq kindEq
                subst argument
                subst kind
                exact .canonicalErased (.fvar fvarId) .nil
            | some expected =>
                have pairEq :
                    ([.localGet fvarId], actual) = (argument, kind) := by
                  have compiled' :
                      (Except.ok ([.localGet fvarId], actual) :
                          Except Fir.Wasm.CompileError
                            (List Fir.Wasm.Instruction × AbiKind)) =
                        .ok (argument, kind) := by
                    simpa [Fir.Wasm.compileDeclarationArgument,
                      Fir.Wasm.compileArg, kindFound, paramKind, Bind.bind,
                      Except.bind, pure, Except.pure] using compiled
                  exact Except.ok.inj compiled'
                injection pairEq with codeEq kindEq
                subst argument
                subst kind
                exact .fvar kindFound .nil
  | type expr impossible => exact nomatch impossible

private def declarationArgumentStep (context : Fir.Wasm.Context)
    (target : LCNF.Decl .impure)
    (state : List Fir.Wasm.Instruction × Array AbiKind)
    (pair : LCNF.Param .impure × LCNF.Arg .impure) :
    Except Fir.Wasm.CompileError
      (List Fir.Wasm.Instruction × Array AbiKind) := do
  let expected ←
    Fir.Wasm.checkedDeclarationParamKind context.program target pair.fst
  let (argument, actual) ←
    Fir.Wasm.compileDeclarationArgument context pair.fst pair.snd
  unless actual.leanCompatible expected do
    throw (Fir.Wasm.CompileError.malformed
      "named-call argument is not Lean-compatible with its parameter ABI")
  return (state.fst ++ argument, state.snd.push actual)

private theorem declarationArgsCompiled_of_foldlM
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {prefixArgs : List (LCNF.Arg .impure)}
    {remaining : List (LCNF.Param .impure × LCNF.Arg .impure)}
    {prefixCode argumentCode : List Fir.Wasm.Instruction}
    {prefixKinds argumentKinds : Array AbiKind}
    (prefixReady :
      DeclarationArgsCompiled context prefixArgs prefixCode
        prefixKinds.toList)
    (compiled :
      remaining.foldlM (init := (prefixCode, prefixKinds))
          (declarationArgumentStep context target) =
        .ok (argumentCode, argumentKinds)) :
    DeclarationArgsCompiled context
      (prefixArgs ++ remaining.map Prod.snd) argumentCode
      argumentKinds.toList := by
  induction remaining generalizing prefixArgs prefixCode prefixKinds with
  | nil =>
      simp only [List.foldlM_nil] at compiled
      have pairEq :
          (prefixCode, prefixKinds) = (argumentCode, argumentKinds) :=
        Except.ok.inj compiled
      injection pairEq with codeEq kindsEq
      subst argumentCode
      subst argumentKinds
      simpa using prefixReady
  | cons pair remaining ih =>
      obtain ⟨param, arg⟩ := pair
      cases expectedResult :
          Fir.Wasm.checkedDeclarationParamKind context.program target param with
      | error error =>
          simp [List.foldlM_cons, declarationArgumentStep, expectedResult,
            Bind.bind, Except.bind] at compiled
      | ok expected =>
          cases argumentResult :
              Fir.Wasm.compileDeclarationArgument context param arg with
          | error error =>
              simp [List.foldlM_cons, declarationArgumentStep,
                expectedResult, argumentResult, Bind.bind, Except.bind] at compiled
          | ok result =>
              obtain ⟨argument, actual⟩ := result
              by_cases compatible : actual.leanCompatible expected = true
              · have remainingCompiled :
                    remaining.foldlM
                        (init :=
                          (prefixCode ++ argument,
                            prefixKinds.push actual))
                        (declarationArgumentStep context target) =
                      .ok (argumentCode, argumentKinds) := by
                    simpa [List.foldlM_cons, declarationArgumentStep,
                      expectedResult, argumentResult, compatible, Bind.bind,
                      Except.bind, pure, Except.pure]
                      using compiled
                have singleton :
                    DeclarationArgsCompiled context [arg] argument [actual] :=
                  declarationArgCompiled_of_compile argumentResult
                have nextPrefix :
                    DeclarationArgsCompiled context
                      (prefixArgs ++ [arg]) (prefixCode ++ argument)
                      (prefixKinds.push actual).toList := by
                  simpa using prefixReady.append singleton
                simpa [List.append_assoc] using
                  ih nextPrefix remainingCompiled
              · simp [List.foldlM_cons, declarationArgumentStep,
                  expectedResult, argumentResult, compatible, Bind.bind,
                  Except.bind] at compiled

/-- Successful production `compileDeclarationArguments` is characterized by
`DeclarationArgsCompiled`; the proof follows the real arity guard and zipped
declaration/source row. -/
theorem DeclarationArgsCompiled.ofCompileDeclarationArguments
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {argumentKinds : Array AbiKind}
    (compiled :
      Fir.Wasm.compileDeclarationArguments context target args =
        .ok (argumentCode, argumentKinds)) :
    DeclarationArgsCompiled context args.toList argumentCode
      argumentKinds.toList := by
  have arity : args.size = target.params.size := by
    by_contra different
    have mismatch : (args.size != target.params.size) = true := by
      simp [different]
    simp [Fir.Wasm.compileDeclarationArguments, mismatch, Bind.bind,
      Except.bind] at compiled
  have notMismatch : (args.size != target.params.size) = false := by
    simp [arity]
  have folded :
      (target.params.zip args).toList.foldlM
          (init := ([], #[]))
          (declarationArgumentStep context target) =
        .ok (argumentCode, argumentKinds) := by
    unfold Fir.Wasm.compileDeclarationArguments at compiled
    simp only [notMismatch, Bool.false_eq_true, ↓reduceIte] at compiled
    rw [← Array.foldlM_toList] at compiled
    have stepEq :
        (fun (instructions, kinds) pair => do
          let expected ←
            Fir.Wasm.checkedDeclarationParamKind context.program target
              pair.fst
          let (argument, actual) ←
            Fir.Wasm.compileDeclarationArgument context pair.fst pair.snd
          unless actual.leanCompatible expected do
            throw (Fir.Wasm.CompileError.malformed
              "named-call argument is not Lean-compatible with its parameter ABI")
          return (instructions ++ argument, kinds.push actual)) =
        declarationArgumentStep context target := by
      funext state pair
      obtain ⟨instructions, kinds⟩ := state
      simp [declarationArgumentStep, Functor.map, Except.map, Bind.bind,
        Except.bind, pure, Except.pure]
    rw [stepEq] at compiled
    exact compiled
  have argsEq :
      (target.params.zip args).toList.map Prod.snd = args.toList := by
    rw [Array.toList_zip]
    apply List.map_snd_zip
    simpa using arity.le
  have characterized :=
    declarationArgsCompiled_of_foldlM
      (target := target) (prefixArgs := []) (prefixCode := [])
      (prefixKinds := #[]) DeclarationArgsCompiled.nil folded
  rw [argsEq] at characterized
  exact characterized

private theorem constructorArgsCompiled_of_foldlM
    {context : Fir.Wasm.Context}
    {prefixArgs remaining : List (LCNF.Arg .impure)}
    {prefixCode argumentCode : List Fir.Wasm.Instruction}
    {prefixKinds fieldKinds : Array AbiKind}
    (prefixReady :
      ConstructorArgsCompiled context prefixArgs prefixCode
        prefixKinds.toList)
    (compiled :
      remaining.foldlM (init := (prefixCode, prefixKinds))
          (fun (instructions, kinds) arg => do
            let (argument, kind) ← Fir.Wasm.compileArg context arg
            return (instructions ++ argument, kinds.push kind)) =
        .ok (argumentCode, fieldKinds)) :
    ConstructorArgsCompiled context (prefixArgs ++ remaining) argumentCode
      fieldKinds.toList := by
  induction remaining generalizing prefixArgs prefixCode prefixKinds with
  | nil =>
      simp only [List.foldlM_nil] at compiled
      change
        Except.ok (prefixCode, prefixKinds) =
          Except.ok (argumentCode, fieldKinds) at compiled
      have pairEq :
          (prefixCode, prefixKinds) = (argumentCode, fieldKinds) :=
        Except.ok.inj compiled
      injection pairEq with codeEq kindsEq
      subst argumentCode
      subst fieldKinds
      simpa using prefixReady
  | cons arg remaining ih =>
      cases arg with
      | erased =>
          have singleton :
              ConstructorArgsCompiled context [.erased]
                [.i32Const .erased 0] [.erased] :=
            .erased .nil
          have nextPrefix :
              ConstructorArgsCompiled context
                (prefixArgs ++ [.erased])
                (prefixCode ++ [.i32Const .erased 0])
                (prefixKinds.push .erased).toList := by
            simpa using prefixReady.append singleton
          have remainingCompiled :
              remaining.foldlM
                  (init :=
                    (prefixCode ++ [.i32Const .erased 0],
                      prefixKinds.push .erased))
                  (fun (instructions, kinds) arg => do
                    let (argument, kind) ← Fir.Wasm.compileArg context arg
                    return (instructions ++ argument, kinds.push kind)) =
                .ok (argumentCode, fieldKinds) := by
            simpa [Fir.Wasm.compileArg, Functor.map, Except.map, Bind.bind,
              Except.bind, pure, Except.pure] using compiled
          simpa [List.append_assoc] using ih nextPrefix remainingCompiled
      | fvar fvarId =>
          cases kindFound :
              Fir.Wasm.findLocalKind? context.localKinds fvarId with
          | none =>
              simp [Fir.Wasm.compileArg, kindFound, Functor.map, Except.map,
                Bind.bind, Except.bind, pure, Except.pure] at compiled
          | some kind =>
              have singleton :
                  ConstructorArgsCompiled context [.fvar fvarId]
                    [.localGet fvarId] [kind] :=
                .fvar kindFound .nil
              have nextPrefix :
                  ConstructorArgsCompiled context
                    (prefixArgs ++ [.fvar fvarId])
                    (prefixCode ++ [.localGet fvarId])
                    (prefixKinds.push kind).toList := by
                simpa using prefixReady.append singleton
              have remainingCompiled :
                  remaining.foldlM
                      (init :=
                        (prefixCode ++ [.localGet fvarId],
                          prefixKinds.push kind))
                      (fun (instructions, kinds) arg => do
                        let (argument, kind) ← Fir.Wasm.compileArg context arg
                        return (instructions ++ argument, kinds.push kind)) =
                    .ok (argumentCode, fieldKinds) := by
                simpa [Fir.Wasm.compileArg, kindFound, Functor.map, Except.map,
                  Bind.bind, Except.bind, pure, Except.pure] using compiled
              simpa [List.append_assoc] using ih nextPrefix remainingCompiled
      | type expr impossible =>
          exact nomatch impossible

/--
Successful production `compileArgs` is characterized by
`ConstructorArgsCompiled`; no parallel argument compiler is trusted.
-/
theorem ConstructorArgsCompiled.ofCompileArgs
    {context : Fir.Wasm.Context}
    {args : Array (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {fieldKinds : Array AbiKind}
    (compiled :
      Fir.Wasm.compileArgs context args = .ok (argumentCode, fieldKinds)) :
    ConstructorArgsCompiled context args.toList argumentCode
      fieldKinds.toList := by
  apply constructorArgsCompiled_of_foldlM
    (prefixArgs := []) (prefixCode := []) (prefixKinds := #[]) .nil
  unfold Fir.Wasm.compileArgs at compiled
  rw [← Array.foldlM_toList] at compiled
  exact compiled

/-- Raw compiler argument facts and the live state relation recover the
source-semantic ABI row without executing or adapting the argument prefix. -/
theorem ConstructorArgsCompiled.semanticValuesAtAbi
    {context : Fir.Wasm.Context}
    {sourceFunction : Fir.Wasm.Function}
    {args : List (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {kinds : List AbiKind}
    {semanticArgs : List Value}
    {sourceRuntime : RuntimeState} {sourceEnv : Env}
    {initial : Wasm.Store Host} {locals : Wasm.Locals}
    {witness : RefinementWitness}
    (compiled : ConstructorArgsCompiled context args argumentCode kinds)
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (evaluated : args.mapM (evalArg sourceEnv) = .ok semanticArgs)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals
        witness) :
    SemanticValuesAtAbi kinds semanticArgs := by
  induction compiled generalizing semanticArgs with
  | nil =>
      have semanticEq : semanticArgs = [] := by
        change (Except.ok [] : Except RuntimeFault (List Value)) =
          Except.ok semanticArgs at evaluated
        exact (Except.ok.inj evaluated).symm
      subst semanticArgs
      exact .nil
  | @erased args argumentCode kinds rest ih =>
      cases restEvaluated : args.mapM (evalArg sourceEnv) with
      | error fault =>
          rw [List.mapM_cons] at evaluated
          simp [evalArg, restEvaluated, Bind.bind, Except.bind] at evaluated
      | ok restValues =>
          have semanticEq : semanticArgs = .erased :: restValues := by
            rw [List.mapM_cons] at evaluated
            simpa [evalArg, restEvaluated, Bind.bind, Except.bind, pure,
              Except.pure] using evaluated.symm
          subst semanticArgs
          exact .cons .erased (ih restEvaluated)
  | @fvar fvarId kind args argumentCode kinds kindFound rest ih =>
      cases sourceLookup : lookup sourceEnv fvarId with
      | none =>
          rw [List.mapM_cons] at evaluated
          simp [evalArg, sourceLookup, Bind.bind, Except.bind] at evaluated
      | some sourceValue =>
          cases restEvaluated : args.mapM (evalArg sourceEnv) with
          | error fault =>
              rw [List.mapM_cons] at evaluated
              simp [evalArg, sourceLookup, restEvaluated, Bind.bind,
                Except.bind] at evaluated
          | ok restValues =>
              have localCompiled :
                  Fir.Wasm.getLocal context fvarId =
                    .ok (.localGet fvarId, kind) := by
                simp [Fir.Wasm.getLocal, kindFound]
              obtain ⟨index, localFound, kindAt⟩ :=
                localsAligned localCompiled
              obtain ⟨physical, _physicalFound, physicalRelated⟩ :=
                stateRelated.resolve sourceLookup localFound kindAt
              have semanticEq : semanticArgs = sourceValue :: restValues := by
                rw [List.mapM_cons] at evaluated
                simpa [evalArg, sourceLookup, restEvaluated, Bind.bind,
                  Except.bind, pure, Except.pure] using evaluated.symm
              subst semanticArgs
              exact .cons physicalRelated.semanticValueAtAbi
                (ih restEvaluated)

/--
Compiler-characterized source arguments, successful source evaluation, the
real adapter, and the concrete state relation determine an executable mixed
constructor prefix.  In particular, an erased source field contributes the
canonical physical zero without requiring a source local.
-/
theorem ConstructorArgsCompiled.ready
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {args : List (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {fieldKinds : List AbiKind}
    {targetArguments : Wasm.Program}
    {semanticArgs : List Value}
    {sourceRuntime : RuntimeState}
    {sourceEnv : Env}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    (compiled :
      ConstructorArgsCompiled context args argumentCode fieldKinds)
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (adapted :
      instructions sourceModule sourceFunction labels argumentCode =
        .ok targetArguments)
    (evaluated : args.mapM (evalArg sourceEnv) = .ok semanticArgs)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals
        witness) :
    ∃ physicalArgs,
      ConstructorArgsReady locals targetArguments physicalArgs ∧
        physicalArgs.length = fieldKinds.length ∧
        ConstructorArgumentsRelated witness fieldKinds physicalArgs
          semanticArgs := by
  induction compiled generalizing targetArguments semanticArgs with
  | nil =>
      have targetEq : targetArguments = [] := by
        simpa [instructions, pure, Except.pure] using adapted.symm
      have semanticEq : semanticArgs = [] := by
        change (Except.ok [] : Except RuntimeFault (List Value)) =
          Except.ok semanticArgs at evaluated
        exact (Except.ok.inj evaluated).symm
      subst targetArguments
      subst semanticArgs
      exact ⟨[], .nil, rfl, .nil⟩
  | @erased args argumentCode fieldKinds rest ih =>
      obtain ⟨targetHead, targetRest, headAdapted, restAdapted, targetEq⟩ :=
        instructions_cons_eq_ok adapted
      have targetHeadEq : targetHead = .const 0 := by
        simpa [instruction, pure, Except.pure] using headAdapted.symm
      cases restEvaluated :
          _root_.List.mapM (evalArg sourceEnv) args with
      | error fault =>
          rw [List.mapM_cons] at evaluated
          simp only [evalArg, restEvaluated, Functor.map, Except.map,
            Bind.bind, Except.bind] at evaluated
          contradiction
      | ok restValues =>
          have semanticEq : semanticArgs = .erased :: restValues := by
            rw [List.mapM_cons] at evaluated
            simpa [evalArg, restEvaluated, Functor.map, Except.map, Bind.bind,
              Except.bind, pure, Except.pure] using evaluated.symm
          obtain ⟨physicalArgs, ready, lengthEq, argumentsRelated⟩ :=
            ih restAdapted restEvaluated
          subst targetHead
          subst targetArguments
          subst semanticArgs
          exact ⟨.i32 0 :: physicalArgs, .erased ready, by
            simp [lengthEq], .cons (.word32 .erased) argumentsRelated⟩
  | @fvar fvarId kind args argumentCode fieldKinds kindFound rest ih =>
      obtain ⟨targetHead, targetRest, headAdapted, restAdapted, targetEq⟩ :=
        instructions_cons_eq_ok adapted
      cases sourceLookup : lookup sourceEnv fvarId with
      | none =>
          rw [List.mapM_cons] at evaluated
          simp only [evalArg, sourceLookup, Functor.map, Except.map,
            Bind.bind, Except.bind] at evaluated
          contradiction
      | some sourceValue =>
          cases restEvaluated :
              _root_.List.mapM (evalArg sourceEnv) args with
          | error fault =>
              rw [List.mapM_cons] at evaluated
              simp only [evalArg, sourceLookup, restEvaluated, Functor.map,
                Except.map, Bind.bind, Except.bind] at evaluated
              contradiction
          | ok restValues =>
              have localCompiled :
                  Fir.Wasm.getLocal context fvarId =
                    .ok (.localGet fvarId, kind) := by
                simp [Fir.Wasm.getLocal, kindFound]
              obtain ⟨index, localFound, kindAt⟩ :=
                localsAligned localCompiled
              have localFound' :
                  findFVar?
                      (sourceFunction.params.toList ++
                        sourceFunction.locals.toList)
                      fvarId = some index := by
                simpa [functionBindings] using localFound
              have targetHeadEq : targetHead = .localGet index := by
                have adaptedEq :
                    (Except.ok (.localGet index) :
                      Except AdapterError Wasm.Instruction) =
                      Except.ok targetHead := by
                  simpa [instruction, localFound', pure, Except.pure] using
                    headAdapted
                exact (Except.ok.inj adaptedEq).symm
              obtain ⟨physical, physicalFound, physicalRelated⟩ :=
                stateRelated.resolve sourceLookup localFound kindAt
              have semanticEq : semanticArgs = sourceValue :: restValues := by
                rw [List.mapM_cons] at evaluated
                simpa [evalArg, sourceLookup, restEvaluated, Functor.map,
                  Except.map, Bind.bind, Except.bind, pure, Except.pure] using
                    evaluated.symm
              obtain ⟨physicalArgs, ready, lengthEq, argumentsRelated⟩ :=
                ih restAdapted restEvaluated
              subst targetHead
              subst targetArguments
              subst semanticArgs
              exact ⟨physical :: physicalArgs,
                .localGet physicalFound ready, by simp [lengthEq],
                .cons physicalRelated argumentsRelated⟩

/-- Declaration-aware argument code executes to the same semantic ABI row.
The only additional source fact is pointwise semantic typing: it justifies
discarding the compiler-selected value of a `void` argument when lowering
canonicalizes that physical lane to zero. -/
theorem DeclarationArgsCompiled.ready
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {args : List (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {kinds : List AbiKind}
    {targetArguments : Wasm.Program}
    {semanticArgs : List Value}
    {sourceRuntime : RuntimeState} {sourceEnv : Env}
    {initial : Wasm.Store Host} {locals : Wasm.Locals}
    {witness : RefinementWitness}
    (compiled : DeclarationArgsCompiled context args argumentCode kinds)
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (adapted :
      instructions sourceModule sourceFunction labels argumentCode =
        .ok targetArguments)
    (evaluated : args.mapM (evalArg sourceEnv) = .ok semanticArgs)
    (semanticTyped : SemanticValuesAtAbi kinds semanticArgs)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals
        witness) :
    ∃ physicalArgs,
      ConstructorArgsReady locals targetArguments physicalArgs ∧
        physicalArgs.length = kinds.length ∧
        ConstructorArgumentsRelated witness kinds physicalArgs semanticArgs := by
  induction compiled generalizing targetArguments semanticArgs with
  | nil =>
      have targetEq : targetArguments = [] := by
        simpa [instructions, pure, Except.pure] using adapted.symm
      have semanticEq : semanticArgs = [] := by
        change (Except.ok [] : Except RuntimeFault (List Value)) =
          Except.ok semanticArgs at evaluated
        exact (Except.ok.inj evaluated).symm
      subst targetArguments
      subst semanticArgs
      exact ⟨[], .nil, rfl, .nil⟩
  | @canonicalErased args argumentCode kinds arg rest ih =>
      obtain ⟨targetHead, targetRest, headAdapted, restAdapted, targetEq⟩ :=
        instructions_cons_eq_ok adapted
      have targetHeadEq : targetHead = .const 0 := by
        simpa [instruction, pure, Except.pure] using headAdapted.symm
      cases headEvaluated : evalArg sourceEnv arg with
      | error fault =>
          rw [List.mapM_cons] at evaluated
          simp [headEvaluated, Bind.bind, Except.bind] at evaluated
      | ok sourceValue =>
          cases restEvaluated : args.mapM (evalArg sourceEnv) with
          | error fault =>
              rw [List.mapM_cons] at evaluated
              simp [headEvaluated, restEvaluated, Bind.bind, Except.bind] at evaluated
          | ok restValues =>
              have semanticEq :
                  semanticArgs = sourceValue :: restValues := by
                rw [List.mapM_cons] at evaluated
                simpa [headEvaluated, restEvaluated, Bind.bind, Except.bind,
                  pure, Except.pure] using evaluated.symm
              subst semanticArgs
              cases semanticTyped with
              | cons headTyped restTyped =>
                  cases headTyped
                  obtain ⟨physicalArgs, ready, lengthEq, argumentsRelated⟩ :=
                    ih restAdapted restEvaluated restTyped
                  subst targetHead
                  subst targetArguments
                  exact ⟨.i32 0 :: physicalArgs, .erased ready,
                    by simp [lengthEq],
                    .cons (.word32 .erased) argumentsRelated⟩
  | @fvar fvarId kind args argumentCode kinds kindFound rest ih =>
      obtain ⟨targetHead, targetRest, headAdapted, restAdapted, targetEq⟩ :=
        instructions_cons_eq_ok adapted
      cases sourceLookup : lookup sourceEnv fvarId with
      | none =>
          rw [List.mapM_cons] at evaluated
          simp [evalArg, sourceLookup, Bind.bind, Except.bind] at evaluated
      | some sourceValue =>
          cases restEvaluated : args.mapM (evalArg sourceEnv) with
          | error fault =>
              rw [List.mapM_cons] at evaluated
              simp [evalArg, sourceLookup, restEvaluated, Bind.bind,
                Except.bind] at evaluated
          | ok restValues =>
              have localCompiled :
                  Fir.Wasm.getLocal context fvarId =
                    .ok (.localGet fvarId, kind) := by
                simp [Fir.Wasm.getLocal, kindFound]
              obtain ⟨index, localFound, kindAt⟩ :=
                localsAligned localCompiled
              have localFound' :
                  findFVar?
                      (sourceFunction.params.toList ++
                        sourceFunction.locals.toList) fvarId = some index := by
                simpa [functionBindings] using localFound
              have targetHeadEq : targetHead = .localGet index := by
                have adaptedEq :
                    (Except.ok (.localGet index) :
                        Except AdapterError Wasm.Instruction) =
                      .ok targetHead := by
                  simpa [instruction, localFound', pure, Except.pure] using
                    headAdapted
                exact (Except.ok.inj adaptedEq).symm
              obtain ⟨physical, physicalFound, physicalRelated⟩ :=
                stateRelated.resolve sourceLookup localFound kindAt
              have semanticEq : semanticArgs = sourceValue :: restValues := by
                rw [List.mapM_cons] at evaluated
                simpa [evalArg, sourceLookup, restEvaluated, Bind.bind,
                  Except.bind, pure, Except.pure] using evaluated.symm
              subst semanticArgs
              cases semanticTyped with
              | cons _headTyped restTyped =>
                  obtain ⟨physicalArgs, ready, lengthEq, argumentsRelated⟩ :=
                    ih restAdapted restEvaluated restTyped
                  subst targetHead
                  subst targetArguments
                  exact ⟨physical :: physicalArgs,
                    .localGet physicalFound ready, by simp [lengthEq],
                    .cons physicalRelated argumentsRelated⟩

/--
Public array-facing corollary: the actual `compileArgs`, adapter, evaluator,
and state relation produce the exact mixed local/erased target prefix and its
physical arity.
-/
theorem constructorArgsReady_of_compileArgs
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {args : Array (LCNF.Arg .impure)}
    {argumentCode : List Fir.Wasm.Instruction}
    {fieldKinds : Array AbiKind}
    {targetArguments : Wasm.Program}
    {semanticArgs : Array Value}
    {sourceRuntime : RuntimeState}
    {sourceEnv : Env}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (compiled :
      Fir.Wasm.compileArgs context args =
        .ok (argumentCode, fieldKinds))
    (adapted :
      instructions sourceModule sourceFunction labels argumentCode =
        .ok targetArguments)
    (evaluated : evalArgs sourceEnv args = .ok semanticArgs)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals
        witness) :
    ∃ physicalArgs,
      ConstructorArgsReady locals targetArguments physicalArgs ∧
        physicalArgs.length = fieldKinds.size ∧
        ConstructorArgumentsRelated witness fieldKinds.toList physicalArgs
          semanticArgs.toList := by
  have characterized := ConstructorArgsCompiled.ofCompileArgs compiled
  unfold evalArgs at evaluated
  rw [Array.mapM_eq_mapM_toList] at evaluated
  cases listEvaluated :
      args.toList.mapM (evalArg sourceEnv) with
  | error fault =>
      rw [listEvaluated] at evaluated
      contradiction
  | ok semanticValues =>
      have semanticEq : semanticArgs = semanticValues.toArray := by
        simpa [listEvaluated] using evaluated.symm
      obtain ⟨physicalArgs, ready, lengthEq, argumentsRelated⟩ :=
        characterized.ready localsAligned adapted listEvaluated stateRelated
      subst semanticArgs
      exact ⟨physicalArgs, ready, by simpa using lengthEq, by simpa using
        argumentsRelated⟩

/-- Array-facing declaration-call corollary. Raw `compileArgs` supplies the
semantic producer ABI row, while `compileDeclarationArguments` supplies the
actual executable prefix.  The common output-kind row is a compiler fact;
canonical `void` lanes are therefore justified without equating their code
with an erased local read. -/
theorem constructorArgsReady_of_compileDeclarationArguments
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {labels : LabelContext}
    {args : Array (LCNF.Arg .impure)}
    {rawArgumentCode declarationArgumentCode : List Fir.Wasm.Instruction}
    {argumentKinds : Array AbiKind} {targetArguments : Wasm.Program}
    {semanticArgs : Array Value}
    {sourceRuntime : RuntimeState} {sourceEnv : Env}
    {initial : Wasm.Store Host} {locals : Wasm.Locals}
    {witness : RefinementWitness}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (rawCompiled :
      Fir.Wasm.compileArgs context args =
        .ok (rawArgumentCode, argumentKinds))
    (declarationCompiled :
      Fir.Wasm.compileDeclarationArguments context target args =
        .ok (declarationArgumentCode, argumentKinds))
    (adapted :
      instructions sourceModule sourceFunction labels declarationArgumentCode =
        .ok targetArguments)
    (evaluated : evalArgs sourceEnv args = .ok semanticArgs)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals
        witness) :
    ∃ physicalArgs,
      ConstructorArgsReady locals targetArguments physicalArgs ∧
        physicalArgs.length = argumentKinds.size ∧
        ConstructorArgumentsRelated witness argumentKinds.toList physicalArgs
          semanticArgs.toList := by
  have rawCharacterized := ConstructorArgsCompiled.ofCompileArgs rawCompiled
  have declarationCharacterized :=
    DeclarationArgsCompiled.ofCompileDeclarationArguments declarationCompiled
  unfold evalArgs at evaluated
  rw [Array.mapM_eq_mapM_toList] at evaluated
  cases listEvaluated : args.toList.mapM (evalArg sourceEnv) with
  | error fault =>
      rw [listEvaluated] at evaluated
      contradiction
  | ok semanticValues =>
      have semanticEq : semanticArgs = semanticValues.toArray := by
        simpa [listEvaluated] using evaluated.symm
      have semanticTyped :
          SemanticValuesAtAbi argumentKinds.toList semanticValues :=
        rawCharacterized.semanticValuesAtAbi localsAligned listEvaluated
          stateRelated
      obtain ⟨physicalArgs, ready, lengthEq, argumentsRelated⟩ :=
        declarationCharacterized.ready localsAligned adapted listEvaluated
          semanticTyped stateRelated
      subst semanticArgs
      exact ⟨physicalArgs, ready, by simpa using lengthEq, by simpa using
        argumentsRelated⟩

/--
Invert adaptation of an arbitrary successfully compiled argument prefix
followed by one runtime call.
-/
theorem instructions_append_call_eq
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {argumentCode : List Fir.Wasm.Instruction}
    {operation : RuntimeOp} {target : Wasm.Program}
    (adapted :
      instructions sourceModule sourceFunction labels
          (argumentCode ++ [.call (.runtime operation)]) = .ok target) :
    ∃ targetArguments callIndex,
      instructions sourceModule sourceFunction labels argumentCode =
          .ok targetArguments ∧
        callIndex? sourceModule (.runtime operation) = some callIndex ∧
        target = targetArguments ++ [.call callIndex] := by
  cases argumentsAdapted :
      instructions sourceModule sourceFunction labels argumentCode with
  | error fault =>
      rw [FirTalos.Correctness.instructions_append, argumentsAdapted]
        at adapted
      contradiction
  | ok targetArguments =>
      rw [FirTalos.Correctness.instructions_append, argumentsAdapted]
        at adapted
      cases callFound :
          callIndex? sourceModule (.runtime operation) with
      | none =>
          have impossible :
              Except.error AdapterError.unknownCallTarget =
                Except.ok target := by
            simpa [instructions, instruction, callFound, Functor.map,
              Except.map, Bind.bind, Except.bind, pure, Except.pure] using
              adapted
          contradiction
      | some callIndex =>
          have adaptedEq :
              (Except.ok (targetArguments ++ [.call callIndex]) :
                Except AdapterError Wasm.Program) =
                Except.ok target := by
            simpa [instructions, instruction, callFound, Functor.map,
              Except.map, Bind.bind, Except.bind, pure, Except.pure] using
              adapted
          exact ⟨targetArguments, callIndex, rfl, rfl,
            (Except.ok.inj adaptedEq).symm⟩

/--
Invert adaptation of a successfully compiled argument prefix followed by one
named declaration call. Unlike the runtime-call corollary above, the recovered
numeric target may denote either an imported external or an internal function;
the resolver/compiler theorem using this lemma determines which case applies.
-/
theorem instructions_append_declaration_call_eq
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {argumentCode : List Fir.Wasm.Instruction}
    {name : Lean.Name} {target : Wasm.Program}
    (adapted :
      instructions sourceModule sourceFunction labels
          (argumentCode ++ [.call (.declaration name)]) = .ok target) :
    ∃ targetArguments callIndex,
      instructions sourceModule sourceFunction labels argumentCode =
          .ok targetArguments ∧
        callIndex? sourceModule (.declaration name) = some callIndex ∧
        target = targetArguments ++ [.call callIndex] := by
  cases argumentsAdapted :
      instructions sourceModule sourceFunction labels argumentCode with
  | error fault =>
      rw [FirTalos.Correctness.instructions_append, argumentsAdapted]
        at adapted
      contradiction
  | ok targetArguments =>
      rw [FirTalos.Correctness.instructions_append, argumentsAdapted]
        at adapted
      cases callFound :
          callIndex? sourceModule (.declaration name) with
      | none =>
          have impossible :
              Except.error AdapterError.unknownCallTarget =
                Except.ok target := by
            simpa [instructions, instruction, callFound, Functor.map,
              Except.map, Bind.bind, Except.bind, pure, Except.pure] using
              adapted
          contradiction
      | some callIndex =>
          have adaptedEq :
              (Except.ok (targetArguments ++ [.call callIndex]) :
                Except AdapterError Wasm.Program) =
                Except.ok target := by
            simpa [instructions, instruction, callFound, Functor.map,
              Except.map, Bind.bind, Except.bind, pure, Except.pure] using
              adapted
          exact ⟨targetArguments, callIndex, rfl, rfl,
            (Except.ok.inj adaptedEq).symm⟩

/--
Invert adaptation of a symbolic local-get prefix followed by one runtime call.

This is the static converse of `instructions_localGets` needed by compiler
correctness: successful adaptation determines the numeric source-local slots
and runtime import slot used by the emitted target prefix.
-/
theorem instructions_localGets_call_eq
    {sourceModule : Fir.Wasm.Module} {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {fvarIds : List FVarId}
    {operation : RuntimeOp} {target : Wasm.Program}
    (adapted :
      instructions sourceModule sourceFunction labels
          (fvarIds.map Fir.Wasm.Instruction.localGet ++
            [.call (.runtime operation)]) = .ok target) :
    ∃ indices callIndex,
      List.Forall₂
          (fun fvarId index =>
            findFVar? (functionBindings sourceFunction) fvarId = some index)
          fvarIds indices ∧
        callIndex? sourceModule (.runtime operation) = some callIndex ∧
        target =
          indices.map Wasm.Instruction.localGet ++ [.call callIndex] := by
  induction fvarIds generalizing target with
  | nil =>
      obtain ⟨targetHead, targetRest, headAdapted, restAdapted, targetEq⟩ :=
        instructions_cons_eq_ok adapted
      have targetRestEq : targetRest = [] := by
        simpa [instructions, pure, Except.pure, Bind.bind, Except.bind] using
          restAdapted.symm
      cases callFound : callIndex? sourceModule (.runtime operation) with
      | none =>
          have impossible :
              Except.error AdapterError.unknownCallTarget =
                Except.ok targetHead := by
            simpa [instruction, callFound, pure, Except.pure, Bind.bind,
              Except.bind] using headAdapted
          cases impossible
      | some callIndex =>
          have targetHeadEq : targetHead = .call callIndex := by
            simpa [instruction, callFound, pure, Except.pure, Bind.bind,
              Except.bind] using headAdapted.symm
          exact ⟨[], callIndex, .nil, rfl, by
            simp [targetEq, targetHeadEq, targetRestEq]⟩
  | cons fvarId rest ih =>
      obtain ⟨targetHead, targetRest, headAdapted, restAdapted, targetEq⟩ :=
        instructions_cons_eq_ok adapted
      cases localFound :
          findFVar? (functionBindings sourceFunction) fvarId with
      | none =>
          have localFound' :
              findFVar?
                  (sourceFunction.params.toList ++
                    sourceFunction.locals.toList)
                  fvarId = none := by
            simpa [functionBindings] using localFound
          have impossible :
              Except.error (AdapterError.unknownLocal fvarId) =
                Except.ok targetHead := by
            simpa [instruction, localFound', pure,
              Except.pure, Bind.bind, Except.bind] using headAdapted
          cases impossible
      | some index =>
          have localFound' :
              findFVar?
                  (sourceFunction.params.toList ++
                    sourceFunction.locals.toList)
                  fvarId = some index := by
            simpa [functionBindings] using localFound
          have targetHeadEq : targetHead = .localGet index := by
            simpa [instruction, localFound', pure,
              Except.pure, Bind.bind, Except.bind] using headAdapted.symm
          obtain ⟨indices, callIndex, found, callFound, restEq⟩ :=
            ih restAdapted
          exact ⟨index :: indices, callIndex, .cons localFound found,
            callFound, by simp [targetEq, targetHeadEq, restEq]⟩

/--
Production compiler/adaptor inversion for an ordinary reference-count
increment.

Given the source-local compiler equation, successful whole-node adaptation
determines the numeric object slot, runtime-import slot, exact generated unary
call prefix, and independently adapted continuation.
-/
theorem CodeAdapted.inc_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId : FVarId}
    {amount : Nat}
    {check : Bool}
    {objectKind : AbiKind}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (objectCompiled :
      Fir.Wasm.getLocal context objectId =
        .ok (.localGet objectId, objectKind))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.inc objectId amount check false continuation) target) :
    ∃ objectIndex callIndex targetRest,
      findFVar? (functionBindings sourceFunction) objectId =
          some objectIndex ∧
        (functionBindings sourceFunction)[objectIndex]?.map Prod.snd =
          some objectKind ∧
        callIndex? sourceModule (.runtime (.inc amount check)) =
          some callIndex ∧
        CodeAdapted context sourceModule sourceFunction labels continuation
          targetRest ∧
        target =
          [.localGet objectIndex, .call callIndex] ++ targetRest := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases restResult :
      Fir.Wasm.compileCodeCore context continuation with
  | none =>
      rw [restResult] at core
      change none = some (Except.ok symbolic) at core
      cases core
  | some result =>
      cases result with
      | error error =>
          rw [restResult] at core
          change
            some (Except.error error) = some (Except.ok symbolic) at core
          have impossible :
              Except.error error = Except.ok symbolic :=
            Option.some.inj core
          cases impossible
      | ok restCode =>
          rw [restResult, objectCompiled] at core
          change
            some (Except.ok
              ([.localGet objectId,
                .call (.runtime (.inc amount check))] ++ restCode)) =
              some (Except.ok symbolic) at core
          injection core with symbolicEq
          injection symbolicEq with symbolicEq
          subst symbolic
          have restCompiled :
              Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restResult
          cases prefixAdapted :
              instructions sourceModule sourceFunction labels
                [.localGet objectId,
                  .call (.runtime (.inc amount check))] with
          | error error =>
              rw [FirTalos.Correctness.instructions_append, prefixAdapted]
                at targetCompiled
              contradiction
          | ok targetPrefix =>
              cases restAdapted :
                  instructions sourceModule sourceFunction labels restCode with
              | error error =>
                  rw [FirTalos.Correctness.instructions_append, prefixAdapted,
                    restAdapted] at targetCompiled
                  contradiction
              | ok targetRest =>
                  have targetEq : targetPrefix ++ targetRest = target := by
                    rw [FirTalos.Correctness.instructions_append,
                      prefixAdapted, restAdapted] at targetCompiled
                    exact Except.ok.inj targetCompiled
                  obtain ⟨indices, callIndex, found, callFound, prefixEq⟩ :=
                    instructions_localGets_call_eq
                      (fvarIds := [objectId])
                      (operation := .inc amount check) prefixAdapted
                  cases found with
                  | cons objectFound noMore =>
                      cases noMore
                      obtain ⟨alignedIndex, alignedFound, kindAt⟩ :=
                        localsAligned objectCompiled
                      rw [objectFound] at alignedFound
                      injection alignedFound with indexEq
                      subst alignedIndex
                      refine ⟨_, callIndex, targetRest, objectFound, kindAt,
                        callFound, ⟨restCode, restCompiled, restAdapted⟩, ?_⟩
                      rw [prefixEq] at targetEq
                      exact targetEq.symm

/--
Production compiler/adaptor inversion for an ordinary recursive decrement.

As for increments, the only input compiler fact is the source local's ABI
kind. Successful whole-node adaptation determines both numeric indices, the
exact generated unary decrement call, and the independently adapted
continuation.
-/
theorem CodeAdapted.dec_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId : FVarId}
    {amount : Nat}
    {check : Bool}
    {objectFields? : Option Nat}
    {objectKind : AbiKind}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (objectCompiled :
      Fir.Wasm.getLocal context objectId =
        .ok (.localGet objectId, objectKind))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.dec objectId amount check false objectFields? continuation) target) :
    ∃ objectIndex callIndex targetRest,
      findFVar? (functionBindings sourceFunction) objectId =
          some objectIndex ∧
        (functionBindings sourceFunction)[objectIndex]?.map Prod.snd =
          some objectKind ∧
        callIndex? sourceModule
            (.runtime (.dec amount check objectFields?)) =
          some callIndex ∧
        CodeAdapted context sourceModule sourceFunction labels continuation
          targetRest ∧
        target =
          [.localGet objectIndex, .call callIndex] ++ targetRest := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases restResult :
      Fir.Wasm.compileCodeCore context continuation with
  | none =>
      rw [restResult] at core
      change none = some (Except.ok symbolic) at core
      cases core
  | some result =>
      cases result with
      | error error =>
          rw [restResult] at core
          change
            some (Except.error error) = some (Except.ok symbolic) at core
          have impossible :
              Except.error error = Except.ok symbolic :=
            Option.some.inj core
          cases impossible
      | ok restCode =>
          rw [restResult, objectCompiled] at core
          change
            some (Except.ok
              ([.localGet objectId,
                .call (.runtime
                  (.dec amount check objectFields?))] ++ restCode)) =
              some (Except.ok symbolic) at core
          injection core with symbolicEq
          injection symbolicEq with symbolicEq
          subst symbolic
          have restCompiled :
              Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restResult
          cases prefixAdapted :
              instructions sourceModule sourceFunction labels
                [.localGet objectId,
                  .call (.runtime (.dec amount check objectFields?))] with
          | error error =>
              rw [FirTalos.Correctness.instructions_append, prefixAdapted]
                at targetCompiled
              contradiction
          | ok targetPrefix =>
              cases restAdapted :
                  instructions sourceModule sourceFunction labels restCode with
              | error error =>
                  rw [FirTalos.Correctness.instructions_append, prefixAdapted,
                    restAdapted] at targetCompiled
                  contradiction
              | ok targetRest =>
                  have targetEq : targetPrefix ++ targetRest = target := by
                    rw [FirTalos.Correctness.instructions_append,
                      prefixAdapted, restAdapted] at targetCompiled
                    exact Except.ok.inj targetCompiled
                  obtain ⟨indices, callIndex, found, callFound, prefixEq⟩ :=
                    instructions_localGets_call_eq
                      (fvarIds := [objectId])
                      (operation := .dec amount check objectFields?)
                      prefixAdapted
                  cases found with
                  | cons objectFound noMore =>
                      cases noMore
                      obtain ⟨alignedIndex, alignedFound, kindAt⟩ :=
                        localsAligned objectCompiled
                      rw [objectFound] at alignedFound
                      injection alignedFound with indexEq
                      subst alignedIndex
                      refine ⟨_, callIndex, targetRest, objectFound, kindAt,
                        callFound, ⟨restCode, restCompiled, restAdapted⟩, ?_⟩
                      rw [prefixEq] at targetEq
                      exact targetEq.symm

/--
Production compiler/adaptor inversion for explicit deletion.

The source-local compiler equation and successful whole-node adaptation
determine the numeric object/import slots, the exact generated unary delete
prefix, and the independently adapted continuation.
-/
theorem CodeAdapted.del_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId : FVarId}
    {objectKind : AbiKind}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (objectCompiled :
      Fir.Wasm.getLocal context objectId =
        .ok (.localGet objectId, objectKind))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.del objectId continuation) target) :
    ∃ objectIndex callIndex targetRest,
      findFVar? (functionBindings sourceFunction) objectId =
          some objectIndex ∧
        (functionBindings sourceFunction)[objectIndex]?.map Prod.snd =
          some objectKind ∧
        callIndex? sourceModule (.runtime .delete) = some callIndex ∧
        CodeAdapted context sourceModule sourceFunction labels continuation
          targetRest ∧
        target =
          [.localGet objectIndex, .call callIndex] ++ targetRest := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases restResult :
      Fir.Wasm.compileCodeCore context continuation with
  | none =>
      rw [objectCompiled, restResult] at core
      change none = some (Except.ok symbolic) at core
      cases core
  | some result =>
      cases result with
      | error error =>
          rw [objectCompiled, restResult] at core
          change
            some (Except.error error) = some (Except.ok symbolic) at core
          have impossible :
              Except.error error = Except.ok symbolic :=
            Option.some.inj core
          cases impossible
      | ok restCode =>
          rw [restResult, objectCompiled] at core
          change
            some (Except.ok
              ([.localGet objectId,
                .call (.runtime .delete)] ++ restCode)) =
              some (Except.ok symbolic) at core
          injection core with symbolicEq
          injection symbolicEq with symbolicEq
          subst symbolic
          have restCompiled :
              Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restResult
          cases prefixAdapted :
              instructions sourceModule sourceFunction labels
                [.localGet objectId, .call (.runtime .delete)] with
          | error error =>
              rw [FirTalos.Correctness.instructions_append, prefixAdapted]
                at targetCompiled
              contradiction
          | ok targetPrefix =>
              cases restAdapted :
                  instructions sourceModule sourceFunction labels restCode with
              | error error =>
                  rw [FirTalos.Correctness.instructions_append, prefixAdapted,
                    restAdapted] at targetCompiled
                  contradiction
              | ok targetRest =>
                  have targetEq : targetPrefix ++ targetRest = target := by
                    rw [FirTalos.Correctness.instructions_append,
                      prefixAdapted, restAdapted] at targetCompiled
                    exact Except.ok.inj targetCompiled
                  obtain ⟨indices, callIndex, found, callFound, prefixEq⟩ :=
                    instructions_localGets_call_eq
                      (fvarIds := [objectId])
                      (operation := .delete) prefixAdapted
                  cases found with
                  | cons objectFound noMore =>
                      cases noMore
                      obtain ⟨alignedIndex, alignedFound, kindAt⟩ :=
                        localsAligned objectCompiled
                      rw [objectFound] at alignedFound
                      injection alignedFound with indexEq
                      subst alignedIndex
                      refine ⟨_, callIndex, targetRest, objectFound, kindAt,
                        callFound, ⟨restCode, restCompiled, restAdapted⟩, ?_⟩
                      rw [prefixEq] at targetEq
                      exact targetEq.symm

/--
Production compiler/adaptor inversion for constructor-tag mutation.

The source compiler accepts only an object local for this operation. Successful
whole-node adaptation determines the numeric object/import slots, the exact
generated unary tag-setter prefix, and the independently adapted continuation.
-/
theorem CodeAdapted.setTag_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId : FVarId}
    {tag : Nat}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (objectCompiled :
      Fir.Wasm.getLocal context objectId =
        .ok (.localGet objectId, .object))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.setTag objectId tag continuation) target) :
    ∃ objectIndex callIndex targetRest,
      findFVar? (functionBindings sourceFunction) objectId =
          some objectIndex ∧
        (functionBindings sourceFunction)[objectIndex]?.map Prod.snd =
          some .object ∧
        callIndex? sourceModule (.runtime (.setTag tag)) = some callIndex ∧
        CodeAdapted context sourceModule sourceFunction labels continuation
          targetRest ∧
        target =
          [.localGet objectIndex, .call callIndex] ++ targetRest := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases restResult :
      Fir.Wasm.compileCodeCore context continuation with
  | none =>
      rw [objectCompiled, restResult] at core
      change none = some (Except.ok symbolic) at core
      cases core
  | some result =>
      cases result with
      | error error =>
          rw [objectCompiled, restResult] at core
          change
            some (Except.error error) = some (Except.ok symbolic) at core
          have impossible :
              Except.error error = Except.ok symbolic :=
            Option.some.inj core
          cases impossible
      | ok restCode =>
          rw [restResult, objectCompiled] at core
          change
            some (Except.ok
              ([.localGet objectId,
                .call (.runtime (.setTag tag))] ++ restCode)) =
              some (Except.ok symbolic) at core
          injection core with symbolicEq
          injection symbolicEq with symbolicEq
          subst symbolic
          have restCompiled :
              Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restResult
          cases prefixAdapted :
              instructions sourceModule sourceFunction labels
                [.localGet objectId, .call (.runtime (.setTag tag))] with
          | error error =>
              rw [FirTalos.Correctness.instructions_append, prefixAdapted]
                at targetCompiled
              contradiction
          | ok targetPrefix =>
              cases restAdapted :
                  instructions sourceModule sourceFunction labels restCode with
              | error error =>
                  rw [FirTalos.Correctness.instructions_append, prefixAdapted,
                    restAdapted] at targetCompiled
                  contradiction
              | ok targetRest =>
                  have targetEq : targetPrefix ++ targetRest = target := by
                    rw [FirTalos.Correctness.instructions_append,
                      prefixAdapted, restAdapted] at targetCompiled
                    exact Except.ok.inj targetCompiled
                  obtain ⟨indices, callIndex, found, callFound, prefixEq⟩ :=
                    instructions_localGets_call_eq
                      (fvarIds := [objectId])
                      (operation := .setTag tag) prefixAdapted
                  cases found with
                  | cons objectFound noMore =>
                      cases noMore
                      obtain ⟨alignedIndex, alignedFound, kindAt⟩ :=
                        localsAligned objectCompiled
                      rw [objectFound] at alignedFound
                      injection alignedFound with indexEq
                      subst alignedIndex
                      refine ⟨_, callIndex, targetRest, objectFound, kindAt,
                        callFound, ⟨restCode, restCompiled, restAdapted⟩, ?_⟩
                      rw [prefixEq] at targetEq
                      exact targetEq.symm

/-- A successful object-local compiler equation also supplies the canonical
single-instruction compilation of that local as an LCNF argument. -/
theorem compileArg_fvar_of_getLocal
    {context : Fir.Wasm.Context} {fieldId : FVarId} {fieldKind : AbiKind}
    (compiled :
      Fir.Wasm.getLocal context fieldId =
        .ok (.localGet fieldId, fieldKind)) :
    Fir.Wasm.compileArg context (.fvar fieldId) =
      .ok ([.localGet fieldId], fieldKind) := by
  cases found : Fir.Wasm.findLocalKind? context.localKinds fieldId with
  | none =>
      simp [Fir.Wasm.getLocal, found] at compiled
  | some kind =>
      simp [Fir.Wasm.getLocal, found] at compiled
      subst kind
      simp [Fir.Wasm.compileArg, found]

/--
Production compiler/adaptor inversion for FVar object-field mutation.

The two source-local compiler equations and successful whole-node adaptation
determine both numeric local slots, the object-set import, the exact generated
binary prefix, and the independently adapted continuation.
-/
theorem CodeAdapted.objectSetFVar_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId fieldId : FVarId}
    {index : Nat}
    {fieldKind : AbiKind}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (objectCompiled :
      Fir.Wasm.getLocal context objectId =
        .ok (.localGet objectId, .object))
    (fieldCompiled :
      Fir.Wasm.getLocal context fieldId =
        .ok (.localGet fieldId, fieldKind))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.oset objectId index (.fvar fieldId) continuation) target) :
    ∃ objectIndex fieldIndex callIndex targetRest,
      findFVar? (functionBindings sourceFunction) objectId =
          some objectIndex ∧
        (functionBindings sourceFunction)[objectIndex]?.map Prod.snd =
          some .object ∧
        findFVar? (functionBindings sourceFunction) fieldId =
          some fieldIndex ∧
        (functionBindings sourceFunction)[fieldIndex]?.map Prod.snd =
          some fieldKind ∧
        callIndex? sourceModule (.runtime (.objectSet index fieldKind)) =
          some callIndex ∧
        CodeAdapted context sourceModule sourceFunction labels continuation
          targetRest ∧
        target =
          [.localGet objectIndex, .localGet fieldIndex, .call callIndex] ++
            targetRest := by
  have fieldArgCompiled :=
    compileArg_fvar_of_getLocal fieldCompiled
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases restResult :
      Fir.Wasm.compileCodeCore context continuation with
  | none =>
      rw [objectCompiled, fieldArgCompiled, restResult] at core
      change none = some (Except.ok symbolic) at core
      cases core
  | some result =>
      cases result with
      | error error =>
          rw [objectCompiled, fieldArgCompiled, restResult] at core
          change
            some (Except.error error) = some (Except.ok symbolic) at core
          have impossible :
              Except.error error = Except.ok symbolic :=
            Option.some.inj core
          cases impossible
      | ok restCode =>
          rw [objectCompiled, fieldArgCompiled, restResult] at core
          change
            some (Except.ok
              ([.localGet objectId, .localGet fieldId,
                .call (.runtime (.objectSet index fieldKind))] ++ restCode)) =
              some (Except.ok symbolic) at core
          injection core with symbolicEq
          injection symbolicEq with symbolicEq
          subst symbolic
          have restCompiled :
              Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restResult
          cases prefixAdapted :
              instructions sourceModule sourceFunction labels
                [.localGet objectId, .localGet fieldId,
                  .call (.runtime (.objectSet index fieldKind))] with
          | error error =>
              rw [FirTalos.Correctness.instructions_append, prefixAdapted]
                at targetCompiled
              contradiction
          | ok targetPrefix =>
              cases restAdapted :
                  instructions sourceModule sourceFunction labels restCode with
              | error error =>
                  rw [FirTalos.Correctness.instructions_append, prefixAdapted,
                    restAdapted] at targetCompiled
                  contradiction
              | ok targetRest =>
                  have targetEq : targetPrefix ++ targetRest = target := by
                    rw [FirTalos.Correctness.instructions_append,
                      prefixAdapted, restAdapted] at targetCompiled
                    exact Except.ok.inj targetCompiled
                  obtain ⟨indices, callIndex, found, callFound, prefixEq⟩ :=
                    instructions_localGets_call_eq
                      (fvarIds := [objectId, fieldId])
                      (operation := .objectSet index fieldKind) prefixAdapted
                  cases found with
                  | cons objectFound found =>
                      cases found with
                      | cons fieldFound noMore =>
                          cases noMore
                          obtain ⟨alignedObjectIndex, alignedObjectFound,
                              objectKindAt⟩ :=
                            localsAligned objectCompiled
                          rw [objectFound] at alignedObjectFound
                          injection alignedObjectFound with objectIndexEq
                          subst alignedObjectIndex
                          obtain ⟨alignedFieldIndex, alignedFieldFound,
                              fieldKindAt⟩ :=
                            localsAligned fieldCompiled
                          rw [fieldFound] at alignedFieldFound
                          injection alignedFieldFound with fieldIndexEq
                          subst alignedFieldIndex
                          refine ⟨_, _, callIndex, targetRest, objectFound,
                            objectKindAt, fieldFound, fieldKindAt, callFound,
                            ⟨restCode, restCompiled, restAdapted⟩, ?_⟩
                          rw [prefixEq] at targetEq
                          exact targetEq.symm

/--
Invert the exact adapter prefix emitted for an erased object-field write.

The erased argument has no source local: compilation emits the canonical
wasm32 zero between the object local and the runtime call. Successful
adaptation therefore determines only the object-local and import indices.
-/
theorem instructions_localGet_erased_call_eq
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId : FVarId}
    {operation : RuntimeOp}
    {target : Wasm.Program}
    (adapted :
      instructions sourceModule sourceFunction labels
          [.localGet objectId, .i32Const .erased 0,
            .call (.runtime operation)] = .ok target) :
    ∃ objectIndex callIndex,
      findFVar? (functionBindings sourceFunction) objectId =
          some objectIndex ∧
        callIndex? sourceModule (.runtime operation) = some callIndex ∧
        target =
          [.localGet objectIndex, .const 0, .call callIndex] := by
  obtain ⟨targetObject, afterObject, objectAdapted, afterObjectAdapted,
      targetEq⟩ :=
    instructions_cons_eq_ok adapted
  cases objectFound :
      findFVar? (functionBindings sourceFunction) objectId with
  | none =>
      have objectFound' :
          findFVar?
              (sourceFunction.params.toList ++
                sourceFunction.locals.toList)
              objectId = none := by
        simpa [functionBindings] using objectFound
      have impossible :
          Except.error (AdapterError.unknownLocal objectId) =
            Except.ok targetObject := by
        simpa [instruction, objectFound', pure, Except.pure,
          Bind.bind, Except.bind] using objectAdapted
      cases impossible
  | some objectIndex =>
      have objectFound' :
          findFVar?
              (sourceFunction.params.toList ++
                sourceFunction.locals.toList)
              objectId = some objectIndex := by
        simpa [functionBindings] using objectFound
      have objectTargetEq : targetObject = .localGet objectIndex := by
        simpa [instruction, objectFound', pure, Except.pure,
          Bind.bind, Except.bind] using objectAdapted.symm
      obtain ⟨targetZero, afterZero, zeroAdapted, afterZeroAdapted,
          afterObjectEq⟩ :=
        instructions_cons_eq_ok afterObjectAdapted
      have zeroTargetEq : targetZero = .const 0 := by
        simpa [instruction, pure, Except.pure, Bind.bind, Except.bind] using
          zeroAdapted.symm
      obtain ⟨targetCall, afterCall, callAdapted, afterCallAdapted,
          afterZeroEq⟩ :=
        instructions_cons_eq_ok afterZeroAdapted
      have afterCallEq : afterCall = [] := by
        simpa [instructions, pure, Except.pure, Bind.bind, Except.bind] using
          afterCallAdapted.symm
      cases callFound :
          callIndex? sourceModule (.runtime operation) with
      | none =>
          have impossible :
              Except.error AdapterError.unknownCallTarget =
                Except.ok targetCall := by
            simpa [instruction, callFound, pure, Except.pure, Bind.bind,
              Except.bind] using callAdapted
          cases impossible
      | some callIndex =>
          have callTargetEq : targetCall = .call callIndex := by
            simpa [instruction, callFound, pure, Except.pure, Bind.bind,
              Except.bind] using callAdapted.symm
          exact ⟨objectIndex, callIndex, rfl, rfl, by
            simp [targetEq, afterObjectEq, afterZeroEq, afterCallEq,
              objectTargetEq, zeroTargetEq, callTargetEq]⟩

/--
Production compiler/adaptor inversion for erased object-field mutation.

Successful whole-node adaptation recovers the object-local slot, the erased
object-set import, the canonical zero prefix, and the independently adapted
continuation.
-/
theorem CodeAdapted.objectSetErased_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId : FVarId}
    {index : Nat}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (objectCompiled :
      Fir.Wasm.getLocal context objectId =
        .ok (.localGet objectId, .object))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.oset objectId index .erased continuation) target) :
    ∃ objectIndex callIndex targetRest,
      findFVar? (functionBindings sourceFunction) objectId =
          some objectIndex ∧
        (functionBindings sourceFunction)[objectIndex]?.map Prod.snd =
          some .object ∧
        callIndex? sourceModule (.runtime (.objectSet index .erased)) =
          some callIndex ∧
        CodeAdapted context sourceModule sourceFunction labels continuation
          targetRest ∧
        target =
          [.localGet objectIndex, .const 0, .call callIndex] ++ targetRest := by
  have fieldArgCompiled :
      Fir.Wasm.compileArg context (.erased : LCNF.Arg .impure) =
        .ok ([.i32Const .erased 0], .erased) := by
    rfl
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases restResult :
      Fir.Wasm.compileCodeCore context continuation with
  | none =>
      rw [objectCompiled, fieldArgCompiled, restResult] at core
      change none = some (Except.ok symbolic) at core
      cases core
  | some result =>
      cases result with
      | error error =>
          rw [objectCompiled, fieldArgCompiled, restResult] at core
          change
            some (Except.error error) = some (Except.ok symbolic) at core
          have impossible :
              Except.error error = Except.ok symbolic :=
            Option.some.inj core
          cases impossible
      | ok restCode =>
          rw [objectCompiled, fieldArgCompiled, restResult] at core
          change
            some (Except.ok
              ([.localGet objectId, .i32Const .erased 0,
                .call (.runtime (.objectSet index .erased))] ++ restCode)) =
              some (Except.ok symbolic) at core
          injection core with symbolicEq
          injection symbolicEq with symbolicEq
          subst symbolic
          have restCompiled :
              Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restResult
          cases prefixAdapted :
              instructions sourceModule sourceFunction labels
                [.localGet objectId, .i32Const .erased 0,
                  .call (.runtime (.objectSet index .erased))] with
          | error error =>
              rw [FirTalos.Correctness.instructions_append, prefixAdapted]
                at targetCompiled
              contradiction
          | ok targetPrefix =>
              cases restAdapted :
                  instructions sourceModule sourceFunction labels restCode with
              | error error =>
                  rw [FirTalos.Correctness.instructions_append, prefixAdapted,
                    restAdapted] at targetCompiled
                  contradiction
              | ok targetRest =>
                  have targetEq : targetPrefix ++ targetRest = target := by
                    rw [FirTalos.Correctness.instructions_append,
                      prefixAdapted, restAdapted] at targetCompiled
                    exact Except.ok.inj targetCompiled
                  obtain ⟨objectIndex, callIndex, objectFound, callFound,
                      prefixEq⟩ :=
                    instructions_localGet_erased_call_eq prefixAdapted
                  obtain ⟨alignedObjectIndex, alignedObjectFound,
                      objectKindAt⟩ :=
                    localsAligned objectCompiled
                  rw [objectFound] at alignedObjectFound
                  injection alignedObjectFound with objectIndexEq
                  subst alignedObjectIndex
                  refine ⟨objectIndex, callIndex, targetRest, objectFound,
                    objectKindAt, callFound,
                    ⟨restCode, restCompiled, restAdapted⟩, ?_⟩
                  rw [prefixEq] at targetEq
                  exact targetEq.symm

/--
Production compiler/adaptor inversion for `USize` field mutation.

The two source-local compiler equations and successful whole-node adaptation
determine both numeric local slots, the `USize`-set import, the exact generated
binary prefix, and the independently adapted continuation.
-/
theorem CodeAdapted.usizeSet_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId fieldId : FVarId}
    {index : Nat}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (objectCompiled :
      Fir.Wasm.getLocal context objectId =
        .ok (.localGet objectId, .object))
    (fieldCompiled :
      Fir.Wasm.getLocal context fieldId =
        .ok (.localGet fieldId, .usize))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.uset objectId index fieldId continuation) target) :
    ∃ objectIndex fieldIndex callIndex targetRest,
      findFVar? (functionBindings sourceFunction) objectId =
          some objectIndex ∧
        (functionBindings sourceFunction)[objectIndex]?.map Prod.snd =
          some .object ∧
        findFVar? (functionBindings sourceFunction) fieldId =
          some fieldIndex ∧
        (functionBindings sourceFunction)[fieldIndex]?.map Prod.snd =
          some .usize ∧
        callIndex? sourceModule (.runtime (.usizeSet index)) =
          some callIndex ∧
        CodeAdapted context sourceModule sourceFunction labels continuation
          targetRest ∧
        target =
          [.localGet objectIndex, .localGet fieldIndex, .call callIndex] ++
            targetRest := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases restResult :
      Fir.Wasm.compileCodeCore context continuation with
  | none =>
      rw [objectCompiled, fieldCompiled, restResult] at core
      change none = some (Except.ok symbolic) at core
      cases core
  | some result =>
      cases result with
      | error error =>
          rw [objectCompiled, fieldCompiled, restResult] at core
          change
            some (Except.error error) = some (Except.ok symbolic) at core
          have impossible :
              Except.error error = Except.ok symbolic :=
            Option.some.inj core
          cases impossible
      | ok restCode =>
          rw [objectCompiled, fieldCompiled, restResult] at core
          change
            some (Except.ok
              ([.localGet objectId, .localGet fieldId,
                .call (.runtime (.usizeSet index))] ++ restCode)) =
              some (Except.ok symbolic) at core
          injection core with symbolicEq
          injection symbolicEq with symbolicEq
          subst symbolic
          have restCompiled :
              Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restResult
          cases prefixAdapted :
              instructions sourceModule sourceFunction labels
                [.localGet objectId, .localGet fieldId,
                  .call (.runtime (.usizeSet index))] with
          | error error =>
              rw [FirTalos.Correctness.instructions_append, prefixAdapted]
                at targetCompiled
              contradiction
          | ok targetPrefix =>
              cases restAdapted :
                  instructions sourceModule sourceFunction labels restCode with
              | error error =>
                  rw [FirTalos.Correctness.instructions_append, prefixAdapted,
                    restAdapted] at targetCompiled
                  contradiction
              | ok targetRest =>
                  have targetEq : targetPrefix ++ targetRest = target := by
                    rw [FirTalos.Correctness.instructions_append,
                      prefixAdapted, restAdapted] at targetCompiled
                    exact Except.ok.inj targetCompiled
                  obtain ⟨indices, callIndex, found, callFound, prefixEq⟩ :=
                    instructions_localGets_call_eq
                      (fvarIds := [objectId, fieldId])
                      (operation := .usizeSet index) prefixAdapted
                  cases found with
                  | cons objectFound found =>
                      cases found with
                      | cons fieldFound noMore =>
                          cases noMore
                          obtain ⟨alignedObjectIndex, alignedObjectFound,
                              objectKindAt⟩ :=
                            localsAligned objectCompiled
                          rw [objectFound] at alignedObjectFound
                          injection alignedObjectFound with objectIndexEq
                          subst alignedObjectIndex
                          obtain ⟨alignedFieldIndex, alignedFieldFound,
                              fieldKindAt⟩ :=
                            localsAligned fieldCompiled
                          rw [fieldFound] at alignedFieldFound
                          injection alignedFieldFound with fieldIndexEq
                          subst alignedFieldIndex
                          refine ⟨_, _, callIndex, targetRest, objectFound,
                            objectKindAt, fieldFound, fieldKindAt, callFound,
                            ⟨restCode, restCompiled, restAdapted⟩, ?_⟩
                          rw [prefixEq] at targetEq
                          exact targetEq.symm

/--
Production compiler/adaptor inversion for packed-scalar field mutation.

The two source-local compiler equations and successful whole-node adaptation
determine both numeric local slots, the kind-indexed scalar-set import, the
exact generated binary prefix, and the independently adapted continuation.
-/
theorem CodeAdapted.scalarSet_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {objectId fieldId : FVarId}
    {slotIndex byteOffset : Nat}
    {type : Lean.Expr}
    {fieldKind : AbiKind}
    {continuation : LCNF.Code .impure}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (objectCompiled :
      Fir.Wasm.getLocal context objectId =
        .ok (.localGet objectId, .object))
    (fieldCompiled :
      Fir.Wasm.getLocal context fieldId =
        .ok (.localGet fieldId, fieldKind))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.sset objectId slotIndex byteOffset fieldId type continuation) target) :
    ∃ objectIndex fieldIndex callIndex targetRest,
      findFVar? (functionBindings sourceFunction) objectId =
          some objectIndex ∧
        (functionBindings sourceFunction)[objectIndex]?.map Prod.snd =
          some .object ∧
        findFVar? (functionBindings sourceFunction) fieldId =
          some fieldIndex ∧
        (functionBindings sourceFunction)[fieldIndex]?.map Prod.snd =
          some fieldKind ∧
        callIndex? sourceModule
            (.runtime (.scalarSet slotIndex byteOffset fieldKind)) =
          some callIndex ∧
        CodeAdapted context sourceModule sourceFunction labels continuation
          targetRest ∧
        target =
          [.localGet objectIndex, .localGet fieldIndex, .call callIndex] ++
            targetRest := by
  rcases adapted with ⟨symbolic, compiled, targetCompiled⟩
  have core := Fir.Wasm.finishCompileResult_eq_ok_iff.mp compiled
  rw [Fir.Wasm.compileCodeCore.eq_def] at core
  simp only at core
  cases restResult :
      Fir.Wasm.compileCodeCore context continuation with
  | none =>
      rw [objectCompiled, fieldCompiled, restResult] at core
      change none = some (Except.ok symbolic) at core
      cases core
  | some result =>
      cases result with
      | error error =>
          rw [objectCompiled, fieldCompiled, restResult] at core
          change
            some (Except.error error) = some (Except.ok symbolic) at core
          have impossible :
              Except.error error = Except.ok symbolic :=
            Option.some.inj core
          cases impossible
      | ok restCode =>
          rw [objectCompiled, fieldCompiled, restResult] at core
          change
            some (Except.ok
              ([.localGet objectId, .localGet fieldId,
                .call (.runtime
                  (.scalarSet slotIndex byteOffset fieldKind))] ++ restCode)) =
              some (Except.ok symbolic) at core
          injection core with symbolicEq
          injection symbolicEq with symbolicEq
          subst symbolic
          have restCompiled :
              Fir.Wasm.compileCode context continuation = .ok restCode :=
            Fir.Wasm.finishCompileResult_eq_ok_iff.mpr restResult
          cases prefixAdapted :
              instructions sourceModule sourceFunction labels
                [.localGet objectId, .localGet fieldId,
                  .call (.runtime
                    (.scalarSet slotIndex byteOffset fieldKind))] with
          | error error =>
              rw [FirTalos.Correctness.instructions_append, prefixAdapted]
                at targetCompiled
              contradiction
          | ok targetPrefix =>
              cases restAdapted :
                  instructions sourceModule sourceFunction labels restCode with
              | error error =>
                  rw [FirTalos.Correctness.instructions_append, prefixAdapted,
                    restAdapted] at targetCompiled
                  contradiction
              | ok targetRest =>
                  have targetEq : targetPrefix ++ targetRest = target := by
                    rw [FirTalos.Correctness.instructions_append,
                      prefixAdapted, restAdapted] at targetCompiled
                    exact Except.ok.inj targetCompiled
                  obtain ⟨indices, callIndex, found, callFound, prefixEq⟩ :=
                    instructions_localGets_call_eq
                      (fvarIds := [objectId, fieldId])
                      (operation := .scalarSet slotIndex byteOffset fieldKind)
                      prefixAdapted
                  cases found with
                  | cons objectFound found =>
                      cases found with
                      | cons fieldFound noMore =>
                          cases noMore
                          obtain ⟨alignedObjectIndex, alignedObjectFound,
                              objectKindAt⟩ :=
                            localsAligned objectCompiled
                          rw [objectFound] at alignedObjectFound
                          injection alignedObjectFound with objectIndexEq
                          subst alignedObjectIndex
                          obtain ⟨alignedFieldIndex, alignedFieldFound,
                              fieldKindAt⟩ :=
                            localsAligned fieldCompiled
                          rw [fieldFound] at alignedFieldFound
                          injection alignedFieldFound with fieldIndexEq
                          subst alignedFieldIndex
                          refine ⟨_, _, callIndex, targetRest, objectFound,
                            objectKindAt, fieldFound, fieldKindAt, callFound,
                            ⟨restCode, restCompiled, restAdapted⟩, ?_⟩
                          rw [prefixEq] at targetEq
                          exact targetEq.symm

/--
Natural-literal specialization of `CodeAdapted.let_eq` with an arbitrary
continuation.

Besides splitting the continuation out of the real compiler output, this
specialization resolves the literal host call and proves that the adapter's
numeric destination has the expected `tobject` kind.
-/
theorem CodeAdapted.naturalLiteralLet_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {decl : LCNF.LetDecl .impure}
    {continuation : LCNF.Code .impure}
    {value : Nat}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (valueEq : decl.value = .lit (.nat value))
    (valueKind : Fir.Wasm.letValueKind decl = .ok .tobject)
    (localCompiled :
      Fir.Wasm.getLocal context decl.fvarId =
        .ok (.localGet decl.fvarId, .tobject))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.let decl continuation) target) :
    ∃ callIndex resultIndex targetRest,
      Fir.Wasm.compileLetValue context decl =
          .ok [.call (.runtime (.literal (.nat value) .tobject))] ∧
        callIndex? sourceModule
            (.runtime (.literal (.nat value) .tobject)) =
          some callIndex ∧
        findFVar? (functionBindings sourceFunction) decl.fvarId =
          some resultIndex ∧
        (functionBindings sourceFunction)[resultIndex]?.map Prod.snd =
          some .tobject ∧
        CodeAdapted context sourceModule sourceFunction labels continuation
          targetRest ∧
        target = .call callIndex :: .localSet resultIndex :: targetRest := by
  have literalCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.call (.runtime (.literal (.nat value) .tobject))] :=
    compileLetValue_naturalLiteral valueEq valueKind
  obtain ⟨valueCode, restCode, targetValue, targetRest, resultIndex,
      valueCompiled, restCompiled, valueAdapted, restAdapted, resultFound,
      targetEq⟩ :=
    CodeAdapted.let_eq adapted
  rw [literalCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨alignedIndex, alignedFound, resultKindAt⟩ :=
    localsAligned localCompiled
  rw [resultFound] at alignedFound
  injection alignedFound with indexEq
  subst alignedIndex
  cases callFound :
      callIndex? sourceModule
        (.runtime (.literal (.nat value) .tobject)) with
  | none =>
      simp [instructions, instruction, callFound] at valueAdapted
  | some callIndex =>
      have targetValueEq : [.call callIndex] = targetValue := by
        simp [instructions, instruction, callFound] at valueAdapted
        exact Except.ok.inj valueAdapted
      subst targetValue
      have continuationAdapted :
          CodeAdapted context sourceModule sourceFunction labels continuation
            targetRest :=
        ⟨restCode, restCompiled, restAdapted⟩
      exact ⟨callIndex, resultIndex, targetRest, literalCompiled, rfl,
        resultFound, resultKindAt, continuationAdapted, by
          simpa using targetEq⟩

/--
Inversion of the real compiler and adapter for a natural-literal binding that
is returned immediately.

The source annotation and local-kind premises describe the supported
`tobject` lane. The numeric import/local indices and the complete target body
are consequences of the executable compiler pipeline.
-/
theorem CodeAdapted.naturalLiteralReturn_eq
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {decl : LCNF.LetDecl .impure}
    {value : Nat}
    {target : Wasm.Program}
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (valueEq : decl.value = .lit (.nat value))
    (valueKind : Fir.Wasm.letValueKind decl = .ok .tobject)
    (localCompiled :
      Fir.Wasm.getLocal context decl.fvarId =
        .ok (.localGet decl.fvarId, .tobject))
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels
        (.let decl (.return decl.fvarId)) target) :
    ∃ callIndex resultIndex,
      Fir.Wasm.compileLetValue context decl =
          .ok [.call (.runtime (.literal (.nat value) .tobject))] ∧
        callIndex? sourceModule
            (.runtime (.literal (.nat value) .tobject)) =
          some callIndex ∧
        findFVar? (functionBindings sourceFunction) decl.fvarId =
          some resultIndex ∧
        (functionBindings sourceFunction)[resultIndex]?.map Prod.snd =
          some .tobject ∧
        target = [
          .call callIndex,
          .localSet resultIndex,
          .localGet resultIndex,
          .ret] := by
  obtain ⟨callIndex, resultIndex, targetRest, valueCompiled, callFound,
      resultFound, resultKindAt, continuationAdapted, targetEq⟩ :=
    CodeAdapted.naturalLiteralLet_eq localsAligned valueEq valueKind
      localCompiled adapted
  obtain ⟨returnKind, returnIndex, returnCompiled, returnFound, _,
      returnEq⟩ :=
    CodeAdapted.return_eq localsAligned continuationAdapted
  rw [localCompiled] at returnCompiled
  injection returnCompiled with kindEq
  injection kindEq with kindEq
  subst returnKind
  rw [resultFound] at returnFound
  injection returnFound with indexEq
  subst returnIndex
  rw [returnEq] at targetEq
  exact ⟨callIndex, resultIndex, valueCompiled, callFound, resultFound,
    resultKindAt, by simpa using targetEq⟩

/--
Certificate-free recursive correctness rule for a natural-literal `let` with
an arbitrary continuation.

The `continued` premise is the semantic induction hypothesis for the
continuation selected by the executable compiler/adaptor equation. It is not a
translation witness: this theorem derives the literal instruction, import
index, destination local, target split, and concrete host contract from
`ConcreteSupportedExport`.
-/
theorem ConcreteSupportedExport.codeWP_naturalLiteralLet
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {continuation : LCNF.Code .impure}
    {value : Nat}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context (.let decl continuation)
        sourceModule sourceFunction target hosts exportName)
    (valueEq : decl.value = .lit (.nat value))
    (valueKind : Fir.Wasm.letValueKind decl = .ok .tobject)
    (localCompiled :
      Fir.Wasm.getLocal context decl.fvarId =
        .ok (.localGet decl.fvarId, .tobject))
    {sourceRuntime : RuntimeState}
    {sourceEnv : Env}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    {tail : List Wasm.Value}
    {Q : Wasm.Assertion Host}
    {heap : MemoryState}
    {word : Word32}
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals witness)
    (allocated :
      allocateNatural initial.host.runtime.heap value = .ok (heap, word))
    (localSetReady :
      ∀ {resultIndex},
        findFVar? (functionBindings sourceFunction) decl.fvarId =
            some resultIndex →
          ∃ updated,
            locals.set? resultIndex (.i32 (UInt32.ofNat word.value)) =
              some updated)
    (continued :
      ∀ {targetRest resultIndex updated nextWitness},
        CodeAdapted context sourceModule sourceFunction [] continuation
            targetRest →
          findFVar? (functionBindings sourceFunction) decl.fvarId =
              some resultIndex →
          locals.set? resultIndex (.i32 (UInt32.ofNat word.value)) =
              some updated →
          witness.Extends nextWitness →
          ConcreteRuntimeRel (replaceHeap initial heap).host.runtime nextWitness
              (literal sourceRuntime (.nat value)).1 →
          PhysicalValueRel nextWitness .tobject
              (.i32 (UInt32.ofNat word.value))
              (literal sourceRuntime (.nat value)).2 →
          CodeWP context sourceModule sourceFunction [] target.wasmModule
            hosts.env (literal sourceRuntime (.nat value)).1
            (bind sourceEnv decl.fvarId
              (literal sourceRuntime (.nat value)).2)
            continuation targetRest (replaceHeap initial heap) updated
            nextWitness tail Q) :
    CodeWP context sourceModule sourceFunction [] target.wasmModule hosts.env
      sourceRuntime sourceEnv (.let decl continuation)
      spec.targetBody initial locals witness tail Q := by
  obtain ⟨callIndex, resultIndex, targetRest, valueCompiled, callFound,
      resultFound, resultKindAt, continuationAdapted, bodyEq⟩ :=
    CodeAdapted.naturalLiteralLet_eq spec.localsAligned valueEq valueKind
      localCompiled spec.bodyAdapted
  obtain ⟨updated, targetSet⟩ := localSetReady resultFound
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    spec.naturalLiteralCall callFound
  rw [bodyEq]
  apply codeWP_naturalLiteral_let valueEq valueCompiled callFound stateRelated
    resultFound resultKindAt allocated imported spec.hostsSatisfy inBounds
    contracted params results targetSet
  intro nextWitness extension nextRuntimeRelated valueRelated
  exact continued continuationAdapted resultFound targetSet extension
    nextRuntimeRelated valueRelated

/--
Budget-threaded compiler-facing constructor step. It derives the same generated
host/source simulation as `constructorNonemptyStep_of_capacity` and additionally
exports the exact residual source-path budget on the returned store.
-/
theorem constructorNonemptyStep_of_budget
    {initial : Wasm.Store Host} {witness : RefinementWitness}
    {sourceRuntime nextRuntime : RuntimeState}
    {info : LCNF.CtorInfo} {fieldKinds : Array AbiKind}
    {resultKind : AbiKind} {physicalArgs : List Wasm.Value}
    {semanticArgs : Array Value} {sourceValue : Value}
    {remainingBytes : Nat}
    (runtimeRelated :
      ConcreteRuntimeRel initial.host.runtime witness sourceRuntime)
    (argsLength : physicalArgs.length = fieldKinds.size)
    (argumentsRelated :
      ConstructorArgumentsRelated witness fieldKinds.toList physicalArgs
        semanticArgs.toList)
    (semanticStep :
      allocCtor sourceRuntime info semanticArgs =
        .ok (nextRuntime, sourceValue))
    (semanticArity : semanticArgs.size = info.size)
    (fieldKindsSize : fieldKinds.size = info.size)
    (fieldKindsValid : fieldKinds.all AbiKind.isObjectField = true)
    (nonempty : ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0))
    (tagFits : info.cidx < UInt32.size)
    (objectFieldsFit : info.size < UInt32.size)
    (usizeFieldsFit : info.usize < UInt32.size)
    (scalarBytesFit : info.ssize < UInt32.size)
    (resultRefines : (constructorKind info).refines resultKind = true)
    (budget :
      initial.host.runtime.heap.AddressSpaceBudget remainingBytes)
    (allocationFits :
      (ConstructorLayout.ofInfo info).allocationBytes ≤ remainingBytes) :
    ∃ (nextStore : Wasm.Store Host) (word : Word32)
        (nextWitness : RefinementWitness),
      allocCtorStep info fieldKinds resultKind initial physicalArgs =
          .Return [.i32 (UInt32.ofNat word.value)] nextStore ∧
        nextStore.host.externals = initial.host.externals ∧
          nextStore.host.closureDispatch =
              initial.host.closureDispatch ∧
            nextStore.host.closureDescriptors =
                initial.host.closureDescriptors ∧
              nextWitness.closureDispatch = witness.closureDispatch ∧
                nextWitness.closureDescriptors = witness.closureDescriptors ∧
              nextStore.globals.globals = initial.globals.globals ∧
              nextStore.host.runtime.globals.staticLayout =
                  initial.host.runtime.globals.staticLayout ∧
              witness.Extends nextWitness ∧
              ClosureAllocationsPersistent witness nextWitness ∧
              ConcreteRuntimeRel nextStore.host.runtime nextWitness nextRuntime ∧
              nextStore.host.failure? = none ∧
              PhysicalValueRel nextWitness resultKind
                  (.i32 (UInt32.ofNat word.value)) sourceValue ∧
              ReuseCapacityValueRel nextStore.host.runtime.heap nextWitness
                  (constructorReuseCapacityEvidence info) resultKind
                  (.word32 word) sourceValue ∧
              HeaderCapacityTransport initial.host.runtime.heap
                  nextStore.host.runtime.heap witness ∧
              nextStore.host.runtime.heap.AddressSpaceBudget
                (remainingBytes -
                  (ConstructorLayout.ofInfo info).allocationBytes) ∧
              nextWitness = witness.bindConstructor sourceRuntime.nextLocation
                word info fieldKinds := by
  obtain ⟨fields, decoded, fieldsLength, fieldsRelated⟩ :=
    argumentsRelated.decodeObjectWords (by simpa using fieldKindsValid) 0
  have arity : fields.toArray.size = info.size := by
    simpa [fieldsLength] using fieldKindsSize
  have fieldsRelatedArray :
      ∀ (index : Nat) (kind : AbiKind) (value : Value),
        fieldKinds[index]? = some kind →
        semanticArgs[index]? = some value →
        ∃ word, fields.toArray[index]? = some word ∧
          ValueRel witness kind (.word32 word) value := by
    intro index kind value kindAt valueAt
    obtain ⟨word, wordAt, valueRelated⟩ :=
      fieldsRelated index kind value (by simpa using kindAt)
        (by simpa using valueAt)
    exact ⟨word, by simpa using wordAt, valueRelated⟩
  obtain ⟨heap, address, remainingBudget, _baseExtension, _baseOperation,
      _baseRuntimeRelated, _basePhysicalRelated, _baseSourceStep, allocated⟩ :=
    allocCtorNonemptyStep_of_refines_of_budget runtimeRelated argsLength
      decoded arity semanticArity fieldKindsSize fieldKindsValid
      fieldsRelatedArray nonempty tagFits objectFieldsFit usizeFieldsFit
      scalarBytesFit resultRefines budget allocationFits
  obtain ⟨nextWitness, extension, closureAllocationsPersistent, operation,
      nextRuntimeRelated, physicalRelated, capacityRelated, capacityTransport,
      expectedSourceStep, witnessEq⟩ :=
    allocCtorNonemptyStep_of_capacityEvidence runtimeRelated argsLength decoded
      arity semanticArity fieldKindsSize fieldKindsValid fieldsRelatedArray
      nonempty tagFits objectFieldsFit usizeFieldsFit scalarBytesFit
      resultRefines allocated
  have resultEq :
      (semanticConstructorResult sourceRuntime info semanticArgs,
        .object (.heap sourceRuntime.nextLocation)) =
        (nextRuntime, sourceValue) :=
    Except.ok.inj (expectedSourceStep.symm.trans semanticStep)
  injection resultEq with runtimeEq valueEq
  subst nextRuntime
  subst sourceValue
  refine ⟨replaceHeap initial heap, address, nextWitness, operation, ?_, ?_,
    ?_, extension.closureDispatch, extension.closureDescriptors, ?_, ?_,
    extension, closureAllocationsPersistent, nextRuntimeRelated, ?_,
    physicalRelated, capacityRelated, ?_, ?_, witnessEq⟩
  · simp [replaceHeap, clearFailure]
  · simp [replaceHeap, clearFailure]
  · simp [replaceHeap, clearFailure]
  · simp [replaceHeap, clearFailure]
  · simp [replaceHeap, clearFailure]
  · simp [replaceHeap, clearFailure]
  · simpa [replaceHeap, clearFailure] using capacityTransport
  · simpa [replaceHeap, clearFailure] using remainingBudget

/--
Successful source evaluation for the first structural compiler fragment:
returns and direct-value `let` nodes.

This is a source semantic relation, not a translation certificate.  It is the
direct-value subrelation of `CodeEvaluates`; target code remains absent and is
recovered exclusively from the executable compiler and Talos adapter.
-/
inductive DirectValueEvaluates (context : Fir.Wasm.Context)
    (Supported : LCNF.LetDecl .impure → Prop) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Prop where
  | ret
      (sourceLookup : lookup sourceEnv result = some sourceValue) :
      DirectValueEvaluates context Supported sourceRuntime sourceEnv
        (.return result)
        sourceRuntime sourceValue
  | letValue
      (supported : Supported decl)
      (sourceStep :
        SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
          sourceValue)
      (continued :
        DirectValueEvaluates context Supported nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation
          resultRuntime resultValue) :
      DirectValueEvaluates context Supported sourceRuntime sourceEnv
        (.let decl continuation) resultRuntime resultValue

/--
Total source-path allocation cost for the direct-value fragment.

The operation-specific `letCost` is source-facing. This fold follows only the
direct `let` spine; other code forms have cost zero because they cannot occur
in a `DirectValueEvaluates` derivation. No target program or translation
evidence contributes to the result.
-/
def DirectValuePathCost
    (letCost : LCNF.LetDecl .impure → Nat) :
    LCNF.Code .impure → Nat
  | .let decl continuation =>
      letCost decl + DirectValuePathCost letCost continuation
  | _ => 0

/-- The direct-value evaluation view is a sound restriction of the existing
proof-facing source semantics. -/
theorem DirectValueEvaluates.toCodeEvaluates
    {context : Fir.Wasm.Context}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : LCNF.Code .impure}
    {resultValue : Value}
    {Supported : LCNF.LetDecl .impure → Prop}
    (evaluation :
      DirectValueEvaluates context Supported sourceRuntime sourceEnv sourceCode
        resultRuntime resultValue) :
    CodeEvaluates context sourceRuntime sourceEnv sourceCode resultRuntime
      resultValue := by
  induction evaluation with
  | ret sourceLookup =>
      exact .ret sourceLookup
  | letValue _ sourceStep _ ih =>
      exact .letValue sourceStep ih

/-- Direct-value evaluation also denotes an actual finite run of the
repository's executable source interpreter. -/
theorem DirectValueEvaluates.execEvaluates
    {context : Fir.Wasm.Context}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : LCNF.Code .impure}
    {resultValue : Value}
    {Supported : LCNF.LetDecl .impure → Prop}
    (evaluation :
      DirectValueEvaluates context Supported sourceRuntime sourceEnv sourceCode
        resultRuntime resultValue)
    (externals : ExternalImpl) :
    ExecEvaluates externals
      (sourceCodeState context sourceRuntime sourceEnv sourceCode)
      (ReturnedObservation resultRuntime resultValue) :=
  evaluation.toCodeEvaluates.execEvaluates externals

/--
Successful source evaluation for a mixed direct/external `let` spine,
indexed by the wasm32 allocation budget required along that execution.

Direct declarations retain their syntax-computed cost. An external
declaration carries a source-facing dynamic cost because the size of a pure
`Nat`, `Int`, or `String` result need not be determined by the declaration
alone. `ExternalSupported` may inspect the exact source step and result, but
neither it nor this relation contains target code, numeric Wasm indices, or a
translation witness.
-/
inductive BudgetedSpineEvaluates (context : Fir.Wasm.Context)
    (externals : ExternalImpl)
    (DirectSupported : LCNF.LetDecl .impure → Prop)
    (ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop)
    (directCost : LCNF.LetDecl .impure → Nat) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Nat → Prop where
  | ret
      (sourceLookup : lookup sourceEnv result = some sourceValue) :
      BudgetedSpineEvaluates context externals DirectSupported
        ExternalSupported directCost sourceRuntime sourceEnv (.return result)
        sourceRuntime sourceValue 0
  | letValue
      (supported : DirectSupported decl)
      (sourceStep :
        SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
          sourceValue)
      (continued :
        BudgetedSpineEvaluates context externals DirectSupported
          ExternalSupported directCost nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation
          resultRuntime resultValue continuationCost) :
      BudgetedSpineEvaluates context externals DirectSupported
        ExternalSupported directCost sourceRuntime sourceEnv
        (.let decl continuation) resultRuntime resultValue
        (directCost decl + continuationCost)
  | externalLet
      (supported :
        ExternalSupported sourceRuntime sourceEnv decl continuation nextRuntime
          sourceValue stepCost)
      (sourceStep :
        SourceExternalLetResult context externals sourceRuntime sourceEnv decl
          continuation nextRuntime sourceValue)
      (continued :
        BudgetedSpineEvaluates context externals DirectSupported
          ExternalSupported directCost nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation
          resultRuntime resultValue continuationCost) :
      BudgetedSpineEvaluates context externals DirectSupported
        ExternalSupported directCost sourceRuntime sourceEnv
        (.let decl continuation) resultRuntime resultValue
        (stepCost + continuationCost)

/-- The indexed mixed-spine evaluation is an actual finite execution of the
repository source interpreter, including each complete three-step external
protocol and its exact trace insertion. -/
theorem BudgetedSpineEvaluates.execEvaluates
    {context : Fir.Wasm.Context}
    {externals : ExternalImpl}
    {DirectSupported : LCNF.LetDecl .impure → Prop}
    {ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {directCost : LCNF.LetDecl .impure → Nat}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : LCNF.Code .impure}
    {resultValue : Value}
    {requiredBytes : Nat}
    (evaluation :
      BudgetedSpineEvaluates context externals DirectSupported
        ExternalSupported directCost sourceRuntime sourceEnv sourceCode
        resultRuntime resultValue requiredBytes) :
    ExecEvaluates externals
      (sourceCodeState context sourceRuntime sourceEnv sourceCode)
      (ReturnedObservation resultRuntime resultValue) := by
  induction evaluation with
  | ret sourceLookup =>
      exact (CodeEvaluates.ret sourceLookup).execEvaluates externals
  | letValue _ sourceStep _ ih =>
      exact sourceLetResult_thenExecEvaluates sourceStep ih
  | externalLet _ sourceStep _ ih =>
      exact sourceExternalLetResult_thenExecEvaluates sourceStep ih

/-- Source-facing admission shape for one successful no-result effect node. -/
abbrev EffectSupportedPredicate :=
  RuntimeState → Env → LCNF.Code .impure → LCNF.Code .impure →
    RuntimeState → Prop

/--
Source-facing admission for compiler-erased persistent ownership operations.

Both operations resume in the same runtime and environment. The admission
contains no target program, numeric index, or translation witness.
-/
inductive PersistentOwnershipEffectSupported : EffectSupportedPredicate where
  | inc
      (sourceRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId : FVarId)
      (amount : Nat)
      (check : Bool)
      (continuation : LCNF.Code .impure) :
      PersistentOwnershipEffectSupported sourceRuntime sourceEnv
        (.inc objectId amount check true continuation) continuation
        sourceRuntime
  | dec
      (sourceRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId : FVarId)
      (amount : Nat)
      (check : Bool)
      (objectFields? : Option Nat)
      (continuation : LCNF.Code .impure) :
      PersistentOwnershipEffectSupported sourceRuntime sourceEnv
        (.dec objectId amount check true objectFields? continuation)
        continuation sourceRuntime

/--
Source/compiler-facing admission for one successful ordinary reference-count
increment.

The constructor records the semantic lookup/update and the exact wasm32 count
headroom needed by the concrete header write. The only compiler fact is the
source local's ABI kind; no target program, numeric local/import index,
concrete address, or simulation derivation is admitted.
-/
inductive OrdinaryIncrementEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate where
  | inc
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId : FVarId)
      (amount : Nat)
      (check : Bool)
      (continuation : LCNF.Code .impure)
      (objectKind : AbiKind)
      (sourceObject : Value)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, objectKind))
      (objectRefines : objectKind.refines .tobject = true)
      (objectLookup :
        lookupValue sourceEnv objectId = .ok sourceObject)
      (updated :
        incValue sourceRuntime sourceObject amount check = .ok nextRuntime)
      (fits : ∀ (location : Location) (cell : HeapCell),
        sourceObject = .object (.heap location) →
        findCell? sourceRuntime.heap location = some cell →
        cell.rc + amount ≤ stickyRefCountThreshold) :
      OrdinaryIncrementEffectSupported context sourceRuntime sourceEnv
        (.inc objectId amount check false continuation) continuation
        nextRuntime

/--
Source/compiler-facing admission for one successful ordinary decrement.

The semantic lookup and successful update determine whether the operation is a
header decrement or a recursive ownership release. Descriptor-table agreement
is deliberately absent: it belongs to the threaded concrete invariant, while
the admission contains only source facts and the source local's ABI kind.
-/
inductive OrdinaryDecrementEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate where
  | dec
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId : FVarId)
      (amount : Nat)
      (check : Bool)
      (objectFields? : Option Nat)
      (continuation : LCNF.Code .impure)
      (objectKind : AbiKind)
      (sourceObject : Value)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, objectKind))
      (objectRefines : objectKind.refines .tobject = true)
      (objectLookup :
        lookupValue sourceEnv objectId = .ok sourceObject)
      (updated :
        decValue sourceRuntime sourceObject amount check = .ok nextRuntime) :
      OrdinaryDecrementEffectSupported context sourceRuntime sourceEnv
        (.dec objectId amount check false objectFields? continuation)
        continuation nextRuntime

/--
Source/compiler-facing admission for one successful explicit deletion.

Deletion accepts either an ordinary heap object or the exact erased reset
token. The semantic lookup/update decides that distinction. The admission
therefore needs only the source local's ABI kind and contains no target
program, numeric index, concrete word, or translation witness.
-/
inductive OrdinaryDeleteEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate where
  | del
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId : FVarId)
      (continuation : LCNF.Code .impure)
      (objectKind : AbiKind)
      (sourceObject : Value)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, objectKind))
      (objectLookup :
        lookupValue sourceEnv objectId = .ok sourceObject)
      (updated :
        deleteValue sourceRuntime sourceObject = .ok nextRuntime) :
      OrdinaryDeleteEffectSupported context sourceRuntime sourceEnv
        (.del objectId continuation) continuation nextRuntime

/--
Source/compiler-facing admission for one successful constructor-tag mutation.

The admission records exactly the semantic live-constructor facts required by
the concrete header refinement and the compiler's object-local equation. It
contains no target program, numeric local/import index, concrete address, or
simulation derivation.
-/
inductive ConstructorTagEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate where
  | setTag
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId : FVarId)
      (tag : Nat)
      (continuation : LCNF.Code .impure)
      (location : Location)
      (cell : HeapCell)
      (semantic : ConstructorObject)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, .object))
      (objectLookup :
        lookupValue sourceEnv objectId =
          .ok (.object (.heap location)))
      (updated :
        setTag sourceRuntime (.object (.heap location)) tag =
          .ok nextRuntime)
      (found : findCell? sourceRuntime.heap location = some cell)
      (live : cell.live = true)
      (objectEq : cell.object = .ctor semantic)
      (tagFits : tag < UInt32.size) :
      ConstructorTagEffectSupported context sourceRuntime sourceEnv
        (.setTag objectId tag continuation) continuation nextRuntime

/--
Source/compiler-facing admission for successful FVar object-field mutation.

The final universally quantified premise is the missing source typing
judgment: whenever the current object is represented by a constructor
descriptor, the selected slot has the compiler-selected field kind. No chosen
witness, concrete word, numeric local/import index, target program, or
simulation derivation is admitted.
-/
inductive ObjectFieldFVarEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate where
  | oset
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId fieldId : FVarId)
      (index : Nat)
      (continuation : LCNF.Code .impure)
      (location : Location)
      (cell : HeapCell)
      (semantic : ConstructorObject)
      (field : Value)
      (fieldKind : AbiKind)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, .object))
      (fieldCompiled :
        Fir.Wasm.getLocal context fieldId =
          .ok (.localGet fieldId, fieldKind))
      (fieldObjectKind : fieldKind.isObjectField = true)
      (objectLookup :
        lookupValue sourceEnv objectId =
          .ok (.object (.heap location)))
      (fieldLookup : lookupValue sourceEnv fieldId = .ok field)
      (updated :
        setObjectField sourceRuntime (.object (.heap location)) index field =
          .ok nextRuntime)
      (found : findCell? sourceRuntime.heap location = some cell)
      (live : cell.live = true)
      (objectEq : cell.object = .ctor semantic)
      (indexValid : index < semantic.objectFields.size)
      (fieldKindAligned :
        ∀ {witness : RefinementWitness} {objectWord : Word32}
            {info : LCNF.CtorInfo} {fieldKinds : Array AbiKind},
          ValueRel witness .tobject (.word32 objectWord)
              (.object (.heap location)) →
            witness.descriptors.lookup? objectWord =
                some (.constructor info fieldKinds) →
              fieldKinds[index]? = some fieldKind) :
      ObjectFieldFVarEffectSupported context sourceRuntime sourceEnv
        (.oset objectId index (.fvar fieldId) continuation) continuation
        nextRuntime

/--
Source/compiler-facing admission for successful erased object-field mutation.

The compiler-selected payload kind and value are fixed by `.erased`; the only
source typing obligation says that the selected constructor descriptor slot is
also erased. Numeric target indices, the canonical zero instruction, and all
concrete heap witnesses are reconstructed by compiler inversion and state
refinement.
-/
inductive ObjectFieldErasedEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate where
  | oset
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId : FVarId)
      (index : Nat)
      (continuation : LCNF.Code .impure)
      (location : Location)
      (cell : HeapCell)
      (semantic : ConstructorObject)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, .object))
      (objectLookup :
        lookupValue sourceEnv objectId =
          .ok (.object (.heap location)))
      (updated :
        setObjectField sourceRuntime (.object (.heap location)) index .erased =
          .ok nextRuntime)
      (found : findCell? sourceRuntime.heap location = some cell)
      (live : cell.live = true)
      (objectEq : cell.object = .ctor semantic)
      (indexValid : index < semantic.objectFields.size)
      (fieldKindAligned :
        ∀ {witness : RefinementWitness} {objectWord : Word32}
            {info : LCNF.CtorInfo} {fieldKinds : Array AbiKind},
          ValueRel witness .tobject (.word32 objectWord)
              (.object (.heap location)) →
            witness.descriptors.lookup? objectWord =
                some (.constructor info fieldKinds) →
              fieldKinds[index]? = some .erased) :
      ObjectFieldErasedEffectSupported context sourceRuntime sourceEnv
        (.oset objectId index .erased continuation) continuation nextRuntime

/-- Active-witness form of successful FVar object-field admission.

It retains the same source/compiler facts as the witness-independent legacy
predicate, but asks only for descriptor alignment in the witness belonging to
the current simulation state. This is the form derived from source constructor
schema provenance. -/
inductive ObjectFieldFVarEffectSupportedAt
    (context : Fir.Wasm.Context) (witness : RefinementWitness) :
    EffectSupportedPredicate where
  | oset
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId fieldId : FVarId)
      (index : Nat)
      (continuation : LCNF.Code .impure)
      (location : Location)
      (cell : HeapCell)
      (semantic : ConstructorObject)
      (field : Value)
      (fieldKind : AbiKind)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, .object))
      (fieldCompiled :
        Fir.Wasm.getLocal context fieldId =
          .ok (.localGet fieldId, fieldKind))
      (fieldObjectKind : fieldKind.isObjectField = true)
      (objectLookup :
        lookupValue sourceEnv objectId =
          .ok (.object (.heap location)))
      (fieldLookup : lookupValue sourceEnv fieldId = .ok field)
      (updated :
        setObjectField sourceRuntime (.object (.heap location)) index field =
          .ok nextRuntime)
      (found : findCell? sourceRuntime.heap location = some cell)
      (live : cell.live = true)
      (objectEq : cell.object = .ctor semantic)
      (indexValid : index < semantic.objectFields.size)
      (fieldKindAligned :
        ConcreteObjectFieldKindAlignedAt witness location index fieldKind) :
      ObjectFieldFVarEffectSupportedAt context witness sourceRuntime sourceEnv
        (.oset objectId index (.fvar fieldId) continuation) continuation
        nextRuntime

/-- Active-witness form of successful erased object-field admission. -/
inductive ObjectFieldErasedEffectSupportedAt
    (context : Fir.Wasm.Context) (witness : RefinementWitness) :
    EffectSupportedPredicate where
  | oset
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId : FVarId)
      (index : Nat)
      (continuation : LCNF.Code .impure)
      (location : Location)
      (cell : HeapCell)
      (semantic : ConstructorObject)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, .object))
      (objectLookup :
        lookupValue sourceEnv objectId =
          .ok (.object (.heap location)))
      (updated :
        setObjectField sourceRuntime (.object (.heap location)) index .erased =
          .ok nextRuntime)
      (found : findCell? sourceRuntime.heap location = some cell)
      (live : cell.live = true)
      (objectEq : cell.object = .ctor semantic)
      (indexValid : index < semantic.objectFields.size)
      (fieldKindAligned :
        ConcreteObjectFieldKindAlignedAt witness location index .erased) :
      ObjectFieldErasedEffectSupportedAt context witness sourceRuntime
        sourceEnv (.oset objectId index .erased continuation) continuation
        nextRuntime

theorem ObjectFieldFVarEffectSupported.toActive
    {context : Fir.Wasm.Context} {witness : RefinementWitness}
    {sourceRuntime nextRuntime : RuntimeState} {sourceEnv : Env}
    {code continuation : LCNF.Code .impure}
    (supported : ObjectFieldFVarEffectSupported context sourceRuntime sourceEnv
      code continuation nextRuntime) :
    ObjectFieldFVarEffectSupportedAt context witness sourceRuntime sourceEnv
      code continuation nextRuntime := by
  cases supported with
  | oset sourceRuntime nextRuntime sourceEnv objectId fieldId index continuation
      location cell semantic field fieldKind objectCompiled fieldCompiled
      fieldObjectKind objectLookup fieldLookup updated found live objectEq
      indexValid fieldKindAligned =>
      exact .oset sourceRuntime nextRuntime sourceEnv objectId fieldId index
        continuation location cell semantic field fieldKind objectCompiled
        fieldCompiled fieldObjectKind objectLookup fieldLookup updated found live
        objectEq indexValid (fun related descriptor =>
          fieldKindAligned related descriptor)

theorem ObjectFieldErasedEffectSupported.toActive
    {context : Fir.Wasm.Context} {witness : RefinementWitness}
    {sourceRuntime nextRuntime : RuntimeState} {sourceEnv : Env}
    {code continuation : LCNF.Code .impure}
    (supported : ObjectFieldErasedEffectSupported context sourceRuntime
      sourceEnv code continuation nextRuntime) :
    ObjectFieldErasedEffectSupportedAt context witness sourceRuntime sourceEnv
      code continuation nextRuntime := by
  cases supported with
  | oset sourceRuntime nextRuntime sourceEnv objectId index continuation
      location cell semantic objectCompiled objectLookup updated found live
      objectEq indexValid fieldKindAligned =>
      exact .oset sourceRuntime nextRuntime sourceEnv objectId index continuation
        location cell semantic objectCompiled objectLookup updated found live
        objectEq indexValid (fun related descriptor =>
          fieldKindAligned related descriptor)

/--
Source/compiler-facing admission for successful `USize` field mutation.

The predicate contains only source lookups and update facts, live-constructor
bounds, and the two source-local compiler equations. Numeric target indices,
the runtime import, target syntax, physical words, and the concrete simulation
are reconstructed by production inversion and `StateRelated`.
-/
inductive USizeFieldEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate where
  | uset
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId fieldId : FVarId)
      (index : Nat)
      (continuation : LCNF.Code .impure)
      (location : Location)
      (cell : HeapCell)
      (semantic : ConstructorObject)
      (field : UInt64)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, .object))
      (fieldCompiled :
        Fir.Wasm.getLocal context fieldId =
          .ok (.localGet fieldId, .usize))
      (objectLookup :
        lookupValue sourceEnv objectId =
          .ok (.object (.heap location)))
      (fieldLookup : lookupValue sourceEnv fieldId = .ok (.usize field))
      (updated :
        setUSizeSlot sourceRuntime (.object (.heap location)) index
            (.usize field) =
          .ok nextRuntime)
      (found : findCell? sourceRuntime.heap location = some cell)
      (live : cell.live = true)
      (objectEq : cell.object = .ctor semantic)
      (slotStart : semantic.objectFields.size ≤ index)
      (slotEnd :
        index < semantic.objectFields.size + semantic.usizeFields.size) :
      USizeFieldEffectSupported context sourceRuntime sourceEnv
        (.uset objectId index fieldId continuation) continuation nextRuntime

/-- The six packed scalar ABI kinds implemented by the concrete scalar
setter. Floating lanes retain their exact raw bit patterns. -/
def PackedScalarAbiKind : AbiKind → Prop
  | .uint8 | .uint16 | .uint32 | .uint64 | .float32 | .float => True
  | _ => False

/--
The source typing/layout condition needed by one packed scalar field write.

The width-indexed separation premise preserves every retained scalar field;
the descriptor coordinates identify the packed region and prove the selected
write fits. Unsupported ABI kinds reduce the final conjunct to `False`.
-/
def ScalarFieldMutationSafe
    (semantic : ConstructorObject) (slotIndex byteOffset : Nat)
    (fieldKind : AbiKind) (info : LCNF.CtorInfo) : Prop :=
  (match fieldKind with
    | .uint8 => ∀ old ∈ semantic.scalarFields,
        old.width ≠ slotIndex ∨ old.offset ≠ byteOffset →
        old.offset + scalarValueByteSize old.value ≤ byteOffset ∨
          byteOffset + 1 ≤ old.offset
    | .uint16 => ∀ old ∈ semantic.scalarFields,
        old.width ≠ slotIndex ∨ old.offset ≠ byteOffset →
        old.offset + scalarValueByteSize old.value ≤ byteOffset ∨
          byteOffset + 2 ≤ old.offset
    | .uint32 => ∀ old ∈ semantic.scalarFields,
        old.width ≠ slotIndex ∨ old.offset ≠ byteOffset →
        old.offset + scalarValueByteSize old.value ≤ byteOffset ∨
          byteOffset + 4 ≤ old.offset
    | .uint64 => ∀ old ∈ semantic.scalarFields,
        old.width ≠ slotIndex ∨ old.offset ≠ byteOffset →
        old.offset + scalarValueByteSize old.value ≤ byteOffset ∨
          byteOffset + 8 ≤ old.offset
    | .float32 => ∀ old ∈ semantic.scalarFields,
        old.width ≠ slotIndex ∨ old.offset ≠ byteOffset →
        old.offset + scalarValueByteSize old.value ≤ byteOffset ∨
          byteOffset + 4 ≤ old.offset
    | .float => ∀ old ∈ semantic.scalarFields,
        old.width ≠ slotIndex ∨ old.offset ≠ byteOffset →
        old.offset + scalarValueByteSize old.value ≤ byteOffset ∨
          byteOffset + 8 ≤ old.offset
    | _ => semantic.scalarFields.filter (fun old =>
        old.width != slotIndex || old.offset != byteOffset) = []) ∧
  slotIndex = info.size + info.usize ∧
  match fieldKind with
    | .uint8 => byteOffset + 1 ≤ info.ssize
    | .uint16 => byteOffset + 2 ≤ info.ssize
    | .uint32 => byteOffset + 4 ≤ info.ssize
    | .uint64 => byteOffset + 8 ≤ info.ssize
    | .float32 => byteOffset + 4 ≤ info.ssize
    | .float => byteOffset + 8 ≤ info.ssize
    | _ => False

/--
Source/compiler-facing admission for successful packed scalar field mutation.

The universally quantified layout premise is the source typing judgment
connecting any refined constructor descriptor to the supported packed
coordinate. It chooses no witness, physical word, descriptor, numeric target
index, target syntax, or execution proof.
-/
inductive ScalarFieldEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate where
  | sset
      (sourceRuntime nextRuntime : RuntimeState)
      (sourceEnv : Env)
      (objectId fieldId : FVarId)
      (slotIndex byteOffset : Nat)
      (type : Lean.Expr)
      (continuation : LCNF.Code .impure)
      (location : Location)
      (cell : HeapCell)
      (semantic : ConstructorObject)
      (field : ScalarValue)
      (fieldKind : AbiKind)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, .object))
      (fieldCompiled :
        Fir.Wasm.getLocal context fieldId =
          .ok (.localGet fieldId, fieldKind))
      (objectLookup :
        lookupValue sourceEnv objectId =
          .ok (.object (.heap location)))
      (fieldLookup : lookupValue sourceEnv fieldId = .ok (.scalar field))
      (updated :
        setScalarField sourceRuntime (.object (.heap location)) slotIndex
            byteOffset (.scalar field) =
          .ok nextRuntime)
      (found : findCell? sourceRuntime.heap location = some cell)
      (live : cell.live = true)
      (objectEq : cell.object = .ctor semantic)
      (layoutSafe :
        ∀ {witness : RefinementWitness} {objectWord : Word32}
            {info : LCNF.CtorInfo} {fieldKinds : Array AbiKind},
          ValueRel witness .tobject (.word32 objectWord)
              (.object (.heap location)) →
            witness.descriptors.lookup? objectWord =
                some (.constructor info fieldKinds) →
              ScalarFieldMutationSafe semantic slotIndex byteOffset fieldKind
                info) :
      ScalarFieldEffectSupported context sourceRuntime sourceEnv
        (.sset objectId slotIndex byteOffset fieldId type continuation)
        continuation nextRuntime

/--
Disjoint union of two source-facing effect families.

The wrapper contains only the selected source admission. It is the generic
composition device for proving one structural compiler theorem from reusable
operation-family laws.
-/
inductive EffectSupportedOr
    (left right : EffectSupportedPredicate) : EffectSupportedPredicate where
  | left
      {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {code continuation : LCNF.Code .impure}
      (supported :
        left sourceRuntime sourceEnv code continuation nextRuntime) :
      EffectSupportedOr left right sourceRuntime sourceEnv code continuation
        nextRuntime
  | right
      {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {code continuation : LCNF.Code .impure}
      (supported :
        right sourceRuntime sourceEnv code continuation nextRuntime) :
      EffectSupportedOr left right sourceRuntime sourceEnv code continuation
        nextRuntime

/--
All currently proved successful ownership effects in one source-facing
admission family. The nesting is an implementation detail of the reusable
binary union and exposes no target syntax or proof certificate.
-/
abbrev OwnershipEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate :=
  EffectSupportedOr PersistentOwnershipEffectSupported
    (EffectSupportedOr (OrdinaryIncrementEffectSupported context)
      (EffectSupportedOr (OrdinaryDecrementEffectSupported context)
        (OrdinaryDeleteEffectSupported context)))

/--
The complete ownership family extended with successful constructor-tag
mutation. This source-facing union is intentionally assembled from reusable
operation families and carries no generated-target evidence.
-/
abbrev OwnershipAndTagEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate :=
  EffectSupportedOr (OwnershipEffectSupported context)
    (ConstructorTagEffectSupported context)

/--
Both source argument forms of successful object-slot mutation.
-/
abbrev ObjectFieldEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate :=
  EffectSupportedOr (ObjectFieldFVarEffectSupported context)
    (ObjectFieldErasedEffectSupported context)

/--
All currently structural successful constructor-field mutations: object slots
for both argument forms and `USize` slots.
-/
abbrev FieldMutationEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate :=
  EffectSupportedOr (ObjectFieldEffectSupported context)
    (USizeFieldEffectSupported context)

/--
Object, `USize`, and supported packed-integer field mutations.
-/
abbrev AllFieldMutationEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate :=
  EffectSupportedOr (FieldMutationEffectSupported context)
    (ScalarFieldEffectSupported context)

/--
The ownership/tag family extended with object, `USize`, and supported
packed-integer field mutations.
-/
abbrev OwnershipTagAndAllFieldMutationEffectSupported
    (context : Fir.Wasm.Context) : EffectSupportedPredicate :=
  EffectSupportedOr (OwnershipAndTagEffectSupported context)
    (AllFieldMutationEffectSupported context)

/--
Budgeted successful source evaluation for mixed direct/external code with
selected case branches and admitted no-result effects.

Cases and effects carry only source-facing admission facts plus the executable
interpreter step. Neither generated target structure nor an operation proof is
stored in the relation. Both node families consume zero heap-allocation budget;
their reusable runtime laws are supplied once to the structural theorem.
-/
inductive BudgetedCodeEvaluates (context : Fir.Wasm.Context)
    (externals : ExternalImpl)
    (DirectSupported : LCNF.LetDecl .impure → Prop)
    (ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop)
    (CaseSupported :
      RuntimeState → Env → LCNF.Cases .impure → LCNF.Code .impure → Prop)
    (EffectSupported : EffectSupportedPredicate)
    (directCost : LCNF.LetDecl .impure → Nat) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Nat → Prop where
  | ret
      (sourceLookup : lookup sourceEnv result = some sourceValue) :
      BudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CaseSupported EffectSupported directCost
        sourceRuntime sourceEnv (.return result) sourceRuntime sourceValue 0
  | letValue
      (supported : DirectSupported decl)
      (sourceStep :
        SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
          sourceValue)
      (continued :
        BudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CaseSupported EffectSupported directCost nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation resultRuntime
          resultValue continuationCost) :
      BudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CaseSupported EffectSupported directCost
        sourceRuntime sourceEnv (.let decl continuation) resultRuntime resultValue
        (directCost decl + continuationCost)
  | externalLet
      (supported :
        ExternalSupported sourceRuntime sourceEnv decl continuation nextRuntime
          sourceValue stepCost)
      (sourceStep :
        SourceExternalLetResult context externals sourceRuntime sourceEnv decl
          continuation nextRuntime sourceValue)
      (continued :
        BudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CaseSupported EffectSupported directCost nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation resultRuntime
          resultValue continuationCost) :
      BudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CaseSupported EffectSupported directCost
        sourceRuntime sourceEnv (.let decl continuation) resultRuntime resultValue
        (stepCost + continuationCost)
  | caseOf
      (supported : CaseSupported sourceRuntime sourceEnv cases selected)
      (sourceStep :
        SourceCaseResult sourceRuntime sourceEnv cases selected)
      (continued :
        BudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CaseSupported EffectSupported directCost
          sourceRuntime sourceEnv selected resultRuntime resultValue
          requiredBytes) :
      BudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CaseSupported EffectSupported directCost
        sourceRuntime sourceEnv (.cases cases) resultRuntime resultValue
        requiredBytes
  | effect
      {code : LCNF.Code .impure}
      (supported :
        EffectSupported sourceRuntime sourceEnv code continuation nextRuntime)
      (sourceStep :
        SourceEffectResult context sourceRuntime nextRuntime sourceEnv code
          continuation)
      (continued :
        BudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CaseSupported EffectSupported directCost nextRuntime
          sourceEnv continuation resultRuntime resultValue requiredBytes) :
      BudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CaseSupported EffectSupported directCost
        sourceRuntime sourceEnv code resultRuntime resultValue requiredBytes

/-- The mixed code relation denotes an exact finite interpreter run. -/
theorem BudgetedCodeEvaluates.execEvaluates
    {context : Fir.Wasm.Context}
    {externals : ExternalImpl}
    {DirectSupported : LCNF.LetDecl .impure → Prop}
    {ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {CaseSupported :
      RuntimeState → Env → LCNF.Cases .impure → LCNF.Code .impure → Prop}
    {EffectSupported : EffectSupportedPredicate}
    {directCost : LCNF.LetDecl .impure → Nat}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : LCNF.Code .impure}
    {resultValue : Value}
    {requiredBytes : Nat}
    (evaluation :
      BudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CaseSupported EffectSupported directCost
        sourceRuntime sourceEnv sourceCode resultRuntime resultValue
        requiredBytes) :
    ExecEvaluates externals
      (sourceCodeState context sourceRuntime sourceEnv sourceCode)
      (ReturnedObservation resultRuntime resultValue) := by
  induction evaluation with
  | ret sourceLookup =>
      exact (CodeEvaluates.ret sourceLookup).execEvaluates externals
  | letValue _ sourceStep _ ih =>
      exact sourceLetResult_thenExecEvaluates sourceStep ih
  | externalLet _ sourceStep _ ih =>
      exact sourceExternalLetResult_thenExecEvaluates sourceStep ih
  | caseOf _ sourceStep _ ih =>
      exact sourceCaseResult_thenExecEvaluates sourceStep ih
  | effect _ sourceStep _ ih =>
      exact sourceEffectResult_thenExecEvaluates sourceStep ih

/-- First case admission: a case node whose only alternative is its default. -/
def DefaultOnlyCaseSupported
    (_sourceRuntime : RuntimeState) (_sourceEnv : Env)
    (cases : LCNF.Cases .impure) (selected : LCNF.Code .impure) : Prop :=
  cases.alts.toList = [.default selected]

/--
Source-facing admission for the first real generated case family.

The case has one object-constructor arm and no default. Static fields record
only compiler facts. The concrete heap relation derives the dynamic source-tag
bound, so admission carries no caller-supplied execution invariant.
-/
def SingleObjectConstructorCaseSupported
    (context : Fir.Wasm.Context)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (cases : LCNF.Cases .impure) (selected : LCNF.Code .impure) : Prop :=
  ∃ info : LCNF.CtorInfo,
    cases.alts.toList = [.ctorAlt info selected] ∧
    Fir.Wasm.caseDiscriminatorMode context cases.discr = .objectTag ∧
    Fir.Wasm.constructorTagFitsUInt64 info = true ∧
    Fir.Wasm.getLocal context cases.discr =
      .ok (.localGet cases.discr, .tobject)

/--
Source-facing admission for the first ordered multi-arm object case.

Two constructor tests precede one default. The source interpreter still
chooses the branch; admission records only source/compiler shape. Dynamic
tag representability follows from the concrete heap relation.
-/
def TwoObjectConstructorDefaultCasesSupported
    (context : Fir.Wasm.Context)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (cases : LCNF.Cases .impure) (_selected : LCNF.Code .impure) : Prop :=
  ∃ firstInfo secondInfo : LCNF.CtorInfo,
    ∃ firstBranch secondBranch defaultBranch : LCNF.Code .impure,
      cases.alts.toList =
          [.ctorAlt firstInfo firstBranch,
            .ctorAlt secondInfo secondBranch,
            .default defaultBranch] ∧
        Fir.Wasm.caseDiscriminatorMode context cases.discr = .objectTag ∧
        Fir.Wasm.constructorTagFitsUInt64 firstInfo = true ∧
        Fir.Wasm.constructorTagFitsUInt64 secondInfo = true ∧
        Fir.Wasm.getLocal context cases.discr =
          .ok (.localGet cases.discr, .tobject)

/--
Compiler-facing shape for an arbitrary ordered object-constructor chain.

The chain is either constructor-only or ends in exactly one default. This is
the normalized order shared by `chooseAlt` and the executable case compiler;
every constructor tag is statically representable in the generated i64 test.
-/
inductive ObjectConstructorCaseAltsSupported :
    List (LCNF.Alt .impure) → Prop where
  | nil :
      ObjectConstructorCaseAltsSupported []
  | default (code : LCNF.Code .impure) :
      ObjectConstructorCaseAltsSupported [.default code]
  | ctor
      {code : LCNF.Code .impure}
      (fits : Fir.Wasm.constructorTagFitsUInt64 info = true)
      (rest : ObjectConstructorCaseAltsSupported alts) :
      ObjectConstructorCaseAltsSupported (.ctorAlt info code :: alts)

/-- Compiler-local evidence for the representation-polymorphic object case
lane.  Production validation accepts all three object-family ABI kinds; each
widens directionally to the concrete runtime's `tobject` input without
changing its physical `i32` bits. -/
def ObjectCaseDiscriminatorSupported
    (context : Fir.Wasm.Context) (discr : FVarId) : Prop :=
  ∃ kind : AbiKind,
    Fir.Wasm.getLocal context discr = .ok (.localGet discr, kind) ∧
      kind.refines .tobject = true

/-- The precise immediate-object case lane is admitted without first erasing
its compiler kind. -/
theorem ObjectCaseDiscriminatorSupported.tagged
    (compiled : Fir.Wasm.getLocal context discr =
      .ok (.localGet discr, .tagged)) :
    ObjectCaseDiscriminatorSupported context discr := by
  exact ⟨.tagged, compiled, by simp [AbiKind.refines]⟩

/--
Source/runtime admission for arbitrary normalized object-constructor cases.

The selected branch remains determined by `SourceCaseResult`. Admission
contains only the normalized source table and compiler discriminator facts.
The concrete heap relation proves the actual tag bound at execution time.
-/
def ObjectConstructorCasesSupported
    (context : Fir.Wasm.Context)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (cases : LCNF.Cases .impure) (_selected : LCNF.Code .impure) : Prop :=
  ObjectConstructorCaseAltsSupported cases.alts.toList ∧
    Fir.Wasm.caseDiscriminatorMode context cases.discr = .objectTag ∧
    ObjectCaseDiscriminatorSupported context cases.discr

/--
Compiler-facing shape for an arbitrary ordered scalar `UInt8` case chain.

As for object cases, the normalized table is constructor-only or ends in one
default. Here every expected constructor tag must fit the direct `UInt8`
comparison lane.
-/
inductive ScalarUInt8CaseAltsSupported :
    List (LCNF.Alt .impure) → Prop where
  | nil :
      ScalarUInt8CaseAltsSupported []
  | default (code : LCNF.Code .impure) :
      ScalarUInt8CaseAltsSupported [.default code]
  | ctor
      {code : LCNF.Code .impure}
      (fits : Fir.Wasm.constructorTagFitsUInt8 info = true)
      (rest : ScalarUInt8CaseAltsSupported alts) :
      ScalarUInt8CaseAltsSupported (.ctorAlt info code :: alts)

/--
Source/compiler admission for arbitrary normalized scalar `UInt8` cases.

The exact runtime tag range is derived from `StateRelated` and the `.uint8`
value relation, so admission needs no dynamic bound and contains no physical
local or target-program evidence.
-/
def ScalarUInt8CasesSupported
    (context : Fir.Wasm.Context)
    (_sourceRuntime : RuntimeState) (_sourceEnv : Env)
    (cases : LCNF.Cases .impure) (_selected : LCNF.Code .impure) : Prop :=
  ScalarUInt8CaseAltsSupported cases.alts.toList ∧
    Fir.Wasm.caseDiscriminatorMode context cases.discr = .scalarUInt8 ∧
    Fir.Wasm.getLocal context cases.discr =
      .ok (.localGet cases.discr, .uint8)

/-- The complete currently proved production case family. A recursive program
may freely mix erased default wrappers, normalized object-constructor chains,
and normalized scalar `UInt8` chains. -/
def ProductionCasesSupported
    (context : Fir.Wasm.Context)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (cases : LCNF.Cases .impure) (selected : LCNF.Code .impure) : Prop :=
  DefaultOnlyCaseSupported sourceRuntime sourceEnv cases selected ∨
    ObjectConstructorCasesSupported context sourceRuntime sourceEnv cases
      selected ∨
    ScalarUInt8CasesSupported context sourceRuntime sourceEnv cases selected

/--
Static admission for a direct local alias.

The declaration copies an existing local without applying it, and source and
destination have the same compiler ABI kind.  These are source/compiler facts,
not a target-code witness; the target prefix is still recovered from
`compileLetValue` and the Talos adapter.
-/
inductive LocalAliasSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (sourceId : FVarId) (kind : AbiKind)
      (valueEq : decl.value = .fvar sourceId #[])
      (resultKind : Fir.Wasm.letValueKind decl = .ok kind)
      (sourceCompiled :
        Fir.Wasm.getLocal context sourceId =
          .ok (.localGet sourceId, kind))
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, kind)) :
      LocalAliasSupported context decl

/--
Source-level wasm32 allocation reservation for the currently admitted
direct-value operations. Constructors and zero-token reuse use their
representation-sensitive fresh-allocation extent; retained in-place reuse
conservatively returns that reservation unused. Literals use their exact
selected extents. Integer boxing reserves one header-plus-slot upper bound:
heap boxes consume it physically, while immediate results weaken the unused
logical budget. All other forms are nonallocating.
-/
def directLetAllocationCost (decl : LCNF.LetDecl .impure) : Nat :=
  match decl.value with
  | .ctor info _ => (ConstructorLayout.ofInfo info).allocationBytes
  | .reuse _ info _ _ => constructorAllocationBytes info
  | .lit (.nat value) => naturalAllocationBytes value
  | .lit (.str value) =>
      align8 (headerBytes + containerExtent (stringUtf8Bytes value).length)
  | .box _ _ => boxScalarAllocationBytes
  | _ => 0

/--
Static source/compiler admission for a representation-polymorphic natural
literal. Its immediate or limb-object representation is chosen constructively
from the source value and available address-space budget.
-/
inductive NaturalLiteralSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (value : Nat)
      (valueEq : decl.value = .lit (.nat value))
      (valueKind : Fir.Wasm.letValueKind decl = .ok .tobject)
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, .tobject)) :
      NaturalLiteralSupported context decl

/--
Static source/compiler admission for an allocating UTF-8 String literal.
The concrete address, target import index, and target local index are not part
of the relation.
-/
inductive StringLiteralSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (value : String)
      (valueEq : decl.value = .lit (.str value))
      (valueKind : Fir.Wasm.letValueKind decl = .ok .object)
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, .object)) :
      StringLiteralSupported context decl

/-- Exact source request metadata generated when invoking one external
declaration with an already evaluated argument array. -/
def declarationExternalRequest (declaration : LCNF.Decl .impure)
    (args : Array Value) : ExternalRequest := {
  name := declaration.name
  paramTypes := declaration.params.map (·.type)
  resultType := declaration.type
  args }

/--
Source-facing names whose successful pure response is an arbitrary-precision
integer. Keeping this admission family explicit separates the evolving set of
supported Lean externals from the name-agnostic compiler/adapter/refinement
proof.
-/
inductive PureIntegerExternalName : Lean.Name → Prop where
  | intOfNat : PureIntegerExternalName ``Int.ofNat
  | intNeg : PureIntegerExternalName ``Int.neg
  | intAdd : PureIntegerExternalName ``Int.add
  | intSub : PureIntegerExternalName ``Int.sub

/--
Source/compiler admission for the pure arbitrary-precision integer
result family.

The relation admits the names in `PureIntegerExternalName`, records their real
`compileArgs`/`evalArgs` results and source external response, and indexes the
step by the semantic result's exact heap cost. It contains no adapted program,
numeric Wasm index, concrete response, allocation result, or refinement
witness. The operation-family witness is intentionally unused by the generic
lowering proof; it is the source-facing gate that can grow independently.
-/
inductive PureIntegerExternalSupported
    (context : Fir.Wasm.Context) (externals : ExternalImpl) :
    RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
      RuntimeState → Value → Nat → Prop where
  | intro
      (name : Lean.Name) (args : Array (LCNF.Arg .impure))
      (argumentCode : List Fir.Wasm.Instruction)
      (declarationArgumentCode : List Fir.Wasm.Instruction)
      (argumentKinds : Array AbiKind) (semanticArgs : Array Value)
      (target : LCNF.Decl .impure) (value : Int)
      (valueEq : decl.value = .fap name args)
      (operation : PureIntegerExternalName name)
      (nonempty : args.isEmpty = false)
      (targetFound : context.program.findDecl? name = some target)
      (targetExternal : ∃ metadata, target.value = .extern metadata)
      (valueKind : Fir.Wasm.letValueKind decl = .ok .tobject)
      (argumentsCompiled :
        Fir.Wasm.compileArgs context args =
          .ok (argumentCode, argumentKinds))
      (declarationArgumentsCompiled :
        Fir.Wasm.compileDeclarationArguments context target args =
          .ok (declarationArgumentCode, argumentKinds))
      (argumentsEvaluated :
        evalArgs sourceEnv args = .ok semanticArgs)
      (signature :
        ExternalTypes.signature {
          params := target.params.map (·.type)
          result := target.type } =
            .ok { params := argumentKinds, results := #[.tobject] })
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, .tobject))
      (semanticCalled :
        externals.call (declarationExternalRequest target semanticArgs)
            sourceRuntime =
          .ok (semanticIntegerExternalResponse sourceRuntime value))
      (nextRuntimeEq :
        nextRuntime =
          semanticExternalRuntimeAfter
            (declarationExternalRequest target semanticArgs) sourceRuntime
            (semanticIntegerExternalResponse sourceRuntime value))
      (sourceValueEq :
        sourceValue =
          (semanticIntegerExternalResponse sourceRuntime value).value)
      (stepCostEq : stepCost = integerAllocationBytes value) :
      PureIntegerExternalSupported context externals sourceRuntime sourceEnv
        decl continuation nextRuntime sourceValue stepCost

/--
Source-facing pure externals whose result is a Lean `Nat`. This family is
separate from scalar-returning externals: `Nat` uses the compiler's `.tobject`
ABI and may choose the immediate or limb-object representation.
-/
inductive PureNaturalExternalName : Lean.Name → Prop where
  | intNatAbs : PureNaturalExternalName ``Int.natAbs
  | natAdd : PureNaturalExternalName ``Nat.add
  | natSub : PureNaturalExternalName ``Nat.sub

/--
Source/compiler admission for pure natural-result externals.

As with the integer family, the relation records only source evaluation and
production compiler facts. It contains no adapted code, Wasm index, physical
word, allocation result, or post-witness.
-/
inductive PureNaturalExternalSupported
    (context : Fir.Wasm.Context) (externals : ExternalImpl) :
    RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
      RuntimeState → Value → Nat → Prop where
  | intro
      (name : Lean.Name) (args : Array (LCNF.Arg .impure))
      (argumentCode : List Fir.Wasm.Instruction)
      (declarationArgumentCode : List Fir.Wasm.Instruction)
      (argumentKinds : Array AbiKind) (semanticArgs : Array Value)
      (target : LCNF.Decl .impure) (value : Nat)
      (valueEq : decl.value = .fap name args)
      (operation : PureNaturalExternalName name)
      (nonempty : args.isEmpty = false)
      (targetFound : context.program.findDecl? name = some target)
      (targetExternal : ∃ metadata, target.value = .extern metadata)
      (valueKind : Fir.Wasm.letValueKind decl = .ok .tobject)
      (argumentsCompiled :
        Fir.Wasm.compileArgs context args =
          .ok (argumentCode, argumentKinds))
      (declarationArgumentsCompiled :
        Fir.Wasm.compileDeclarationArguments context target args =
          .ok (declarationArgumentCode, argumentKinds))
      (argumentsEvaluated :
        evalArgs sourceEnv args = .ok semanticArgs)
      (signature :
        ExternalTypes.signature {
          params := target.params.map (·.type)
          result := target.type } =
            .ok { params := argumentKinds, results := #[.tobject] })
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, .tobject))
      (semanticCalled :
        externals.call (declarationExternalRequest target semanticArgs)
            sourceRuntime =
          .ok (semanticNaturalExternalResponse sourceRuntime value))
      (nextRuntimeEq :
        nextRuntime =
          semanticExternalRuntimeAfter
            (declarationExternalRequest target semanticArgs) sourceRuntime
            (semanticNaturalExternalResponse sourceRuntime value))
      (sourceValueEq :
        sourceValue =
          (semanticNaturalExternalResponse sourceRuntime value).value)
      (stepCostEq : stepCost = naturalAllocationBytes value) :
      PureNaturalExternalSupported context externals sourceRuntime sourceEnv
        decl continuation nextRuntime sourceValue stepCost

/--
Source-facing pure externals returning an unboxed scalar lane. The result kind
is indexed explicitly so admitting a name cannot silently reinterpret an
`i32` as a different scalar width.
-/
inductive PureScalarExternalName :
    Lean.Name → BoxedScalarKind → Prop where
  | intDecLt : PureScalarExternalName ``Int.decLt .uint8
  | natDecEq : PureScalarExternalName ``Nat.decEq .uint8
  | natDecLt : PureScalarExternalName ``Nat.decLt .uint8
  | natDecLe : PureScalarExternalName ``Nat.decLe .uint8

/--
Source/compiler admission for pure nonallocating scalar-result externals.

The semantic scalar determines the exact ABI lane. The zero cost is recorded
as the execution index; all target code, indices, physical operands, and
response witnesses are reconstructed by the compiler theorem.
-/
inductive PureScalarExternalSupported
    (context : Fir.Wasm.Context) (externals : ExternalImpl) :
    RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
      RuntimeState → Value → Nat → Prop where
  | intro
      (name : Lean.Name) (args : Array (LCNF.Arg .impure))
      (argumentCode : List Fir.Wasm.Instruction)
      (declarationArgumentCode : List Fir.Wasm.Instruction)
      (argumentKinds : Array AbiKind) (semanticArgs : Array Value)
      (target : LCNF.Decl .impure) (scalar : BoxedScalar)
      (valueEq : decl.value = .fap name args)
      (operation : PureScalarExternalName name scalar.kind)
      (nonempty : args.isEmpty = false)
      (targetFound : context.program.findDecl? name = some target)
      (targetExternal : ∃ metadata, target.value = .extern metadata)
      (valueKind :
        Fir.Wasm.letValueKind decl = .ok scalar.kind.abiKind)
      (argumentsCompiled :
        Fir.Wasm.compileArgs context args =
          .ok (argumentCode, argumentKinds))
      (declarationArgumentsCompiled :
        Fir.Wasm.compileDeclarationArguments context target args =
          .ok (declarationArgumentCode, argumentKinds))
      (argumentsEvaluated :
        evalArgs sourceEnv args = .ok semanticArgs)
      (signature :
        ExternalTypes.signature {
          params := target.params.map (·.type)
          result := target.type } =
            .ok {
              params := argumentKinds
              results := #[scalar.kind.abiKind] })
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, scalar.kind.abiKind))
      (semanticCalled :
        externals.call (declarationExternalRequest target semanticArgs)
            sourceRuntime =
          .ok (semanticScalarExternalResponse sourceRuntime scalar))
      (nextRuntimeEq :
        nextRuntime =
          semanticExternalRuntimeAfter
            (declarationExternalRequest target semanticArgs) sourceRuntime
            (semanticScalarExternalResponse sourceRuntime scalar))
      (sourceValueEq :
        sourceValue =
          (semanticScalarExternalResponse sourceRuntime scalar).value)
      (stepCostEq : stepCost = 0) :
      PureScalarExternalSupported context externals sourceRuntime sourceEnv
        decl continuation nextRuntime sourceValue stepCost

/-- Current source-facing union of all proved pure external result families. -/
def PureExternalSupported
    (context : Fir.Wasm.Context) (externals : ExternalImpl)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (decl : LCNF.LetDecl .impure) (continuation : LCNF.Code .impure)
    (nextRuntime : RuntimeState) (sourceValue : Value) (stepCost : Nat) : Prop :=
  PureIntegerExternalSupported context externals sourceRuntime sourceEnv decl
      continuation nextRuntime sourceValue stepCost ∨
    PureNaturalExternalSupported context externals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue stepCost ∨
      PureScalarExternalSupported context externals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue stepCost

/-- Every currently admitted pure external is an ordinary validator transfer:
it cannot manufacture a reusable-capacity fact and erases any stale fact
shadowed by its destination. -/
theorem PureExternalSupported.reuseCapacityLetFacts?
    {context : Fir.Wasm.Context} {externals : ExternalImpl}
    {sourceRuntime nextRuntime : RuntimeState} {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure} {continuation : LCNF.Code .impure}
    {sourceValue : Value} {stepCost : Nat}
    (supported :
      PureExternalSupported context externals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue stepCost)
    (facts : ReuseCapacityFacts) :
    reuseCapacityLetFacts? facts decl =
      some (eraseReuseCapacityFact facts decl.fvarId) := by
  rcases supported with integer | natural | scalar
  · cases integer
    unfold Fir.Wasm.reuseCapacityLetFacts?
    split <;> simp_all
  · cases natural
    unfold Fir.Wasm.reuseCapacityLetFacts?
    split <;> simp_all
  · cases scalar
    unfold Fir.Wasm.reuseCapacityLetFacts?
    split <;> simp_all

/--
Static source/compiler admission for a nonempty constructor allocation.
The relation records only source layout bounds and successful symbolic
compilation. Physical arguments, numeric target indices, the concrete address,
and the host step are derived later.
-/
inductive NonemptyConstructorSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (info : LCNF.CtorInfo)
      (args : Array (LCNF.Arg .impure))
      (argumentCode : List Fir.Wasm.Instruction)
      (fieldKinds : Array AbiKind)
      (resultKind : AbiKind)
      (valueEq : decl.value = .ctor info args)
      (tagFits : Fir.Wasm.constructorTagFitsI32 info = true)
      (valueKind : Fir.Wasm.letValueKind decl = .ok resultKind)
      (argumentsCompiled :
        Fir.Wasm.compileArgs context args =
          .ok (argumentCode, fieldKinds))
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, resultKind))
      (operationWellFormed :
        (RuntimeOp.allocCtor info fieldKinds resultKind).abiWellFormed = true)
      (nonempty : ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0))
      (objectFieldsFit : info.size < UInt32.size)
      (usizeFieldsFit : info.usize < UInt32.size)
      (scalarBytesFit : info.ssize < UInt32.size) :
      NonemptyConstructorSupported context decl

/--
The nonallocating literal forms and their exact compiler ABI kind.

The relation is source-facing. Its derived symbolic instruction, Talos
instruction, physical value, and semantic value are functions of this
classification rather than caller-provided translation evidence.
-/
inductive ImmediateLiteralKind : LCNF.LitValue → AbiKind → Type where
  | uint8 (value : UInt8) : ImmediateLiteralKind (.uint8 value) .uint8
  | uint16 (value : UInt16) : ImmediateLiteralKind (.uint16 value) .uint16
  | uint32 (value : UInt32) : ImmediateLiteralKind (.uint32 value) .uint32
  | uint64 (value : UInt64) : ImmediateLiteralKind (.uint64 value) .uint64
  | usize (value : UInt64) (fits : value.toNat < wordModulus) :
      ImmediateLiteralKind (.usize value) .usize

namespace ImmediateLiteralKind

def sourceValue {literal : LCNF.LitValue} {kind : AbiKind} :
    ImmediateLiteralKind literal kind → Value
  | .uint8 value => .scalar (.uint8 value)
  | .uint16 value => .scalar (.uint16 value)
  | .uint32 value => .scalar (.uint32 value)
  | .uint64 value => .scalar (.uint64 value)
  | .usize value _ => .usize value

def symbolicInstruction {literal : LCNF.LitValue} {kind : AbiKind} :
    ImmediateLiteralKind literal kind → Fir.Wasm.Instruction
  | .uint8 value => .i32Const .uint8 (UInt32.ofNat value.toNat)
  | .uint16 value => .i32Const .uint16 (UInt32.ofNat value.toNat)
  | .uint32 value => .i32Const .uint32 value
  | .uint64 value => .i64Const .uint64 value
  | .usize value _ => .i32Const .usize (UInt32.ofNat value.toNat)

def targetInstruction {literal : LCNF.LitValue} {kind : AbiKind} :
    ImmediateLiteralKind literal kind → Wasm.Instruction
  | .uint8 value => .const (UInt32.ofNat value.toNat)
  | .uint16 value => .const (UInt32.ofNat value.toNat)
  | .uint32 value => .const value
  | .uint64 value => .constI64 value
  | .usize value _ => .const (UInt32.ofNat value.toNat)

def physical {literal : LCNF.LitValue} {kind : AbiKind} :
    ImmediateLiteralKind literal kind → Wasm.Value
  | .uint8 value => .i32 (UInt32.ofNat value.toNat)
  | .uint16 value => .i32 (UInt32.ofNat value.toNat)
  | .uint32 value => .i32 value
  | .uint64 value => .i64 value
  | .usize value _ => .i32 (UInt32.ofNat value.toNat)

@[simp] theorem sourceLiteral
    {literal : LCNF.LitValue} {kind : AbiKind}
    (shape : ImmediateLiteralKind literal kind) (runtime : RuntimeState) :
    Fir.LeanIR.Impure.literal runtime literal =
      (runtime, shape.sourceValue) := by
  cases shape <;> simp [sourceValue, Fir.LeanIR.Impure.literal]

theorem physicalRelated
    {literal : LCNF.LitValue} {kind : AbiKind}
    (shape : ImmediateLiteralKind literal kind)
    (witness : RefinementWitness) :
    PhysicalValueRel witness kind shape.physical shape.sourceValue := by
  cases shape with
  | uint8 value =>
      simpa [physical, sourceValue] using
        (PhysicalValueRel.word32
          (ValueRel.uint8
            (witness := witness) (word := Word32.ofUInt8 value) rfl))
  | uint16 value =>
      simpa [physical, sourceValue] using
        (PhysicalValueRel.word32
          (ValueRel.uint16
            (witness := witness) (word := Word32.ofUInt16 value) rfl))
  | uint32 value =>
      simpa [physical, sourceValue] using
        (PhysicalValueRel.word32
          (ValueRel.uint32
            (witness := witness) (word := Word32.ofUInt32 value) rfl))
  | uint64 value =>
      simpa [physical, sourceValue] using
        (PhysicalValueRel.word64
          (ValueRel.uint64 (witness := witness) (value := value)))
  | usize value fits =>
      simpa [physical, sourceValue] using
        (PhysicalValueRel.word32
          (ValueRel.usize
            (witness := witness) (word := ⟨value.toNat, fits⟩)
            (value := value) rfl))

theorem compileLetValue_eq
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {literal : LCNF.LitValue} {kind : AbiKind}
    (shape : ImmediateLiteralKind literal kind)
    (valueEq : decl.value = .lit literal)
    (valueKind : Fir.Wasm.letValueKind decl = .ok kind) :
    Fir.Wasm.compileLetValue context decl =
      .ok [shape.symbolicInstruction] := by
  cases shape <;>
    simp [Fir.Wasm.compileLetValue, valueEq, valueKind,
      AbiKind.acceptsLiteral, Fir.Wasm.literalKind, Fir.Wasm.compileLiteral,
      symbolicInstruction, Bind.bind, Except.bind, pure, Except.pure]

theorem instructions_eq
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {literal : LCNF.LitValue} {kind : AbiKind}
    (shape : ImmediateLiteralKind literal kind) :
    instructions sourceModule sourceFunction labels
        [shape.symbolicInstruction] =
      .ok [shape.targetInstruction] := by
  cases shape <;>
    simp [instructions, instruction, symbolicInstruction, targetInstruction,
      Bind.bind, Except.bind, pure, Except.pure]

theorem wp_let
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {rest : Wasm.Program} {Q : Wasm.Assertion Host}
    {store : Wasm.Store Host} {locals updated : Wasm.Locals}
    {resultIndex : Nat} {tail : List Wasm.Value}
    {literal : LCNF.LitValue} {kind : AbiKind}
    (shape : ImmediateLiteralKind literal kind)
    (targetSet :
      locals.set? resultIndex shape.physical = some updated)
    (continued :
      Wasm.wp module rest Q store { updated with values := tail } hostEnv) :
    Wasm.wp module
      (shape.targetInstruction :: .localSet resultIndex :: rest)
      Q store { locals with values := tail } hostEnv := by
  cases shape with
  | uint8 value =>
      simpa [physical, targetInstruction] using
        wp_i32Const_let (UInt32.ofNat value.toNat) tail targetSet continued
  | uint16 value =>
      simpa [physical, targetInstruction] using
        wp_i32Const_let (UInt32.ofNat value.toNat) tail targetSet continued
  | uint32 value =>
      simpa [physical, targetInstruction] using
        wp_i32Const_let value tail targetSet continued
  | uint64 value =>
      simpa [physical, targetInstruction] using
        wp_i64Const_let value tail targetSet continued
  | usize value _ =>
      simpa [physical, targetInstruction] using
        wp_i32Const_let (UInt32.ofNat value.toNat) tail targetSet continued

end ImmediateLiteralKind

/--
Static admission for a nonallocating integer or `USize` literal.

Only the source literal classification and compiler-selected destination are
recorded. The emitted instruction, physical constant, and semantic result are
derived from `ImmediateLiteralKind`.
-/
inductive ImmediateLiteralSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (literal : LCNF.LitValue) (resultKind : AbiKind)
      (valueEq : decl.value = .lit literal)
      (valueKind : Fir.Wasm.letValueKind decl = .ok resultKind)
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, resultKind))
      (shape : ImmediateLiteralKind literal resultKind) :
      ImmediateLiteralSupported context decl

/--
Static admission for a direct `USize` projection.

The predicate contains only source/compiler typing facts: the object and
destination symbolic locals, the target-independent ABI refinement, and the
selected source slot.  Numeric locals, imports, concrete words, and heap
descriptors remain outputs of compilation and state refinement.
-/
inductive USizeProjectionSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (index : Nat) (objectId : FVarId) (objectKind : AbiKind)
      (valueEq : decl.value = .uproj index objectId)
      (resultKind : Fir.Wasm.letValueKind decl = .ok .usize)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, objectKind))
      (objectRefines : objectKind.refines .tobject = true)
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, .usize)) :
      USizeProjectionSupported context decl

/--
Static admission for a direct object projection.

The selected field's ABI kind is the one additional typing fact that cannot
be recovered from `ConcreteRuntimeRel`: the heap relation proves descriptor
existence and contents, while this source-level condition connects the
compiler-selected result kind to that descriptor. It quantifies over related
source values but contains no target program, numeric slot, import, concrete
read, or chosen descriptor witness.
-/
inductive ObjectProjectionSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (index : Nat) (objectId : FVarId)
      (objectKind resultKind : AbiKind)
      (valueEq : decl.value = .oproj index objectId)
      (valueKind : Fir.Wasm.letValueKind decl = .ok resultKind)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, objectKind))
      (objectRefines : objectKind.refines .tobject = true)
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, resultKind))
      (fieldKindAligned :
        ∀ {sourceEnv : Env} {sourceObject : Value}
            {witness : RefinementWitness} {objectWord : Word32}
            {info : LCNF.CtorInfo} {fieldKinds : Array AbiKind},
          lookup sourceEnv objectId = some sourceObject →
            ValueRel witness .tobject (.word32 objectWord) sourceObject →
            witness.descriptors.lookup? objectWord =
                some (.constructor info fieldKinds) →
              fieldKinds[index]? = some resultKind) :
      ObjectProjectionSupported context decl

/--
Static admission for a direct packed-integer scalar projection.

The final premise is exactly the missing source typing judgment: whenever the
successful semantic read produces a scalar, its constructor agrees with the
compiler-selected result ABI kind. It contains no concrete object word,
numeric local/import, heap read, or target-step witness.
-/
inductive ScalarProjectionSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (width offset : Nat) (objectId : FVarId)
      (objectKind resultKind : AbiKind)
      (valueEq : decl.value = .sproj width offset objectId)
      (valueKind : Fir.Wasm.letValueKind decl = .ok resultKind)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, objectKind))
      (objectRefines : objectKind.refines .tobject = true)
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, resultKind))
      (valueKindAligned :
        ∀ {sourceRuntime : RuntimeState} {sourceEnv : Env}
            {sourceObject : Value} {scalar : ScalarValue},
          lookup sourceEnv objectId = some sourceObject →
            getScalarField sourceRuntime sourceObject width offset =
              .ok (.scalar scalar) →
              ScalarValueKind scalar resultKind) :
      ScalarProjectionSupported context decl

/--
Static admission for typed scalar boxing.

The source annotation, operand local, destination local, and compiler result
kind all agree with one supported `BoxedScalarKind`. Runtime scalar values and
physical lanes are reconstructed from `StateRelated`; no translated program,
numeric index, allocation result, or execution witness is admitted here.
-/
inductive BoxSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (scalarId : FVarId) (kind : BoxedScalarKind) (resultKind : AbiKind)
      (valueEq : decl.value = .box kind.semanticType scalarId)
      (valueKind : Fir.Wasm.letValueKind decl = .ok resultKind)
      (resultKindEq :
        resultKind = Fir.Wasm.boxResultKind kind.semanticType .tobject)
      (scalarCompiled :
        Fir.Wasm.getLocal context scalarId =
          .ok (.localGet scalarId, kind.abiKind))
      (annotationKind :
        Fir.Wasm.checkedAbiKind kind.semanticType = .ok kind.abiKind)
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, resultKind)) :
      BoxSupported context decl

/--
An exact physical scalar relation at a supported boxing kind determines the
canonical concrete scalar payload and lane.
-/
theorem PhysicalValueRel.boxedScalar_of_kind
    {witness : RefinementWitness} {kind : BoxedScalarKind}
    {physical : Wasm.Value} {semantic : Value}
    (related : PhysicalValueRel witness kind.abiKind physical semantic) :
    ∃ scalar : BoxedScalar,
      scalar.kind = kind ∧
        semantic = scalar.semanticValue ∧
          physical = physicalOfLane scalar.lane := by
  cases kind with
  | uint8 =>
      cases related with
      | word32 valueRelated =>
          cases valueRelated with
          | uint8 encoded =>
              refine ⟨.uint8 _, rfl, rfl, ?_⟩
              simp [physicalOfLane, BoxedScalar.lane, Word32.ofUInt8, encoded]
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated
  | uint16 =>
      cases related with
      | word32 valueRelated =>
          cases valueRelated with
          | uint16 encoded =>
              refine ⟨.uint16 _, rfl, rfl, ?_⟩
              simp [physicalOfLane, BoxedScalar.lane, Word32.ofUInt16, encoded]
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated
  | uint32 =>
      cases related with
      | word32 valueRelated =>
          cases valueRelated with
          | uint32 encoded =>
              refine ⟨.uint32 _, rfl, rfl, ?_⟩
              simp [physicalOfLane, BoxedScalar.lane, Word32.ofUInt32, encoded]
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated
  | uint64 =>
      cases related with
      | word32 valueRelated => cases valueRelated
      | word64 valueRelated =>
          cases valueRelated with
          | uint64 =>
              exact ⟨.uint64 _, rfl, rfl, rfl⟩
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated
  | usize =>
      cases related with
      | word32 valueRelated =>
          cases valueRelated with
          | usize encoded =>
              rename_i word value
              have wordLt : word.value < UInt32.size := by
                simpa [wordModulus] using word.isLt
              have eq64 : (UInt32.ofNat word.value).toUInt64 = value := by
                apply UInt64.toNat_inj.mp
                rw [UInt32.toNat_toUInt64, UInt32.toNat_ofNat_of_lt' wordLt,
                  encoded]
              refine ⟨.usize (UInt32.ofNat word.value), rfl, ?_, ?_⟩
              · simp [BoxedScalar.semanticValue, eq64]
              · simp [physicalOfLane, BoxedScalar.lane, Word32.ofUInt32,
                  UInt32.toNat_ofNat_of_lt' wordLt]
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated
  | float32 =>
      cases related with
      | word32 valueRelated => cases valueRelated
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated =>
          cases valueRelated with
          | float32Bits =>
              exact ⟨.float32 _, rfl, rfl, rfl⟩
      | float64Bits valueRelated => cases valueRelated
  | float =>
      cases related with
      | word32 valueRelated => cases valueRelated
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated =>
          cases valueRelated with
          | float64Bits =>
              exact ⟨.float _, rfl, rfl, rfl⟩

/--
Source-state compatibility for typed unboxing.

Tagged objects are structurally representation-polymorphic; the successful
source-unbox premise separately excludes heap-only result kinds such as
`UInt64`. A heap object is compatible when its live semantic box contains a
scalar whose constructor agrees with the requested result kind. This judgment
intentionally mentions no concrete word, descriptor map, memory read, or
target execution witness.
-/
inductive SourceUnboxKindCompatible (runtime : RuntimeState)
    (kind : BoxedScalarKind) : Value → Prop where
  | tagged :
      SourceUnboxKindCompatible runtime kind (.object (.tagged payload))
  | heap
      (storedType : Expr) (scalar : BoxedScalar)
      (found : findCell? runtime.heap location = some cell)
      (live : cell.live = true)
      (objectEq :
        cell.object = .boxed storedType scalar.semanticValue)
      (kindEq : scalar.kind = kind) :
      SourceUnboxKindCompatible runtime kind (.object (.heap location))

/--
Static admission for one successful typed unbox.

The final premise is the source typing boundary omitted by FIR's deliberately
type-erased heap-unbox semantics: a successful source operand must be tagged
or contain a live boxed scalar of the compiler-selected result kind.
-/
inductive UnboxSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (objectId : FVarId) (objectKind : AbiKind)
      (kind : BoxedScalarKind)
      (valueEq : decl.value = .unbox objectId)
      (resultTypeEq : decl.type = kind.semanticType)
      (valueKind : Fir.Wasm.letValueKind decl = .ok kind.abiKind)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, objectKind))
      (objectRefines : objectKind.refines .tobject = true)
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, kind.abiKind))
      (kindCompatible :
        ∀ {sourceRuntime : RuntimeState} {sourceEnv : Env}
            {sourceObject sourceValue : Value},
          lookup sourceEnv objectId = some sourceObject →
            unbox sourceRuntime kind.semanticType sourceObject =
              .ok sourceValue →
            SourceUnboxKindCompatible sourceRuntime kind sourceObject) :
      UnboxSupported context decl

/--
Static admission for a successful `isShared` observation.

The predicate contains only the source declaration and compiler-local typing
facts. Numeric locals/imports, the concrete object word, and target execution
are reconstructed from production output and `StateRelated`.
-/
inductive IsSharedSupported (context : Fir.Wasm.Context) :
    LCNF.LetDecl .impure → Prop where
  | intro
      (objectId : FVarId) (objectKind : AbiKind)
      (valueEq : decl.value = .isShared objectId)
      (valueKind : Fir.Wasm.letValueKind decl = .ok .uint8)
      (objectCompiled :
        Fir.Wasm.getLocal context objectId =
          .ok (.localGet objectId, objectKind))
      (objectRefines : objectKind.refines .tobject = true)
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, .uint8)) :
      IsSharedSupported context decl

/--
Static source/compiler admission for one capacity-validated reuse declaration.

The relation records the authoritative fitting fact, production compiler
equations, representation-width checks, and the provenance-sensitive result
kind condition. It contains no runtime token branch, concrete word/address,
numeric local/import index, allocation result, or execution witness.
-/
inductive ReuseSupported (context : Fir.Wasm.Context)
    (facts : ReuseCapacityFacts) : LCNF.LetDecl .impure → Prop where
  | intro
      (tokenId : FVarId) (info : LCNF.CtorInfo) (updateHeader : Bool)
      (args : Array (LCNF.Arg .impure))
      (argumentCode : List Fir.Wasm.Instruction)
      (fieldKinds : Array AbiKind) (resultKind : AbiKind)
      (evidence : ReuseCapacityEvidence)
      (valueEq : decl.value = .reuse tokenId info updateHeader args)
      (tagFits : Fir.Wasm.constructorTagFitsI32 info = true)
      (nullaryTagFits :
        info.isRef = false →
          info.cidx ≤ Fir.LeanIR.WordSize.bits32.maxTaggedPayload)
      (valueKind : Fir.Wasm.letValueKind decl = .ok resultKind)
      (tokenCompiled :
        Fir.Wasm.getLocal context tokenId =
          .ok (.localGet tokenId, .reuseToken))
      (argumentsCompiled :
        Fir.Wasm.compileArgs context args =
          .ok (argumentCode, fieldKinds))
      (resultCompiled :
        Fir.Wasm.getLocal context decl.fvarId =
          .ok (.localGet decl.fvarId, resultKind))
      (operationWellFormed :
        (RuntimeOp.reuse info updateHeader fieldKinds resultKind).abiWellFormed =
          true)
      (capacityFitting :
        findFittingReuseCapacityEvidence? facts tokenId info = some evidence)
      (resultCompatible :
        evidence = .emptyToken ∨ resultKind = .tobject)
      (objectFieldsFit : info.size < UInt32.size)
      (usizeFieldsFit : info.usize < UInt32.size)
      (scalarBytesFit : info.ssize < UInt32.size) :
      ReuseSupported context facts decl

/--
Source compatibility and the ordinary runtime relation reconstruct every
representation-specific premise of checked concrete unboxing.

For a tagged object, semantic success derives the scalar-kind admission needed
by the concrete reader. For a heap object, the source scalar constructor
identifies the same boxed kind as the live-cell relation, which recovers the
frozen descriptor and checked linear-memory read.
-/
theorem ConcreteRuntimeRel.unboxFacts_of_sourceCompatible
    {concrete : ConcreteRuntimeState}
    {witness : RefinementWitness} {runtime : RuntimeState}
    {word : Word32} {kind : BoxedScalarKind}
    {sourceObject sourceValue : Value}
    (runtimeRelated : ConcreteRuntimeRel concrete witness runtime)
    (objectRelated :
      ValueRel witness .tobject (.word32 word) sourceObject)
    (compatible :
      SourceUnboxKindCompatible runtime kind sourceObject)
    (unboxed :
      unbox runtime kind.semanticType sourceObject = .ok sourceValue) :
    ∃ scalar,
      UnboxObjectRel witness word kind sourceObject ∧
        readBoxedScalar concrete.heap kind word = .ok scalar ∧
        sourceValue = scalar.semanticValue := by
  cases objectRelated with
  | tobject referenceRelated =>
      cases referenceRelated with
      | tagged taggedRelated =>
          cases compatible
          have allowed :=
            BoxedScalarKind.allowsTaggedRepresentation_of_unbox_tagged_eq_ok
              runtime kind _ sourceValue unboxed
          obtain ⟨concreteRead, semanticRead, _⟩ :=
            runtimeRelated.heap.readBoxedScalar_tagged_refines
              taggedRelated kind allowed
          exact ⟨BoxedScalar.ofPayload kind _, .tagged taggedRelated,
            concreteRead, Except.ok.inj (unboxed.symm.trans semanticRead)⟩
      | heap heapRelated =>
          cases compatible with
          | heap storedType scalar found live compatibleObjectEq
              compatibleKindEq =>
              cases heapRelated with
              | mapped mapped =>
                  obtain ⟨actualCell, actualFound, cellRelated⟩ :=
                    runtimeRelated.heap.concreteToSemantic _ _ mapped
                  rw [found] at actualFound
                  injection actualFound with cellEq
                  subst actualCell
                  cases cellRelated with
                  | dead semanticCount semanticDead descriptor deadRelated =>
                      simp_all
                  | live liveRelated =>
                      cases liveRelated with
                      | constructor descriptor objectEq objectRelated
                          headerRead headerKind refCount persistent cellLive =>
                          rw [compatibleObjectEq] at objectEq
                          contradiction
                      | @boxed actualKind actualScalar header cell descriptor
                          objectEq boxedRelated refCount persistent cellLive =>
                          have boxedEq :
                              HeapObject.boxed actualKind.semanticType
                                  actualScalar.semanticValue =
                                HeapObject.boxed storedType
                                  scalar.semanticValue :=
                            objectEq.symm.trans compatibleObjectEq
                          have scalarValueEq :
                              actualScalar.semanticValue =
                                scalar.semanticValue :=
                            (HeapObject.boxed.inj boxedEq).2
                          have actualKindEq :
                              actualScalar.kind = scalar.kind := by
                            cases actualScalar <;> cases scalar <;>
                              simp_all [BoxedScalar.semanticValue,
                                BoxedScalar.kind]
                          have descriptorKindEq :
                              actualKind = kind := by
                            exact boxedRelated.scalarKind.symm.trans
                              (actualKindEq.trans compatibleKindEq)
                          subst actualKind
                          obtain ⟨decoded, concreteRead, valueEq, _⟩ :=
                            runtimeRelated.heap.readBoxedScalar_heap_refines
                              mapped descriptor unboxed
                          exact ⟨decoded, .heap (.mapped mapped) descriptor,
                            concreteRead, valueEq⟩
                      | natural descriptor objectEq _ refCount persistent
                          cellLive =>
                          rw [compatibleObjectEq] at objectEq
                          contradiction
                      | integer descriptor objectEq objectRelated refCount
                          persistent cellLive =>
                          rw [compatibleObjectEq] at objectEq
                          contradiction
                      | string descriptor objectEq objectRelated refCount
                          persistent cellLive =>
                          rw [compatibleObjectEq] at objectEq
                          contradiction
                      | array descriptor objectEq objectRelated refCount
                          persistent cellLive =>
                          rw [compatibleObjectEq] at objectEq
                          contradiction
                      | closure closureRelated =>
                          obtain ⟨function, arity, captures, objectEq⟩ :=
                            closureRelated.objectEq
                          rw [compatibleObjectEq] at objectEq
                          contradiction

/-- Direct source `let` evaluation is deterministic at fixed source state,
environment, and declaration. -/
theorem SourceLetResult.deterministic
    {context : Fir.Wasm.Context}
    {sourceRuntime leftRuntime rightRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {leftValue rightValue : Value}
    (left :
      SourceLetResult context sourceRuntime sourceEnv decl leftRuntime
        leftValue)
    (right :
      SourceLetResult context sourceRuntime sourceEnv decl rightRuntime
        rightValue) :
    leftRuntime = rightRuntime ∧ leftValue = rightValue := by
  simp only [SourceLetResult] at left right
  rw [left] at right
  have pairEq :
      (leftRuntime, LetAction.value leftValue) =
        (rightRuntime, LetAction.value rightValue) :=
    Except.ok.inj right
  exact ⟨congrArg Prod.fst pairEq,
    LetAction.value.inj (congrArg Prod.snd pairEq)⟩

/-- Invert a successful source constructor `let` into the exact evaluated
semantic argument array and source allocation step. -/
theorem sourceLetResult_constructor_eq
    {context : Fir.Wasm.Context}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {sourceValue : Value}
    {info : LCNF.CtorInfo}
    {args : Array (LCNF.Arg .impure)}
    (valueEq : decl.value = .ctor info args)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue) :
    ∃ semanticArgs,
      evalArgs sourceEnv args = .ok semanticArgs ∧
        allocCtor sourceRuntime info semanticArgs =
          .ok (nextRuntime, sourceValue) := by
  simp only [SourceLetResult, evalLetValue, valueEq] at sourceStep
  cases evaluated : evalArgs sourceEnv args with
  | error fault =>
      rw [evaluated] at sourceStep
      contradiction
  | ok semanticArgs =>
      rw [evaluated] at sourceStep
      simp only [Bind.bind, Except.bind] at sourceStep
      cases allocated : allocCtor sourceRuntime info semanticArgs with
      | error fault =>
          rw [allocated] at sourceStep
          contradiction
      | ok result =>
          rw [allocated] at sourceStep
          rcases result with ⟨actualRuntime, actualValue⟩
          change
            Except.ok (actualRuntime, LetAction.value actualValue) =
              Except.ok (nextRuntime, LetAction.value sourceValue)
            at sourceStep
          have pairEq :
              (actualRuntime, LetAction.value actualValue) =
                (nextRuntime, LetAction.value sourceValue) :=
            Except.ok.inj sourceStep
          have runtimeEq : actualRuntime = nextRuntime :=
            congrArg Prod.fst pairEq
          have valueEq' : actualValue = sourceValue :=
            LetAction.value.inj (congrArg Prod.snd pairEq)
          subst actualRuntime
          subst actualValue
          exact ⟨semanticArgs, rfl, allocated⟩

/-- Every successful absolute-slot `USize` read produces an unboxed word. -/
theorem getUSizeSlot_ok_eq_usize
    {runtime : RuntimeState} {object result : Value} {slot : Nat}
    (read : getUSizeSlot runtime object slot = .ok result) :
    ∃ word, result = .usize word := by
  unfold getUSizeSlot at read
  generalize constructorEq :
    getConstructor runtime object = constructorResult at read
  cases constructorResult with
  | error fault =>
      simp [Bind.bind, Except.bind] at read
  | ok constructor =>
      obtain ⟨location, cell, value⟩ := constructor
      simp only [Bind.bind, Except.bind] at read
      by_cases bounded : value.objectFields.size ≤ slot
      · rw [if_pos bounded] at read
        generalize fieldEq :
          value.usizeFields[slot - value.objectFields.size]? = fieldResult
            at read
        cases fieldResult with
        | none =>
            simp at read
        | some word =>
            simp [Pure.pure, Except.pure] at read
            cases read
            exact ⟨word, rfl⟩
      · rw [if_neg bounded] at read
        contradiction

/--
Invert a successful source `USize` projection without introducing a separate
evaluation certificate.
-/
theorem sourceLetResult_usizeProjection_eq
    {context : Fir.Wasm.Context}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {sourceValue : Value}
    {index : Nat} {objectId : FVarId}
    (valueEq : decl.value = .uproj index objectId)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue) :
    ∃ sourceObject value,
      nextRuntime = sourceRuntime ∧
        sourceValue = .usize value ∧
        lookup sourceEnv objectId = some sourceObject ∧
        getUSizeSlot sourceRuntime sourceObject index = .ok (.usize value) := by
  unfold SourceLetResult at sourceStep
  simp only [evalLetValue, valueEq] at sourceStep
  cases sourceLookup : lookup sourceEnv objectId with
  | none =>
      have lookupFailed :
          lookupValue sourceEnv objectId = .error (.unknownVar objectId) := by
        simp [lookupValue, sourceLookup]
      rw [lookupFailed] at sourceStep
      contradiction
  | some sourceObject =>
      have lookupSucceeded :
          lookupValue sourceEnv objectId = .ok sourceObject := by
        simp [lookupValue, sourceLookup]
      rw [lookupSucceeded] at sourceStep
      simp only [Bind.bind, Except.bind] at sourceStep
      cases projected : getUSizeSlot sourceRuntime sourceObject index with
      | error fault =>
          rw [projected] at sourceStep
          contradiction
      | ok projectedValue =>
          rw [projected] at sourceStep
          have pairEq :
              (sourceRuntime, LetAction.value projectedValue) =
                (nextRuntime, LetAction.value sourceValue) := by
            exact Except.ok.inj sourceStep
          have runtimeEq : sourceRuntime = nextRuntime :=
            congrArg Prod.fst pairEq
          have valueEq' : projectedValue = sourceValue := by
            exact LetAction.value.inj (congrArg Prod.snd pairEq)
          subst sourceValue
          obtain ⟨value, resultEq⟩ := getUSizeSlot_ok_eq_usize projected
          subst projectedValue
          exact ⟨sourceObject, value, runtimeEq.symm, rfl, rfl, projected⟩

/--
Invert a successful source object projection to its environment lookup and
semantic field read.
-/
theorem sourceLetResult_objectProjection_eq
    {context : Fir.Wasm.Context}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {sourceValue : Value}
    {index : Nat} {objectId : FVarId}
    (valueEq : decl.value = .oproj index objectId)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue) :
    ∃ sourceObject,
      nextRuntime = sourceRuntime ∧
        lookup sourceEnv objectId = some sourceObject ∧
        getObjectField sourceRuntime sourceObject index = .ok sourceValue := by
  unfold SourceLetResult at sourceStep
  simp only [evalLetValue, valueEq] at sourceStep
  cases sourceLookup : lookup sourceEnv objectId with
  | none =>
      have lookupFailed :
          lookupValue sourceEnv objectId = .error (.unknownVar objectId) := by
        simp [lookupValue, sourceLookup]
      rw [lookupFailed] at sourceStep
      contradiction
  | some sourceObject =>
      have lookupSucceeded :
          lookupValue sourceEnv objectId = .ok sourceObject := by
        simp [lookupValue, sourceLookup]
      rw [lookupSucceeded] at sourceStep
      simp only [Bind.bind, Except.bind] at sourceStep
      cases projected : getObjectField sourceRuntime sourceObject index with
      | error fault =>
          rw [projected] at sourceStep
          contradiction
      | ok projectedValue =>
          rw [projected] at sourceStep
          have pairEq :
              (sourceRuntime, LetAction.value projectedValue) =
                (nextRuntime, LetAction.value sourceValue) :=
            Except.ok.inj sourceStep
          have runtimeEq : sourceRuntime = nextRuntime :=
            congrArg Prod.fst pairEq
          have valueEq' : projectedValue = sourceValue :=
            LetAction.value.inj (congrArg Prod.snd pairEq)
          subst projectedValue
          exact ⟨sourceObject, runtimeEq.symm, rfl, projected⟩

/-- Every successful packed-scalar read returns an unboxed scalar value. -/
theorem getScalarField_ok_eq_scalar
    {runtime : RuntimeState} {object result : Value}
    {width offset : Nat}
    (read : getScalarField runtime object width offset = .ok result) :
    ∃ scalar, result = .scalar scalar := by
  unfold getScalarField at read
  generalize constructorEq :
    getConstructor runtime object = constructorResult at read
  cases constructorResult with
  | error fault =>
      simp [Bind.bind, Except.bind] at read
  | ok constructor =>
      obtain ⟨location, cell, value⟩ := constructor
      simp only [Bind.bind, Except.bind] at read
      generalize fieldEq :
        value.scalarFields.find? (fun field =>
          field.width == width && field.offset == offset) = fieldResult
          at read
      cases fieldResult with
      | none =>
          simp at read
      | some field =>
          simp [Pure.pure, Except.pure] at read
          cases read
          exact ⟨field.value, rfl⟩

/--
Invert a successful source scalar projection to its object lookup, scalar
constructor, and exact semantic field read.
-/
theorem sourceLetResult_scalarProjection_eq
    {context : Fir.Wasm.Context}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {sourceValue : Value}
    {width offset : Nat} {objectId : FVarId}
    (valueEq : decl.value = .sproj width offset objectId)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue) :
    ∃ sourceObject scalar,
      nextRuntime = sourceRuntime ∧
        sourceValue = .scalar scalar ∧
        lookup sourceEnv objectId = some sourceObject ∧
        getScalarField sourceRuntime sourceObject width offset =
          .ok (.scalar scalar) := by
  unfold SourceLetResult at sourceStep
  simp only [evalLetValue, valueEq] at sourceStep
  cases sourceLookup : lookup sourceEnv objectId with
  | none =>
      have lookupFailed :
          lookupValue sourceEnv objectId = .error (.unknownVar objectId) := by
        simp [lookupValue, sourceLookup]
      rw [lookupFailed] at sourceStep
      contradiction
  | some sourceObject =>
      have lookupSucceeded :
          lookupValue sourceEnv objectId = .ok sourceObject := by
        simp [lookupValue, sourceLookup]
      rw [lookupSucceeded] at sourceStep
      simp only [Bind.bind, Except.bind] at sourceStep
      cases projected : getScalarField sourceRuntime sourceObject width offset with
      | error fault =>
          rw [projected] at sourceStep
          contradiction
      | ok projectedValue =>
          rw [projected] at sourceStep
          have pairEq :
              (sourceRuntime, LetAction.value projectedValue) =
                (nextRuntime, LetAction.value sourceValue) :=
            Except.ok.inj sourceStep
          have runtimeEq : sourceRuntime = nextRuntime :=
            congrArg Prod.fst pairEq
          have valueEq' : projectedValue = sourceValue :=
            LetAction.value.inj (congrArg Prod.snd pairEq)
          subst sourceValue
          obtain ⟨scalar, resultEq⟩ :=
            getScalarField_ok_eq_scalar projected
          subst projectedValue
          exact ⟨sourceObject, scalar, runtimeEq.symm, rfl, rfl, projected⟩

/--
Invert a successful typed-unbox declaration to its source object lookup and
canonical scalar-kind operation. No concrete representation evidence is
introduced.
-/
theorem sourceLetResult_unbox_eq
    {context : Fir.Wasm.Context}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {sourceValue : Value}
    {objectId : FVarId} {kind : BoxedScalarKind}
    (valueEq : decl.value = .unbox objectId)
    (resultTypeEq : decl.type = kind.semanticType)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue) :
    ∃ sourceObject,
      nextRuntime = sourceRuntime ∧
        lookup sourceEnv objectId = some sourceObject ∧
        unbox sourceRuntime kind.semanticType sourceObject =
          .ok sourceValue := by
  unfold SourceLetResult at sourceStep
  simp only [evalLetValue, valueEq] at sourceStep
  cases sourceLookup : lookup sourceEnv objectId with
  | none =>
      have lookupFailed :
          lookupValue sourceEnv objectId = .error (.unknownVar objectId) := by
        simp [lookupValue, sourceLookup]
      rw [lookupFailed] at sourceStep
      contradiction
  | some sourceObject =>
      have lookupSucceeded :
          lookupValue sourceEnv objectId = .ok sourceObject := by
        simp [lookupValue, sourceLookup]
      rw [lookupSucceeded, resultTypeEq] at sourceStep
      simp only [Bind.bind, Except.bind] at sourceStep
      cases evaluated :
          unbox sourceRuntime kind.semanticType sourceObject with
      | error fault =>
          rw [evaluated] at sourceStep
          contradiction
      | ok actualValue =>
          rw [evaluated] at sourceStep
          have pairEq :
              (sourceRuntime, LetAction.value actualValue) =
                (nextRuntime, LetAction.value sourceValue) :=
            Except.ok.inj sourceStep
          have runtimeEq : sourceRuntime = nextRuntime :=
            congrArg Prod.fst pairEq
          have valueEq' : actualValue = sourceValue :=
            LetAction.value.inj (congrArg Prod.snd pairEq)
          subst actualValue
          exact ⟨sourceObject, runtimeEq.symm, rfl, evaluated⟩

/--
Invert a successful boxing declaration to the source scalar lookup and
semantic boxing step. This is source evaluation inversion only.
-/
theorem sourceLetResult_box_eq
    {context : Fir.Wasm.Context}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {sourceValue : Value}
    {scalarId : FVarId} {kind : BoxedScalarKind}
    (valueEq : decl.value = .box kind.semanticType scalarId)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue) :
    ∃ sourceScalar,
      lookup sourceEnv scalarId = some sourceScalar ∧
        box sourceRuntime kind.semanticType sourceScalar =
          .ok (nextRuntime, sourceValue) := by
  unfold SourceLetResult at sourceStep
  simp only [evalLetValue, valueEq] at sourceStep
  cases sourceLookup : lookup sourceEnv scalarId with
  | none =>
      have lookupFailed :
          lookupValue sourceEnv scalarId = .error (.unknownVar scalarId) := by
        simp [lookupValue, sourceLookup]
      rw [lookupFailed] at sourceStep
      contradiction
  | some sourceScalar =>
      have lookupSucceeded :
          lookupValue sourceEnv scalarId = .ok sourceScalar := by
        simp [lookupValue, sourceLookup]
      rw [lookupSucceeded] at sourceStep
      simp only [Bind.bind, Except.bind] at sourceStep
      cases evaluated :
          box sourceRuntime kind.semanticType sourceScalar with
      | error fault =>
          rw [evaluated] at sourceStep
          contradiction
      | ok result =>
          rw [evaluated] at sourceStep
          have pairEq :
              (result.1, LetAction.value result.2) =
                (nextRuntime, LetAction.value sourceValue) :=
            Except.ok.inj sourceStep
          have runtimeEq : result.1 = nextRuntime :=
            congrArg Prod.fst pairEq
          have valueEq' : result.2 = sourceValue :=
            LetAction.value.inj (congrArg Prod.snd pairEq)
          subst nextRuntime
          subst sourceValue
          exact ⟨sourceScalar, rfl, evaluated⟩

/--
Invert a successful reuse declaration to the exact source token, evaluated
field array, and semantic reuse step. No concrete representation or token
branch is selected by this source-evaluation fact.
-/
theorem sourceLetResult_reuse_eq
    {context : Fir.Wasm.Context}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {sourceValue : Value}
    {tokenId : FVarId} {info : LCNF.CtorInfo}
    {updateHeader : Bool} {args : Array (LCNF.Arg .impure)}
    (valueEq : decl.value = .reuse tokenId info updateHeader args)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue) :
    ∃ sourceToken semanticFields,
      lookup sourceEnv tokenId = some sourceToken ∧
        evalArgs sourceEnv args = .ok semanticFields ∧
        reuse sourceRuntime sourceToken info updateHeader semanticFields =
          .ok (nextRuntime, sourceValue) := by
  simp only [SourceLetResult, evalLetValue, valueEq] at sourceStep
  cases tokenLookup : lookup sourceEnv tokenId with
  | none =>
      have lookupFailed :
          lookupValue sourceEnv tokenId = .error (.unknownVar tokenId) := by
        simp [lookupValue, tokenLookup]
      rw [lookupFailed] at sourceStep
      contradiction
  | some sourceToken =>
      have lookupSucceeded :
          lookupValue sourceEnv tokenId = .ok sourceToken := by
        simp [lookupValue, tokenLookup]
      rw [lookupSucceeded] at sourceStep
      simp only [Bind.bind, Except.bind] at sourceStep
      cases evaluated : evalArgs sourceEnv args with
      | error fault =>
          rw [evaluated] at sourceStep
          contradiction
      | ok semanticFields =>
          rw [evaluated] at sourceStep
          simp only [Bind.bind, Except.bind] at sourceStep
          cases reused :
              reuse sourceRuntime sourceToken info updateHeader semanticFields
          with
          | error fault =>
              rw [reused] at sourceStep
              contradiction
          | ok result =>
              rw [reused] at sourceStep
              rcases result with ⟨actualRuntime, actualValue⟩
              change
                Except.ok (actualRuntime, LetAction.value actualValue) =
                  Except.ok (nextRuntime, LetAction.value sourceValue)
                at sourceStep
              have pairEq :
                  (actualRuntime, LetAction.value actualValue) =
                    (nextRuntime, LetAction.value sourceValue) :=
                Except.ok.inj sourceStep
              have runtimeEq : actualRuntime = nextRuntime :=
                congrArg Prod.fst pairEq
              have valueEq' : actualValue = sourceValue :=
                LetAction.value.inj (congrArg Prod.snd pairEq)
              subst actualRuntime
              subst actualValue
              exact ⟨sourceToken, semanticFields, rfl, rfl, reused⟩

/-- Every successful sharing observation returns the direct `UInt8` lane. -/
theorem isShared_ok_eq_uint8
    {runtime : RuntimeState} {object result : Value}
    (evaluated : isShared runtime object = .ok result) :
    ∃ shared, result = .scalar (.uint8 shared) := by
  cases object with
  | object reference =>
      cases reference with
      | tagged payload =>
          simp [isShared] at evaluated
          exact ⟨1, evaluated.symm⟩
      | heap location =>
          simp only [isShared, Bind.bind, Except.bind] at evaluated
          cases liveResult : getLiveCell runtime location with
          | error fault =>
              rw [liveResult] at evaluated
              contradiction
          | ok cell =>
              rw [liveResult] at evaluated
              injection evaluated with resultEq
              exact ⟨if cell.persistent || cell.rc != 1 then 1 else 0,
                resultEq.symm⟩
  | _ =>
      simp [isShared] at evaluated

/--
Invert a successful source `isShared` declaration without introducing an
operation certificate.
-/
theorem sourceLetResult_isShared_eq
    {context : Fir.Wasm.Context}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {sourceValue : Value}
    {objectId : FVarId}
    (valueEq : decl.value = .isShared objectId)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue) :
    ∃ sourceObject shared,
      nextRuntime = sourceRuntime ∧
        sourceValue = .scalar (.uint8 shared) ∧
        lookup sourceEnv objectId = some sourceObject ∧
        isShared sourceRuntime sourceObject =
          .ok (.scalar (.uint8 shared)) := by
  unfold SourceLetResult at sourceStep
  simp only [evalLetValue, valueEq] at sourceStep
  cases sourceLookup : lookup sourceEnv objectId with
  | none =>
      have lookupFailed :
          lookupValue sourceEnv objectId = .error (.unknownVar objectId) := by
        simp [lookupValue, sourceLookup]
      rw [lookupFailed] at sourceStep
      contradiction
  | some sourceObject =>
      have lookupSucceeded :
          lookupValue sourceEnv objectId = .ok sourceObject := by
        simp [lookupValue, sourceLookup]
      rw [lookupSucceeded] at sourceStep
      simp only [Bind.bind, Except.bind] at sourceStep
      cases evaluated : isShared sourceRuntime sourceObject with
      | error fault =>
          rw [evaluated] at sourceStep
          contradiction
      | ok actualValue =>
          rw [evaluated] at sourceStep
          have pairEq :
              (sourceRuntime, LetAction.value actualValue) =
                (nextRuntime, LetAction.value sourceValue) :=
            Except.ok.inj sourceStep
          have runtimeEq : sourceRuntime = nextRuntime :=
            congrArg Prod.fst pairEq
          have valueEq' : actualValue = sourceValue :=
            LetAction.value.inj (congrArg Prod.snd pairEq)
          subst sourceValue
          obtain ⟨shared, resultEq⟩ :=
            isShared_ok_eq_uint8 evaluated
          subst actualValue
          exact ⟨sourceObject, shared, runtimeEq.symm, rfl, rfl, evaluated⟩

/--
Invert a successful nonallocating literal source step. The literal
classification fixes both its unchanged runtime and exact semantic value.
-/
theorem sourceLetResult_immediateLiteral_eq
    {context : Fir.Wasm.Context}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {sourceValue : Value}
    {literal : LCNF.LitValue} {kind : AbiKind}
    (shape : ImmediateLiteralKind literal kind)
    (valueEq : decl.value = .lit literal)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue) :
    nextRuntime = sourceRuntime ∧ sourceValue = shape.sourceValue := by
  unfold SourceLetResult at sourceStep
  simp only [evalLetValue, valueEq] at sourceStep
  rw [shape.sourceLiteral] at sourceStep
  change
    Except.ok (sourceRuntime, LetAction.value shape.sourceValue) =
      Except.ok (nextRuntime, LetAction.value sourceValue)
    at sourceStep
  have pairEq :
      (sourceRuntime, LetAction.value shape.sourceValue) =
        (nextRuntime, LetAction.value sourceValue) :=
    Except.ok.inj sourceStep
  exact ⟨(congrArg Prod.fst pairEq).symm,
    LetAction.value.inj (congrArg Prod.snd pairEq).symm⟩

/--
The concrete frame has exactly the parameter and local capacity allocated for
the selected symbolic function.  Runtime and witness components are ignored:
this is a threaded resource invariant, separate from semantic state
refinement.
-/
def ConcreteLocalFrameAligned
    (sourceFunction : Fir.Wasm.Function)
    (_sourceRuntime : RuntimeState) (_sourceEnv : Env)
    (_targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (_witness : RefinementWitness) : Prop :=
  targetLocals.params.length = sourceFunction.params.size ∧
    targetLocals.locals.length = sourceFunction.locals.size

/--
The structural allocating invariant: exact compiler-local frame shape paired
with the remaining source-path wasm32 address-space budget.
-/
def ConcreteBudgetedLocalFrame
    (sourceFunction : Fir.Wasm.Function)
    (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (witness : RefinementWitness) : Prop :=
  ConcreteLocalFrameAligned sourceFunction sourceRuntime sourceEnv targetStore
      targetLocals witness ∧
    targetStore.host.runtime.heap.AddressSpaceBudget remainingBytes

/--
Budgeted local-frame invariant for pure integer external spines. In addition
to the ordinary frame and heap budget, the currently installed concrete
external implementation satisfies the reusable integer-result family law.
`replaceRuntime` preserves that implementation field.
-/
def ConcreteBudgetedIntegerExternalFrame
    (sourceFunction : Fir.Wasm.Function) (externals : ExternalImpl)
    (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (witness : RefinementWitness) : Prop :=
  ConcreteBudgetedLocalFrame sourceFunction remainingBytes sourceRuntime
      sourceEnv targetStore targetLocals witness ∧
    targetStore.host.externals.IntegerResultRefines externals

/--
Budgeted local-frame invariant for pure natural-result external spines. The
natural implementation law is representation-polymorphic, so the threaded
witness may remain unchanged for an immediate or bind a fresh heap location
for a limb-object result after each call.
-/
def ConcreteBudgetedNaturalExternalFrame
    (sourceFunction : Fir.Wasm.Function) (externals : ExternalImpl)
    (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (witness : RefinementWitness) : Prop :=
  ConcreteBudgetedLocalFrame sourceFunction remainingBytes sourceRuntime
      sourceEnv targetStore targetLocals witness ∧
    FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
      targetStore.host.externals externals

/--
Budgeted local-frame invariant for nonallocating scalar-result external
spines. The heap budget is unchanged by each scalar call, while the installed
implementation law is threaded across surrounding direct operations.
-/
def ConcreteBudgetedScalarExternalFrame
    (sourceFunction : Fir.Wasm.Function) (externals : ExternalImpl)
    (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (witness : RefinementWitness) : Prop :=
  ConcreteBudgetedLocalFrame sourceFunction remainingBytes sourceRuntime
      sourceEnv targetStore targetLocals witness ∧
    FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
      targetStore.host.externals externals

/--
One structural invariant for spines that mix every currently proved pure
external result family. The heap budget and local frame are shared; each
installed-handler law is retained independently.
-/
def ConcreteBudgetedPureExternalFrame
    (sourceFunction : Fir.Wasm.Function) (externals : ExternalImpl)
    (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (witness : RefinementWitness) : Prop :=
  ConcreteBudgetedLocalFrame sourceFunction remainingBytes sourceRuntime
      sourceEnv targetStore targetLocals witness ∧
    targetStore.host.externals.IntegerResultRefines externals ∧
    FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
      targetStore.host.externals externals ∧
    FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
      targetStore.host.externals externals

theorem ConcreteLocalFrameAligned.validIndex
    {sourceFunction : Fir.Wasm.Function}
    {sourceRuntime : RuntimeState} {sourceEnv : Env}
    {targetStore : Wasm.Store Host} {targetLocals : Wasm.Locals}
    {witness : RefinementWitness} {fvar : FVarId} {index : Nat}
    (aligned :
      ConcreteLocalFrameAligned sourceFunction sourceRuntime sourceEnv
        targetStore targetLocals witness)
    (found :
      findFVar? (functionBindings sourceFunction) fvar = some index) :
    (index < targetLocals.params.length + targetLocals.locals.length) := by
  have bounded := FirTalos.Correctness.findFVar?_lt_length found
  simp only [functionBindings, List.length_append, Array.length_toList] at bounded
  simpa [ConcreteLocalFrameAligned, aligned.1,
    aligned.2] using bounded

/-- A checked destination write preserves the exact concrete frame shape. -/
theorem ConcreteLocalFrameAligned.set?
    {sourceFunction : Fir.Wasm.Function}
    {sourceRuntime nextRuntime : RuntimeState} {sourceEnv nextEnv : Env}
    {targetStore nextStore : Wasm.Store Host}
    {targetLocals : Wasm.Locals}
    {witness nextWitness : RefinementWitness} {fvar : FVarId} {index : Nat}
    {physical : Wasm.Value}
    (aligned :
      ConcreteLocalFrameAligned sourceFunction sourceRuntime sourceEnv
        targetStore targetLocals witness)
    (found :
      findFVar? (functionBindings sourceFunction) fvar = some index) :
    ∃ updated,
      targetLocals.set? index physical = some updated ∧
        ConcreteLocalFrameAligned sourceFunction nextRuntime nextEnv nextStore
          updated nextWitness := by
  obtain ⟨updated, targetSet⟩ :=
    FirTalos.Correctness.locals_set?_exists
      (locals := targetLocals)
      (aligned.validIndex found)
  have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
  exact ⟨updated, targetSet,
    ⟨lengths.1.trans aligned.1, lengths.2.trans aligned.2⟩⟩

/--
The uniform runtime condition needed by the structural direct-`let` proof.

For every successful direct source value accepted by the production compiler
and adapter, the concrete runtime must implement the same step and establish
the related continuation state.  This property contains no target program or
per-source translation derivation: `valueCode`, `targetValue`, and
`resultIndex` are universally quantified outputs of the executable pipeline.
The operation-specific W6 refinement theorems discharge its cases.
-/
def DirectLetRuntimeRefines
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (Supported : LCNF.LetDecl .impure → Prop)
    (Invariant :
      RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop) : Prop :=
  ∀ {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex : Nat}
      {witness : RefinementWitness},
    Supported decl →
      Invariant sourceRuntime sourceEnv targetStore targetLocals witness →
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue →
      StateRelated sourceFunction sourceRuntime sourceEnv targetStore
        targetLocals witness →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness,
        LetStepSimulates context sourceFunction module hostEnv decl targetValue
          sourceRuntime nextRuntime sourceEnv sourceValue targetStore nextStore
          targetLocals nextLocals resultIndex witness nextWitness ∧
        Invariant nextRuntime (bind sourceEnv decl.fvarId sourceValue)
          nextStore nextLocals nextWitness

/--
Resource-indexed direct-`let` runtime law.

`letCost` assigns a source-level reservation to each admitted declaration.
`Invariant remainingBytes ...` describes the concrete resources available
before a step. The runtime implementation consumes at most the declaration's
reservation, advances the logical index by that reservation, preserves the
installed external implementation and the two immutable closure-descriptor
tables, and establishes the invariant at the residual index. Exact-cost
families consume the same physical extent; a conservative family may return
unused physical headroom by budget weakening. These preservation facts are
properties of the generated direct helper, not source/target certificates;
they let later external calls and recursive ownership effects rely on stable
concrete metadata.
-/
def DirectLetRuntimeRefinesWithCost
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (Supported : LCNF.LetDecl .impure → Prop)
    (letCost : LCNF.LetDecl .impure → Nat)
    (Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop) : Prop :=
  ∀ {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex remainingBytes : Nat}
      {witness : RefinementWitness},
    Supported decl →
      letCost decl ≤ remainingBytes →
      Invariant remainingBytes sourceRuntime sourceEnv targetStore targetLocals
        witness →
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue →
      StateRelated sourceFunction sourceRuntime sourceEnv targetStore
        targetLocals witness →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness,
        LetStepSimulates context sourceFunction module hostEnv decl targetValue
          sourceRuntime nextRuntime sourceEnv sourceValue targetStore nextStore
          targetLocals nextLocals resultIndex witness nextWitness ∧
        nextStore.host.externals = targetStore.host.externals ∧
          nextStore.host.closureDescriptors =
              targetStore.host.closureDescriptors ∧
            nextWitness.closureDescriptors = witness.closureDescriptors ∧
              Invariant (remainingBytes - letCost decl) nextRuntime
                (bind sourceEnv decl.fvarId sourceValue) nextStore nextLocals
                nextWitness

/--
Resource-indexed external-`let` runtime law.

Unlike a direct declaration, a pure external may allocate a result whose size
depends on the actual source response. `ExternalSupported` therefore carries
the step cost as an execution index. The law still inverts and executes the
production compiler/adapter prefix; it does not accept target instructions,
numeric indices, or a per-program simulation certificate.
-/
def ExternalLetRuntimeRefinesWithCost
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (externals : ExternalImpl)
    (ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop)
    (Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop) : Prop :=
  ∀ {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {continuation : LCNF.Code .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex remainingBytes stepCost : Nat}
      {witness : RefinementWitness},
    ExternalSupported sourceRuntime sourceEnv decl continuation nextRuntime
        sourceValue stepCost →
      stepCost ≤ remainingBytes →
      Invariant remainingBytes sourceRuntime sourceEnv targetStore targetLocals
        witness →
      SourceExternalLetResult context externals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue →
      StateRelated sourceFunction sourceRuntime sourceEnv targetStore
        targetLocals witness →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness,
        ExternalLetStepSimulates context sourceFunction module hostEnv externals
          decl continuation targetValue sourceRuntime nextRuntime sourceEnv
          sourceValue targetStore nextStore targetLocals nextLocals resultIndex
          witness nextWitness ∧
        nextStore.host.externals = targetStore.host.externals ∧
          nextStore.host.closureDescriptors =
              targetStore.host.closureDescriptors ∧
            nextWitness.closureDescriptors = witness.closureDescriptors ∧
              Invariant (remainingBytes - stepCost) nextRuntime
                (bind sourceEnv decl.fvarId sourceValue) nextStore nextLocals
                nextWitness

/--
Agreement between the concrete host's immutable closure tables and the
tables carried by the refinement witness.

Descriptor agreement was historically threaded on its own.  Closure
dispatch uses the same immutable-state discipline, so the program invariant
records both tables together.
-/
structure ClosureTablesAgree
    (store : Wasm.Store Host)
    (witness : RefinementWitness) : Prop where
  dispatch :
    witness.closureDispatch = store.host.closureDispatch
  descriptors :
    store.host.closureDescriptors = witness.closureDescriptors

/--
Preservation of both concrete-host and refinement-witness closure tables
across one runtime step.

This is execution-derived representation state, not a target-execution
certificate.  Keeping the four equalities in one package prevents a
descriptor-only frame from silently dropping dispatch agreement.
-/
structure ClosureTablesTransport
    (beforeStore afterStore : Wasm.Store Host)
    (beforeWitness afterWitness : RefinementWitness) : Prop where
  hostDispatchPreserved :
    afterStore.host.closureDispatch = beforeStore.host.closureDispatch
  witnessDispatchPreserved :
    afterWitness.closureDispatch = beforeWitness.closureDispatch
  hostDescriptorsPreserved :
    afterStore.host.closureDescriptors =
      beforeStore.host.closureDescriptors
  witnessDescriptorsPreserved :
    afterWitness.closureDescriptors = beforeWitness.closureDescriptors

/-- Immutable closure tables transport reflexively. -/
theorem ClosureTablesTransport.refl
    (store : Wasm.Store Host)
    (witness : RefinementWitness) :
    ClosureTablesTransport store store witness witness := {
  hostDispatchPreserved := rfl
  witnessDispatchPreserved := rfl
  hostDescriptorsPreserved := rfl
  witnessDescriptorsPreserved := rfl }

/-- One table-preserving step transports host/witness table agreement. -/
theorem ClosureTablesTransport.agree
    {beforeStore afterStore : Wasm.Store Host}
    {beforeWitness afterWitness : RefinementWitness}
    (transport :
      ClosureTablesTransport beforeStore afterStore beforeWitness afterWitness)
    (agreement : ClosureTablesAgree beforeStore beforeWitness) :
    ClosureTablesAgree afterStore afterWitness := {
  dispatch :=
    transport.witnessDispatchPreserved.trans
      (agreement.dispatch.trans transport.hostDispatchPreserved.symm)
  descriptors :=
    transport.hostDescriptorsPreserved.trans
      (agreement.descriptors.trans
        transport.witnessDescriptorsPreserved.symm) }

/--
Resource-transporting refinement law for one generated pure-external `let`.

This is the operation-family strengthening needed by the reuse-capacity
simulation. In addition to the ordinary external step and residual invariant,
it exposes the checked destination write and the three semantic transports
that were already constructed internally by the concrete implementation:
old values remain related, old owned headers retain their extents, ordinary
source cells remain ordinary, and no new closure allocation descriptor is
introduced. It also retains exact preservation of
the semantic globals, physical Wasm globals, and concrete host global layout,
so clients can transport a generated lazy-cache table across the call. No
translated program or numeric target index is supplied by the caller.
-/
def ExternalLetRuntimeRefinesWithCostAndTransports
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (externals : ExternalImpl)
    (ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop)
    (Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop) : Prop :=
  ∀ {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {continuation : LCNF.Code .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex remainingBytes stepCost : Nat}
      {witness : RefinementWitness},
    ExternalSupported sourceRuntime sourceEnv decl continuation nextRuntime
        sourceValue stepCost →
      stepCost ≤ remainingBytes →
      Invariant remainingBytes sourceRuntime sourceEnv targetStore targetLocals
        witness →
      SourceExternalLetResult context externals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue →
      StateRelated sourceFunction sourceRuntime sourceEnv targetStore
        targetLocals witness →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness resultPhysical,
        ExternalLetStepSimulates context sourceFunction module hostEnv externals
          decl continuation targetValue sourceRuntime nextRuntime sourceEnv
          sourceValue targetStore nextStore targetLocals nextLocals resultIndex
          witness nextWitness ∧
        nextStore.host.externals = targetStore.host.externals ∧
          ClosureTablesTransport targetStore nextStore witness nextWitness ∧
            LocalUpdate targetLocals nextLocals resultIndex resultPhysical ∧
                WitnessTransport witness nextWitness ∧
                  ClosureAllocationsPersistent witness nextWitness ∧
                    HeaderCapacityTransport targetStore.host.runtime.heap
                      nextStore.host.runtime.heap witness ∧
                      OrdinaryPersistenceTransport sourceRuntime nextRuntime ∧
                        nextRuntime.globals = sourceRuntime.globals ∧
                          nextStore.globals.globals =
                            targetStore.globals.globals ∧
                            nextStore.host.runtime.globals.staticLayout =
                              targetStore.host.runtime.globals.staticLayout ∧
                              Invariant (remainingBytes - stepCost) nextRuntime
                                (bind sourceEnv decl.fvarId sourceValue) nextStore
                                nextLocals nextWitness

/-- Transport-strengthened external laws compose by source admission
disjunction when they share the same invariant. -/
theorem ExternalLetRuntimeRefinesWithCostAndTransports.or
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {externals : ExternalImpl}
    {Left Right :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (left :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels module hostEnv externals Left Invariant)
    (right :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels module hostEnv externals Right Invariant) :
    ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
      sourceFunction labels module hostEnv externals
      (fun sourceRuntime sourceEnv decl continuation nextRuntime sourceValue
          stepCost =>
        Left sourceRuntime sourceEnv decl continuation nextRuntime sourceValue
            stepCost ∨
          Right sourceRuntime sourceEnv decl continuation nextRuntime sourceValue
            stepCost)
      Invariant := by
  intro sourceRuntime nextRuntime sourceEnv decl continuation sourceValue
    valueCode targetValue targetStore targetLocals resultIndex remainingBytes
    stepCost witness supported stepFits invariant sourceStep stateRelated
    valueCompiled valueAdapted resultFound
  cases supported with
  | inl leftSupported =>
      exact left leftSupported stepFits invariant sourceStep stateRelated
        valueCompiled valueAdapted resultFound
  | inr rightSupported =>
      exact right rightSupported stepFits invariant sourceStep stateRelated
        valueCompiled valueAdapted resultFound

/-- A transport-strengthened external law retains any additional property of
the installed handler table. -/
theorem
    ExternalLetRuntimeRefinesWithCostAndTransports.preservingExternalInvariant
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {externals : ExternalImpl}
    {Supported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    {ExternalInvariant : ConcreteExternalImpl → Prop}
    (runtimeRefines :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels module hostEnv externals Supported Invariant) :
    ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
      sourceFunction labels module hostEnv externals Supported
      (fun remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        Invariant remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness ∧
          ExternalInvariant targetStore.host.externals) := by
  intro sourceRuntime nextRuntime sourceEnv decl continuation sourceValue
    valueCode targetValue targetStore targetLocals resultIndex remainingBytes
    stepCost witness supported stepFits invariant sourceStep stateRelated
    valueCompiled valueAdapted resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, resultPhysical, step,
      externalsPreserved, closureTables, localUpdate, witnessTransport,
      closureAllocationsPersistent, capacityTransport, ordinaryTransport,
      runtimeGlobals, storeGlobals, hostStaticLayout, nextInvariant⟩ :=
    runtimeRefines supported stepFits invariant.1 sourceStep stateRelated
      valueCompiled valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, resultPhysical, step,
    externalsPreserved, closureTables, localUpdate, witnessTransport,
    closureAllocationsPersistent, capacityTransport, ordinaryTransport,
    runtimeGlobals, storeGlobals, hostStaticLayout, nextInvariant,
    by simpa [externalsPreserved] using invariant.2⟩

/-- Transport a strengthened external law across a pointwise equivalent
threaded invariant. -/
theorem ExternalLetRuntimeRefinesWithCostAndTransports.mapInvariant
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {externals : ExternalImpl}
    {Supported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {Old New :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (runtimeRefines :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels module hostEnv externals Supported Old)
    (toOld : ∀ remainingBytes sourceRuntime sourceEnv targetStore targetLocals
        witness,
      New remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness →
        Old remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness)
    (toNew : ∀ remainingBytes sourceRuntime sourceEnv targetStore targetLocals
        witness,
      Old remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness →
        New remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness) :
    ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
      sourceFunction labels module hostEnv externals Supported New := by
  intro sourceRuntime nextRuntime sourceEnv decl continuation sourceValue
    valueCode targetValue targetStore targetLocals resultIndex remainingBytes
    stepCost witness supported stepFits invariant sourceStep stateRelated
    valueCompiled valueAdapted resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, resultPhysical, step,
      externalsPreserved, closureTables, localUpdate, witnessTransport,
      closureAllocationsPersistent, capacityTransport, ordinaryTransport,
      runtimeGlobals, storeGlobals, hostStaticLayout, nextInvariant⟩ :=
    runtimeRefines supported stepFits
      (toOld remainingBytes sourceRuntime sourceEnv targetStore targetLocals
        witness invariant)
      sourceStep stateRelated valueCompiled valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, resultPhysical, step,
    externalsPreserved, closureTables, localUpdate, witnessTransport,
    closureAllocationsPersistent, capacityTransport, ordinaryTransport,
    runtimeGlobals, storeGlobals, hostStaticLayout,
    toNew (remainingBytes - stepCost) nextRuntime
      (bind sourceEnv decl.fvarId sourceValue) nextStore nextLocals nextWitness
      nextInvariant⟩

/--
Current-to-successor representation transports shared by result-producing
and no-result runtime operations.

These are properties of one concrete helper execution, not target-execution
certificates. They are exactly the monotone representation and cache-state
facts needed to compose an operation inside a hereditary generated
declaration proof.
-/
structure RuntimeStepTransports
    (sourceRuntime nextRuntime : RuntimeState)
    (targetStore nextStore : Wasm.Store Host)
    (witness nextWitness : RefinementWitness) : Prop
    extends ClosureTablesTransport targetStore nextStore witness nextWitness where
  witnessTransport : WitnessTransport witness nextWitness
  closureAllocationsPersistent :
    ClosureAllocationsPersistent witness nextWitness
  capacity :
    HeaderCapacityTransport targetStore.host.runtime.heap
      nextStore.host.runtime.heap witness
  ordinary : OrdinaryPersistenceTransport sourceRuntime nextRuntime
  sourceGlobals : nextRuntime.globals = sourceRuntime.globals
  wasmGlobals :
    nextStore.globals.globals = targetStore.globals.globals
  hostStaticLayout :
    nextStore.host.runtime.globals.staticLayout =
      targetStore.host.runtime.globals.staticLayout

/-- A local-only runtime step has reflexive representation transports. -/
theorem RuntimeStepTransports.refl
    (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) :
    RuntimeStepTransports runtime runtime store store witness witness := {
  toClosureTablesTransport := ClosureTablesTransport.refl store witness
  witnessTransport := WitnessTransport.refl witness
  closureAllocationsPersistent := ClosureAllocationsPersistent.refl witness
  capacity :=
    HeaderCapacityTransport.refl store.host.runtime.heap witness
  ordinary := OrdinaryPersistenceTransport.refl runtime
  sourceGlobals := rfl
  wasmGlobals := rfl
  hostStaticLayout := rfl }

/-- Clearing structured failure metadata preserves every cache and
representation component. -/
theorem RuntimeStepTransports.clearFailure
    (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) :
    RuntimeStepTransports runtime runtime store (clearFailure store)
      witness witness := {
  toClosureTablesTransport := {
    hostDispatchPreserved := rfl
    witnessDispatchPreserved := rfl
    hostDescriptorsPreserved := rfl
    witnessDescriptorsPreserved := rfl }
  witnessTransport := WitnessTransport.refl witness
  closureAllocationsPersistent := ClosureAllocationsPersistent.refl witness
  capacity := HeaderCapacityTransport.refl store.host.runtime.heap witness
  ordinary := OrdinaryPersistenceTransport.refl runtime
  sourceGlobals := rfl
  wasmGlobals := rfl
  hostStaticLayout := rfl }

/-- Heap replacement transports cache state whenever the semantic operation
and representation proof supply their monotone source/heap facts. -/
theorem RuntimeStepTransports.replaceHeap
    {sourceRuntime nextRuntime : RuntimeState}
    {store : Wasm.Store Host} {heap : MemoryState}
    {witness nextWitness : RefinementWitness}
    (witnessTransport : WitnessTransport witness nextWitness)
    (witnessDispatch :
      nextWitness.closureDispatch = witness.closureDispatch)
    (witnessDescriptors :
      nextWitness.closureDescriptors = witness.closureDescriptors)
    (closureAllocationsPersistent :
      ClosureAllocationsPersistent witness nextWitness)
    (capacity :
      HeaderCapacityTransport store.host.runtime.heap heap witness)
    (ordinary : OrdinaryPersistenceTransport sourceRuntime nextRuntime)
    (sourceGlobals : nextRuntime.globals = sourceRuntime.globals) :
    RuntimeStepTransports sourceRuntime nextRuntime store
      (replaceHeap store heap) witness nextWitness := {
  toClosureTablesTransport := {
    hostDispatchPreserved := rfl
    witnessDispatchPreserved := witnessDispatch
    hostDescriptorsPreserved := rfl
    witnessDescriptorsPreserved := witnessDescriptors }
  witnessTransport
  closureAllocationsPersistent
  capacity
  ordinary
  sourceGlobals
  wasmGlobals := rfl
  hostStaticLayout := rfl }

/--
Uniform runtime condition for one successful no-result effect node.

The source admission and executable source step contain no target evidence.
For every successful production compiler/adapter output, the implementation
law recovers the adapted continuation, executes the generated effect prefix,
and re-establishes the resource invariant at unchanged allocation budget.
This is an operation-family theorem condition, not a per-program certificate.
-/
def EffectRuntimeRefines
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (EffectSupported : EffectSupportedPredicate)
    (Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop) : Prop :=
  ∀ {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {code continuation : LCNF.Code .impure}
      {target : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {remainingBytes : Nat}
      {witness : RefinementWitness},
    EffectSupported sourceRuntime sourceEnv code continuation nextRuntime →
      SourceEffectResult context sourceRuntime nextRuntime sourceEnv code
        continuation →
      StateRelated sourceFunction sourceRuntime sourceEnv targetStore
        targetLocals witness →
      Invariant remainingBytes sourceRuntime sourceEnv targetStore targetLocals
        witness →
      CodeAdapted context sourceModule sourceFunction labels code target →
      ∃ targetRest nextStore nextWitness,
        CodeAdapted context sourceModule sourceFunction labels continuation
            targetRest ∧
          EffectStepSimulates context sourceModule sourceFunction labels module
            hostEnv sourceRuntime nextRuntime sourceEnv code continuation target
            targetRest targetStore nextStore targetLocals witness nextWitness ∧
          nextStore.host.externals = targetStore.host.externals ∧
            Invariant remainingBytes nextRuntime sourceEnv nextStore targetLocals
              nextWitness

/--
Representation transports returned by a no-result effect law.

The inherited runtime package now retains both immutable closure tables as
well as cache-neutral representation state.
-/
structure EffectStepTransports
    (sourceRuntime nextRuntime : RuntimeState)
    (targetStore nextStore : Wasm.Store Host)
    (witness nextWitness : RefinementWitness) : Prop
    extends RuntimeStepTransports sourceRuntime nextRuntime targetStore
      nextStore witness nextWitness

/-- Identity effects preserve the complete transport package reflexively. -/
theorem EffectStepTransports.refl
    (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) :
    EffectStepTransports runtime runtime store store witness witness := {
  toRuntimeStepTransports := RuntimeStepTransports.refl runtime store witness }

/-- Same-witness heap effects preserve physical globals, cache layout, and
both immutable descriptor tables. -/
theorem EffectStepTransports.replaceHeap
    {sourceRuntime nextRuntime : RuntimeState}
    {store : Wasm.Store Host} {heap : MemoryState}
    {witness : RefinementWitness}
    (capacity :
      HeaderCapacityTransport store.host.runtime.heap heap witness)
    (ordinary : OrdinaryPersistenceTransport sourceRuntime nextRuntime)
    (sourceGlobals : nextRuntime.globals = sourceRuntime.globals) :
    EffectStepTransports sourceRuntime nextRuntime store
      (replaceHeap store heap) witness witness := {
  toRuntimeStepTransports :=
    RuntimeStepTransports.replaceHeap (WitnessTransport.refl witness) rfl rfl
      (ClosureAllocationsPersistent.refl witness) capacity ordinary
      sourceGlobals }

/--
Transport-strengthened no-result effect condition.

The executable prefix and invariant are the same as in `EffectRuntimeRefines`;
the additional current-to-successor package retains the representation,
capacity, ordinaryness, and global-table facts needed by cache-aware
hereditary composition.
-/
def EffectRuntimeRefinesWithTransports
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (EffectSupported : EffectSupportedPredicate)
    (Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop) : Prop :=
  ∀ {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {code continuation : LCNF.Code .impure}
      {target : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {remainingBytes : Nat}
      {witness : RefinementWitness},
    EffectSupported sourceRuntime sourceEnv code continuation nextRuntime →
      SourceEffectResult context sourceRuntime nextRuntime sourceEnv code
        continuation →
      StateRelated sourceFunction sourceRuntime sourceEnv targetStore
        targetLocals witness →
      Invariant remainingBytes sourceRuntime sourceEnv targetStore targetLocals
        witness →
      CodeAdapted context sourceModule sourceFunction labels code target →
      ∃ targetRest nextStore nextWitness,
        CodeAdapted context sourceModule sourceFunction labels continuation
            targetRest ∧
          EffectStepSimulates context sourceModule sourceFunction labels module
            hostEnv sourceRuntime nextRuntime sourceEnv code continuation target
            targetRest targetStore nextStore targetLocals witness nextWitness ∧
          nextStore.host.externals = targetStore.host.externals ∧
            EffectStepTransports sourceRuntime nextRuntime targetStore nextStore
                witness nextWitness ∧
              Invariant remainingBytes nextRuntime sourceEnv nextStore
                targetLocals nextWitness

/-- Transport-strengthened effect families compose by disjoint union. -/
theorem EffectRuntimeRefinesWithTransports.or
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {left right : EffectSupportedPredicate}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (leftRefines :
      EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
        labels module hostEnv left Invariant)
    (rightRefines :
      EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
        labels module hostEnv right Invariant) :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels module hostEnv (EffectSupportedOr left right) Invariant := by
  intro sourceRuntime nextRuntime sourceEnv code continuation target targetStore
    targetLocals remainingBytes witness supported sourceStep stateRelated
    invariant adapted
  cases supported with
  | left supported =>
      exact leftRefines supported sourceStep stateRelated invariant adapted
  | right supported =>
      exact rightRefines supported sourceStep stateRelated invariant adapted

/-- Exact external-table preservation threads any handler-table invariant. -/
theorem EffectRuntimeRefinesWithTransports.preservingExternalInvariant
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Supported : EffectSupportedPredicate}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    {ExternalInvariant : ConcreteExternalImpl → Prop}
    (runtimeRefines :
      EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
        labels module hostEnv Supported Invariant) :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels module hostEnv Supported
      (fun remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        Invariant remainingBytes sourceRuntime sourceEnv targetStore
            targetLocals witness ∧
          ExternalInvariant targetStore.host.externals) := by
  intro sourceRuntime nextRuntime sourceEnv code continuation target targetStore
    targetLocals remainingBytes witness supported sourceStep stateRelated
    invariant adapted
  obtain ⟨targetRest, nextStore, nextWitness, continuationAdapted, step,
      externalsPreserved, transports, nextInvariant⟩ :=
    runtimeRefines supported sourceStep stateRelated invariant.1 adapted
  exact ⟨targetRest, nextStore, nextWitness, continuationAdapted, step,
    externalsPreserved, transports, nextInvariant, by
      simpa [externalsPreserved] using invariant.2⟩

/-- Transport a strengthened effect law across equivalent frame shapes. -/
theorem EffectRuntimeRefinesWithTransports.mapInvariant
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Supported : EffectSupportedPredicate}
    {Old New :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (runtimeRefines :
      EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
        labels module hostEnv Supported Old)
    (toOld :
      ∀ remainingBytes sourceRuntime sourceEnv targetStore targetLocals witness,
        New remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness →
          Old remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness)
    (toNew :
      ∀ remainingBytes sourceRuntime sourceEnv targetStore targetLocals witness,
        Old remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness →
          New remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness) :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels module hostEnv Supported New := by
  intro sourceRuntime nextRuntime sourceEnv code continuation target targetStore
    targetLocals remainingBytes witness supported sourceStep stateRelated
    invariant adapted
  obtain ⟨targetRest, nextStore, nextWitness, continuationAdapted, step,
      externalsPreserved, transports, nextInvariant⟩ :=
    runtimeRefines supported sourceStep stateRelated
      (toOld remainingBytes sourceRuntime sourceEnv targetStore targetLocals
        witness invariant)
      adapted
  exact ⟨targetRest, nextStore, nextWitness, continuationAdapted, step,
    externalsPreserved, transports,
    toNew remainingBytes nextRuntime sourceEnv nextStore targetLocals
      nextWitness nextInvariant⟩

/--
Uniform effect refinement is closed under disjoint union of source admission
families.

This is the general composition theorem: operation proofs are established
once for a shared invariant, and arbitrary structural source evaluations may
then interleave either family without adding per-node target evidence.
-/
theorem EffectRuntimeRefines.or
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {left right : EffectSupportedPredicate}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (leftRefines :
      EffectRuntimeRefines context sourceModule sourceFunction labels module
        hostEnv left Invariant)
    (rightRefines :
      EffectRuntimeRefines context sourceModule sourceFunction labels module
        hostEnv right Invariant) :
    EffectRuntimeRefines context sourceModule sourceFunction labels module
      hostEnv (EffectSupportedOr left right) Invariant := by
  intro sourceRuntime nextRuntime sourceEnv code continuation target targetStore
    targetLocals remainingBytes witness supported sourceStep stateRelated
    invariant adapted
  cases supported with
  | left supported =>
      exact leftRefines supported sourceStep stateRelated invariant adapted
  | right supported =>
      exact rightRefines supported sourceStep stateRelated invariant adapted

/--
Resolver/adaptor alignment specialized to the concrete reference-count
increment host selected by a compiler-derived runtime-call slot.
-/
theorem ConcreteSupportedFunction.incrementCall
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context code sourceModule sourceFunction
        target hosts)
    {amount : Nat}
    {check : Bool}
    {id : Nat}
    (found :
      callIndex? sourceModule (.runtime (.inc amount check)) = some id) :
    ∃ imp,
      target.wasmModule.imports[id]? = some imp ∧
        id < target.wasmModule.imports.length ∧
        hosts.spec.contracts[id]? = some (incrementContract amount check) ∧
        imp.params.length = 1 ∧
        imp.results.length = 0 := by
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    supportedExport.runtimeCallsAligned found
  refine ⟨imp, imported, inBounds, ?_, ?_, ?_⟩
  · change
      hosts.spec.contracts[id]? =
        some (fun initial args result =>
          result = incrementStep amount check initial args)
    simpa only [resolvedContract?, hostFn?, Option.map_some, incrementFn]
      using contracted
  · change imp.params.length = 1 at params
    exact params
  · change imp.results.length = 0 at results
    exact results

/--
Resolver/adaptor alignment specialized to the concrete recursive decrement
host selected by a compiler-derived runtime-call slot.
-/
theorem ConcreteSupportedFunction.decrementCall
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context code sourceModule sourceFunction
        target hosts)
    {amount : Nat}
    {check : Bool}
    {objectFields? : Option Nat}
    {id : Nat}
    (found :
      callIndex? sourceModule
          (.runtime (.dec amount check objectFields?)) = some id) :
    ∃ imp,
      target.wasmModule.imports[id]? = some imp ∧
        id < target.wasmModule.imports.length ∧
        hosts.spec.contracts[id]? =
          some (decrementContract amount check objectFields?) ∧
        imp.params.length = 1 ∧
        imp.results.length = 0 := by
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    supportedExport.runtimeCallsAligned found
  refine ⟨imp, imported, inBounds, ?_, ?_, ?_⟩
  · change
      hosts.spec.contracts[id]? =
        some (fun initial args result =>
          result = decrementStep amount check objectFields? initial args)
    simpa only [resolvedContract?, hostFn?, Option.map_some, decrementFn]
      using contracted
  · change imp.params.length = 1 at params
    exact params
  · change imp.results.length = 0 at results
    exact results

/--
Resolver/adaptor alignment specialized to the concrete explicit-delete host
selected by the compiler-derived runtime-call slot.
-/
theorem ConcreteSupportedFunction.deleteCall
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context code sourceModule sourceFunction
        target hosts)
    {id : Nat}
    (found :
      callIndex? sourceModule (.runtime .delete) = some id) :
    ∃ imp,
      target.wasmModule.imports[id]? = some imp ∧
        id < target.wasmModule.imports.length ∧
        hosts.spec.contracts[id]? = some deleteContract ∧
        imp.params.length = 1 ∧
        imp.results.length = 0 := by
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    supportedExport.runtimeCallsAligned found
  refine ⟨imp, imported, inBounds, ?_, ?_, ?_⟩
  · change
      hosts.spec.contracts[id]? =
        some (fun initial args result =>
          result = deleteStep initial args)
    simpa only [resolvedContract?, hostFn?, Option.map_some, deleteFn]
      using contracted
  · change imp.params.length = 1 at params
    exact params
  · change imp.results.length = 0 at results
    exact results

/--
Resolver/adaptor alignment specialized to the concrete constructor-tag host
selected by the compiler-derived runtime-call slot.
-/
theorem ConcreteSupportedFunction.setTagCall
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context code sourceModule sourceFunction
        target hosts)
    {tag id : Nat}
    (found :
      callIndex? sourceModule (.runtime (.setTag tag)) = some id) :
    ∃ imp,
      target.wasmModule.imports[id]? = some imp ∧
        id < target.wasmModule.imports.length ∧
        hosts.spec.contracts[id]? = some (setTagContract tag) ∧
        imp.params.length = 1 ∧
        imp.results.length = 0 := by
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    supportedExport.runtimeCallsAligned found
  refine ⟨imp, imported, inBounds, ?_, ?_, ?_⟩
  · change
      hosts.spec.contracts[id]? =
        some (fun initial args result =>
          result = setTagStep tag initial args)
    simpa only [resolvedContract?, hostFn?, Option.map_some, setTagFn]
      using contracted
  · change imp.params.length = 1 at params
    exact params
  · change imp.results.length = 0 at results
    exact results

/--
Resolver/adaptor alignment specialized to the concrete object-field setter
selected by the compiler-derived runtime-call slot.
-/
theorem ConcreteSupportedFunction.objectSetCall
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context code sourceModule sourceFunction
        target hosts)
    {index : Nat}
    {fieldKind : AbiKind}
    {id : Nat}
    (found :
      callIndex? sourceModule (.runtime (.objectSet index fieldKind)) =
        some id) :
    ∃ imp,
      target.wasmModule.imports[id]? = some imp ∧
        id < target.wasmModule.imports.length ∧
        hosts.spec.contracts[id]? =
          some (objectSetContract index fieldKind) ∧
        imp.params.length = 2 ∧
        imp.results.length = 0 := by
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    supportedExport.runtimeCallsAligned found
  refine ⟨imp, imported, inBounds, ?_, ?_, ?_⟩
  · change
      hosts.spec.contracts[id]? =
        some (fun initial args result =>
          result = objectSetStep index fieldKind initial args)
    simpa only [resolvedContract?, hostFn?, Option.map_some, objectSetFn]
      using contracted
  · change imp.params.length = 2 at params
    exact params
  · change imp.results.length = 0 at results
    exact results

/--
Resolver/adaptor alignment specialized to the concrete `USize` field setter
selected by the compiler-derived runtime-call slot.
-/
theorem ConcreteSupportedFunction.usizeSetCall
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context code sourceModule sourceFunction
        target hosts)
    {index id : Nat}
    (found :
      callIndex? sourceModule (.runtime (.usizeSet index)) = some id) :
    ∃ imp,
      target.wasmModule.imports[id]? = some imp ∧
        id < target.wasmModule.imports.length ∧
        hosts.spec.contracts[id]? = some (usizeSetContract index) ∧
        imp.params.length = 2 ∧
        imp.results.length = 0 := by
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    supportedExport.runtimeCallsAligned found
  refine ⟨imp, imported, inBounds, ?_, ?_, ?_⟩
  · change
      hosts.spec.contracts[id]? =
        some (fun initial args result =>
          result = usizeSetStep index initial args)
    simpa only [resolvedContract?, hostFn?, Option.map_some, usizeSetFn]
      using contracted
  · change imp.params.length = 2 at params
    exact params
  · change imp.results.length = 0 at results
    exact results

/--
Resolver/adaptor alignment specialized to the kind-indexed concrete packed
scalar setter selected by the compiler-derived runtime-call slot.
-/
theorem ConcreteSupportedFunction.scalarSetCall
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context code sourceModule sourceFunction
        target hosts)
    {slotIndex byteOffset id : Nat}
    {fieldKind : AbiKind}
    (found :
      callIndex? sourceModule
          (.runtime (.scalarSet slotIndex byteOffset fieldKind)) =
        some id)
    (supportedKind : PackedScalarAbiKind fieldKind) :
    ∃ imp,
      target.wasmModule.imports[id]? = some imp ∧
        id < target.wasmModule.imports.length ∧
        hosts.spec.contracts[id]? =
          some (scalarSetContract slotIndex byteOffset fieldKind) ∧
        imp.params.length = 2 ∧
        imp.results.length = 0 := by
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    supportedExport.runtimeCallsAligned found
  refine ⟨imp, imported, inBounds, ?_, ?_, ?_⟩
  · change
      hosts.spec.contracts[id]? =
        some (fun initial args result =>
          result =
            scalarSetStep slotIndex byteOffset fieldKind initial args)
    have supported :
        fieldKind = .uint8 ∨ fieldKind = .uint16 ∨
          fieldKind = .uint32 ∨ fieldKind = .uint64 ∨
          fieldKind = .float32 ∨ fieldKind = .float := by
      cases fieldKind <;> simp [PackedScalarAbiKind] at supportedKind ⊢
    have resolved :=
      hostFn?_scalarSet_of_packedScalar
        (slotIndex := slotIndex) (byteOffset := byteOffset) supported
    simpa only [resolvedContract?, resolved, Option.map_some, scalarSetFn]
      using contracted
  · change imp.params.length = 2 at params
    exact params
  · change imp.results.length = 0 at results
    exact results

/--
The compiler-erased persistent ownership family implements the generic effect
condition for every invariant.

The production compiler inversion recovers the continuation target. Source and
concrete execution then both take a no-op step, preserving runtime, store,
locals, witness, externals, trace, and the unchanged allocation budget.
-/
theorem effectRuntimeRefinesWithTransports_persistentOwnership
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels module hostEnv PersistentOwnershipEffectSupported Invariant := by
  intro sourceRuntime nextRuntime sourceEnv code continuation target targetStore
    targetLocals remainingBytes witness supported _sourceStep stateRelated
    invariant adapted
  cases supported with
  | inc =>
      have continuationAdapted := CodeAdapted.incPersistent_eq adapted
      exact ⟨target, targetStore, witness, continuationAdapted,
        effectStepSimulates_inc_persistent stateRelated continuationAdapted,
        rfl, EffectStepTransports.refl sourceRuntime targetStore witness,
        invariant⟩
  | dec =>
      have continuationAdapted := CodeAdapted.decPersistent_eq adapted
      exact ⟨target, targetStore, witness, continuationAdapted,
        effectStepSimulates_dec_persistent stateRelated continuationAdapted,
        rfl, EffectStepTransports.refl sourceRuntime targetStore witness,
        invariant⟩

/--
A postcondition is stable for a generated case arm when any selected-arm
result satisfying it also satisfies the case resumption wrapper. Explicit
returns, traps, and nonzero breaks are stable; unrestricted fallthrough is not.
-/
def CaseResumptionStable (module : Wasm.Module) (hostEnv : Wasm.HostEnv Host)
    (tail : List Wasm.Value) (Q : Wasm.Assertion Host) : Prop :=
  Q ⇛ CaseResumePost module hostEnv [] Q tail

/-- A stable post remains stable after one generated case-arm wrapper. -/
theorem CaseResumptionStable.resume
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {tail : List Wasm.Value} {Q : Wasm.Assertion Host}
    (stable : CaseResumptionStable module hostEnv tail Q) :
    CaseResumptionStable module hostEnv tail
      (CaseResumePost module hostEnv [] Q tail) := by
  intro continuation resumed
  cases continuation with
  | Break level nextStore nextLocals =>
      cases level with
      | zero =>
          simpa [CaseResumePost, Wasm.wp_nil] using resumed
      | succ level =>
          exact stable (.Break level nextStore nextLocals) resumed
  | _ =>
      simpa [CaseResumePost, Wasm.wp_nil] using resumed

/--
The concrete `getTag` host implements every normalized object-constructor
suffix produced by the executable case compiler.

The theorem follows the source alternative list. A matching constructor
returns its compiled arm; a miss recursively proves the compiled suffix under
one more case-resumption boundary. The result is therefore path-sensitive:
only the branch selected by `chooseAlt` needs a semantic `CodeWP`, while all
unselected arms are recovered structurally from production compilation and
adaptation.
-/
theorem ConcreteSupportedFunction.objectConstructorCaseChainRefines
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext}
    {sourceRuntime : RuntimeState}
    {sourceEnv : Env}
    {discr : FVarId}
    {alts : List (LCNF.Alt .impure)}
    {fallback : List Fir.Wasm.Instruction}
    {chainTarget : Wasm.Program}
    {selected : LCNF.Code .impure}
    {targetStore : Wasm.Store Host}
    {targetLocals : Wasm.Locals}
    {witness : RefinementWitness}
    {sourceObject : Value}
    {actualTag : Nat}
    {discrKind : AbiKind}
    (supported : ObjectConstructorCaseAltsSupported alts)
    (modeEq :
      Fir.Wasm.caseDiscriminatorMode context discr = .objectTag)
    (discrCompiled :
      Fir.Wasm.getLocal context discr =
        .ok (.localGet discr, discrKind))
    (discrRefines : discrKind.refines .tobject = true)
    (selection : chooseAlt actualTag alts = some selected)
    (sourceLookup : lookup sourceEnv discr = some sourceObject)
    (tagged : getTag sourceRuntime sourceObject = .ok actualTag)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv targetStore
        targetLocals witness)
    (fallbackCompiled :
      Fir.Wasm.compileCaseFallback context alts = .ok fallback)
    (chainAdapted :
      CaseChainAdapted context sourceModule sourceFunction labels discr alts
        fallback chainTarget) :
    ∃ selectedLabels selectedTarget,
      CodeAdapted context sourceModule sourceFunction selectedLabels selected
          selectedTarget ∧
        ∀ (tail : List Wasm.Value) (Q : Wasm.Assertion Host),
          CaseResumptionStable target.wasmModule hosts.env tail Q →
          CodeWP context sourceModule sourceFunction selectedLabels target.wasmModule
              hosts.env sourceRuntime sourceEnv selected selectedTarget
              targetStore targetLocals witness tail Q →
            CaseChainWP context sourceModule sourceFunction labels
              target.wasmModule hosts.env sourceRuntime sourceEnv discr alts
              fallback chainTarget targetStore targetLocals witness tail Q := by
  induction supported generalizing labels chainTarget selected with
  | nil =>
      simp [chooseAlt, findCtorAlt, findDefaultAlt] at selection
  | default code =>
      have selectedEq : selected = code := by
        simpa [chooseAlt, findCtorAlt, findDefaultAlt] using selection.symm
      subst selected
      have branchCompiled :
          Fir.Wasm.compileCode context code = .ok fallback := by
        simpa [Fir.Wasm.compileCaseFallback,
          Fir.Wasm.compileCaseFallbackWithM, Fir.Wasm.isDefaultAlt]
          using fallbackCompiled
      have branchAdapted :
          CodeAdapted context sourceModule sourceFunction labels code
            chainTarget :=
        ⟨fallback, branchCompiled,
          CaseChainAdapted.nil_eq
            (CaseChainAdapted.default_eq chainAdapted)⟩
      refine ⟨labels, chainTarget, branchAdapted, ?_⟩
      intro tail Q _stable continued
      exact ⟨chainAdapted, stateRelated, continued.2.2⟩
  | @ctor info alts code fits rest ih =>
      have fallbackCompiledRest :
          Fir.Wasm.compileCaseFallback context alts = .ok fallback := by
        simpa [Fir.Wasm.compileCaseFallback,
          Fir.Wasm.compileCaseFallbackWithM, Fir.Wasm.isDefaultAlt]
          using fallbackCompiled
      obtain ⟨thenTarget, elseTarget, discrIndex, getTagIndex, thenAdapted,
          elseAdapted, discrFound, getTagFound, targetEq⟩ :=
        CaseChainAdapted.objectConstructor_eq modeEq fits chainAdapted
      obtain ⟨alignedIndex, alignedFound, discrKindAt⟩ :=
        spec.localsAligned discrCompiled
      rw [discrFound] at alignedFound
      injection alignedFound with indexEq
      subst alignedIndex
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        spec.runtimeCallsAligned getTagFound
      have getTagContracted :
          hosts.spec.contracts[getTagIndex]? = some getTagContract := by
        change hosts.spec.contracts[getTagIndex]? =
          some (fun initial args result => result = getTagStep initial args)
        simpa only [resolvedContract?, hostFn?, Option.map_some, getTagFn]
          using contracted
      have parameterCount : imp.params.length = 1 := by
        change imp.params.length = 1 at params
        exact params
      have resultCount : imp.results.length = 1 := by
        change imp.results.length = 1 at results
        exact results
      have expectedFits : info.cidx < UInt64.size := by
        simpa [Fir.Wasm.constructorTagFitsUInt64] using fits
      by_cases hit : actualTag = info.cidx
      · have selectedEq : selected = code := by
          have branchEq : code = selected := by
            simpa [chooseAlt, findCtorAlt, findDefaultAlt, hit] using selection
          exact branchEq.symm
        subst selected
        refine ⟨none :: labels, thenTarget, thenAdapted, ?_⟩
        intro tail Q stable continued
        have continuedOnce :
            CodeWP context sourceModule sourceFunction (none :: labels)
              target.wasmModule hosts.env sourceRuntime sourceEnv code
              thenTarget targetStore targetLocals witness tail
              (CaseResumePost target.wasmModule hosts.env [] Q tail) :=
          continued.conseq stable
        have branchWP :
            Wasm.wp target.wasmModule
              (if actualTag = info.cidx then thenTarget else elseTarget)
              (CaseResumePost target.wasmModule hosts.env [] Q tail)
              targetStore { targetLocals with values := tail } hosts.env := by
          simpa [hit] using continuedOnce.2.2
        have chain :
            CaseChainWP context sourceModule sourceFunction labels
              target.wasmModule hosts.env sourceRuntime sourceEnv discr
              (.ctorAlt info code :: alts) fallback
              [.localGet discrIndex, .call getTagIndex,
                .constI64 (UInt64.ofNat info.cidx), .eqI64,
                .iff 0 0 thenTarget elseTarget]
              targetStore targetLocals witness tail Q := by
          apply caseChainWP_constructor
            (spec := hosts.spec) (imp := imp) (sourceObject := sourceObject)
            (actualTag := actualTag)
          · exact modeEq
          · exact fits
          · exact thenAdapted
          · exact elseAdapted
          · exact discrFound
          · exact discrKindAt
          · exact discrRefines
          · exact getTagFound
          · exact stateRelated
          · exact sourceLookup
          · exact imported
          · exact spec.hostsSatisfy
          · exact inBounds
          · exact getTagContracted
          · exact parameterCount
          · exact resultCount
          · exact tagged
          · exact expectedFits
          · exact branchWP
        simpa only [targetEq] using chain
      · have reverseMiss : info.cidx ≠ actualTag :=
          fun equal => hit equal.symm
        have selectionRest : chooseAlt actualTag alts = some selected := by
          simpa [chooseAlt, findCtorAlt, findDefaultAlt, hit, reverseMiss]
            using selection
        obtain ⟨selectedLabels, selectedTarget, selectedAdapted, liftRest⟩ :=
          ih selectionRest fallbackCompiledRest elseAdapted
        refine ⟨selectedLabels, selectedTarget, selectedAdapted, ?_⟩
        intro tail Q stable continued
        have continuedOnce :
            CodeWP context sourceModule sourceFunction selectedLabels
              target.wasmModule hosts.env sourceRuntime sourceEnv selected
              selectedTarget targetStore targetLocals witness tail
              (CaseResumePost target.wasmModule hosts.env [] Q tail) :=
          continued.conseq stable
        have restChain :
            CaseChainWP context sourceModule sourceFunction (none :: labels)
              target.wasmModule hosts.env sourceRuntime sourceEnv discr alts
              fallback elseTarget targetStore targetLocals witness tail
              (CaseResumePost target.wasmModule hosts.env [] Q tail) :=
          liftRest tail (CaseResumePost target.wasmModule hosts.env [] Q tail)
            stable.resume continuedOnce
        have branchWP :
            Wasm.wp target.wasmModule
              (if actualTag = info.cidx then thenTarget else elseTarget)
              (CaseResumePost target.wasmModule hosts.env [] Q tail)
              targetStore { targetLocals with values := tail } hosts.env := by
          simpa [hit] using restChain.2.2
        have chain :
            CaseChainWP context sourceModule sourceFunction labels
              target.wasmModule hosts.env sourceRuntime sourceEnv discr
              (.ctorAlt info code :: alts) fallback
              [.localGet discrIndex, .call getTagIndex,
                .constI64 (UInt64.ofNat info.cidx), .eqI64,
                .iff 0 0 thenTarget elseTarget]
              targetStore targetLocals witness tail Q := by
          apply caseChainWP_constructor
            (spec := hosts.spec) (imp := imp) (sourceObject := sourceObject)
            (actualTag := actualTag)
          · exact modeEq
          · exact fits
          · exact thenAdapted
          · exact restChain.1
          · exact discrFound
          · exact discrKindAt
          · exact discrRefines
          · exact getTagFound
          · exact stateRelated
          · exact sourceLookup
          · exact imported
          · exact spec.hostsSatisfy
          · exact inBounds
          · exact getTagContracted
          · exact parameterCount
          · exact resultCount
          · exact tagged
          · exact expectedFits
          · exact branchWP
        simpa only [targetEq] using chain

/--
Direct scalar `UInt8` comparison implements every normalized constructor
suffix produced by the executable case compiler.

The proof follows the source alternatives list exactly as in the object-tag
case, but each constructor test is an in-Wasm local/constant comparison.
`StateRelated` supplies the concrete `UInt8` lane and hence the dynamic tag
bound; no runtime import or per-program translation certificate is needed.
-/
theorem ConcreteSupportedFunction.scalarUInt8CaseChainRefines
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext}
    {sourceRuntime : RuntimeState}
    {sourceEnv : Env}
    {discr : FVarId}
    {alts : List (LCNF.Alt .impure)}
    {fallback : List Fir.Wasm.Instruction}
    {chainTarget : Wasm.Program}
    {selected : LCNF.Code .impure}
    {targetStore : Wasm.Store Host}
    {targetLocals : Wasm.Locals}
    {witness : RefinementWitness}
    {sourceValue : Value}
    {actualTag : Nat}
    (supported : ScalarUInt8CaseAltsSupported alts)
    (modeEq :
      Fir.Wasm.caseDiscriminatorMode context discr = .scalarUInt8)
    (discrCompiled :
      Fir.Wasm.getLocal context discr =
        .ok (.localGet discr, .uint8))
    (selection : chooseAlt actualTag alts = some selected)
    (sourceLookup : lookup sourceEnv discr = some sourceValue)
    (tagged : getTag sourceRuntime sourceValue = .ok actualTag)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv targetStore
        targetLocals witness)
    (fallbackCompiled :
      Fir.Wasm.compileCaseFallback context alts = .ok fallback)
    (chainAdapted :
      CaseChainAdapted context sourceModule sourceFunction labels discr alts
        fallback chainTarget) :
    ∃ selectedLabels selectedTarget,
      CodeAdapted context sourceModule sourceFunction selectedLabels selected
          selectedTarget ∧
        ∀ (tail : List Wasm.Value) (Q : Wasm.Assertion Host),
          CaseResumptionStable target.wasmModule hosts.env tail Q →
          CodeWP context sourceModule sourceFunction selectedLabels target.wasmModule
              hosts.env sourceRuntime sourceEnv selected selectedTarget
              targetStore targetLocals witness tail Q →
            CaseChainWP context sourceModule sourceFunction labels
              target.wasmModule hosts.env sourceRuntime sourceEnv discr alts
              fallback chainTarget targetStore targetLocals witness tail Q := by
  induction supported generalizing labels chainTarget selected with
  | nil =>
      simp [chooseAlt, findCtorAlt, findDefaultAlt] at selection
  | default code =>
      have selectedEq : selected = code := by
        simpa [chooseAlt, findCtorAlt, findDefaultAlt] using selection.symm
      subst selected
      have branchCompiled :
          Fir.Wasm.compileCode context code = .ok fallback := by
        simpa [Fir.Wasm.compileCaseFallback,
          Fir.Wasm.compileCaseFallbackWithM, Fir.Wasm.isDefaultAlt]
          using fallbackCompiled
      have branchAdapted :
          CodeAdapted context sourceModule sourceFunction labels code
            chainTarget :=
        ⟨fallback, branchCompiled,
          CaseChainAdapted.nil_eq
            (CaseChainAdapted.default_eq chainAdapted)⟩
      refine ⟨labels, chainTarget, branchAdapted, ?_⟩
      intro tail Q _stable continued
      exact ⟨chainAdapted, stateRelated, continued.2.2⟩
  | @ctor info alts code fits rest ih =>
      have fallbackCompiledRest :
          Fir.Wasm.compileCaseFallback context alts = .ok fallback := by
        simpa [Fir.Wasm.compileCaseFallback,
          Fir.Wasm.compileCaseFallbackWithM, Fir.Wasm.isDefaultAlt]
          using fallbackCompiled
      obtain ⟨thenTarget, elseTarget, discrIndex, thenAdapted, elseAdapted,
          discrFound, targetEq⟩ :=
        CaseChainAdapted.scalarUInt8Constructor_eq modeEq fits chainAdapted
      obtain ⟨alignedIndex, alignedFound, discrKind⟩ :=
        spec.localsAligned discrCompiled
      rw [discrFound] at alignedFound
      injection alignedFound with indexEq
      subst alignedIndex
      have expectedFits : info.cidx < UInt8.size := by
        simpa [Fir.Wasm.constructorTagFitsUInt8] using fits
      by_cases hit : actualTag = info.cidx
      · have selectedEq : selected = code := by
          have branchEq : code = selected := by
            simpa [chooseAlt, findCtorAlt, findDefaultAlt, hit] using selection
          exact branchEq.symm
        subst selected
        refine ⟨none :: labels, thenTarget, thenAdapted, ?_⟩
        intro tail Q stable continued
        have continuedOnce :
            CodeWP context sourceModule sourceFunction (none :: labels)
              target.wasmModule hosts.env sourceRuntime sourceEnv code
              thenTarget targetStore targetLocals witness tail
              (CaseResumePost target.wasmModule hosts.env [] Q tail) :=
          continued.conseq stable
        have branchWP :
            Wasm.wp target.wasmModule
              (if actualTag = info.cidx then thenTarget else elseTarget)
              (CaseResumePost target.wasmModule hosts.env [] Q tail)
              targetStore { targetLocals with values := tail } hosts.env := by
          simpa [hit] using continuedOnce.2.2
        have chain :
            CaseChainWP context sourceModule sourceFunction labels
              target.wasmModule hosts.env sourceRuntime sourceEnv discr
              (.ctorAlt info code :: alts) fallback
              [.localGet discrIndex, .const (UInt32.ofNat info.cidx), .eq,
                .iff 0 0 thenTarget elseTarget]
              targetStore targetLocals witness tail Q := by
          apply caseChainWP_scalarUInt8_constructor
            (sourceValue := sourceValue) (actualTag := actualTag)
          · exact modeEq
          · exact fits
          · exact thenAdapted
          · exact elseAdapted
          · exact discrFound
          · exact discrKind
          · exact stateRelated
          · exact sourceLookup
          · exact tagged
          · exact expectedFits
          · exact branchWP
        simpa only [targetEq] using chain
      · have reverseMiss : info.cidx ≠ actualTag :=
          fun equal => hit equal.symm
        have selectionRest : chooseAlt actualTag alts = some selected := by
          simpa [chooseAlt, findCtorAlt, findDefaultAlt, hit, reverseMiss]
            using selection
        obtain ⟨selectedLabels, selectedTarget, selectedAdapted, liftRest⟩ :=
          ih selectionRest fallbackCompiledRest elseAdapted
        refine ⟨selectedLabels, selectedTarget, selectedAdapted, ?_⟩
        intro tail Q stable continued
        have continuedOnce :
            CodeWP context sourceModule sourceFunction selectedLabels
              target.wasmModule hosts.env sourceRuntime sourceEnv selected
              selectedTarget targetStore targetLocals witness tail
              (CaseResumePost target.wasmModule hosts.env [] Q tail) :=
          continued.conseq stable
        have restChain :
            CaseChainWP context sourceModule sourceFunction (none :: labels)
              target.wasmModule hosts.env sourceRuntime sourceEnv discr alts
              fallback elseTarget targetStore targetLocals witness tail
              (CaseResumePost target.wasmModule hosts.env [] Q tail) :=
          liftRest tail (CaseResumePost target.wasmModule hosts.env [] Q tail)
            stable.resume continuedOnce
        have branchWP :
            Wasm.wp target.wasmModule
              (if actualTag = info.cidx then thenTarget else elseTarget)
              (CaseResumePost target.wasmModule hosts.env [] Q tail)
              targetStore { targetLocals with values := tail } hosts.env := by
          simpa [hit] using restChain.2.2
        have chain :
            CaseChainWP context sourceModule sourceFunction labels
              target.wasmModule hosts.env sourceRuntime sourceEnv discr
              (.ctorAlt info code :: alts) fallback
              [.localGet discrIndex, .const (UInt32.ofNat info.cidx), .eq,
                .iff 0 0 thenTarget elseTarget]
              targetStore targetLocals witness tail Q := by
          apply caseChainWP_scalarUInt8_constructor
            (sourceValue := sourceValue) (actualTag := actualTag)
          · exact modeEq
          · exact fits
          · exact thenAdapted
          · exact restChain.1
          · exact discrFound
          · exact discrKind
          · exact stateRelated
          · exact sourceLookup
          · exact tagged
          · exact expectedFits
          · exact branchWP
        simpa only [targetEq] using chain

/--
Uniform runtime condition for a selected source case branch.

The full and selected target programs are universally quantified outputs of
the production compiler and adapter. An operation-family instance recovers
the selected target and turns correctness of that branch into correctness of
the complete generated case chain whenever the enclosing postcondition is
stable under the generated arm's resumption boundary. This control condition
is semantic and reusable; no target program or per-program translation
certificate occurs in source admission.
-/
def CaseRuntimeRefines
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (CaseSupported :
      RuntimeState → Env → LCNF.Cases .impure → LCNF.Code .impure → Prop) :
    Prop :=
  ∀ {sourceRuntime : RuntimeState}
      {sourceEnv : Env}
      {cases : LCNF.Cases .impure}
      {selected : LCNF.Code .impure}
      {target : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {witness : RefinementWitness},
    CaseSupported sourceRuntime sourceEnv cases selected →
      SourceCaseResult sourceRuntime sourceEnv cases selected →
      StateRelated sourceFunction sourceRuntime sourceEnv targetStore
        targetLocals witness →
      CodeAdapted context sourceModule sourceFunction labels (.cases cases)
        target →
      ∃ selectedLabels selectedTarget,
        CodeAdapted context sourceModule sourceFunction selectedLabels selected
            selectedTarget ∧
          SourceCaseResult sourceRuntime sourceEnv cases selected ∧
          ∀ (tail : List Wasm.Value) (Q : Wasm.Assertion Host),
            CaseResumptionStable module hostEnv tail Q →
            CodeWP context sourceModule sourceFunction selectedLabels module hostEnv
                sourceRuntime sourceEnv selected selectedTarget targetStore
                targetLocals witness tail Q →
            CodeWP context sourceModule sourceFunction labels module hostEnv
                sourceRuntime sourceEnv (.cases cases) target targetStore
                targetLocals witness tail Q

/-- Case implementations compose by disjunction of their source-facing
admission predicates. -/
theorem CaseRuntimeRefines.or
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {LeftSupported RightSupported :
      RuntimeState → Env → LCNF.Cases .impure → LCNF.Code .impure → Prop}
    (left :
      CaseRuntimeRefines context sourceModule sourceFunction labels module
        hostEnv LeftSupported)
    (right :
      CaseRuntimeRefines context sourceModule sourceFunction labels module
        hostEnv RightSupported) :
    CaseRuntimeRefines context sourceModule sourceFunction labels module
      hostEnv (fun runtime env cases selected =>
        LeftSupported runtime env cases selected ∨
          RightSupported runtime env cases selected) := by
  intro sourceRuntime sourceEnv cases selected target targetStore targetLocals
    witness supported sourceStep stateRelated adapted
  cases supported with
  | inl supported =>
      exact left supported sourceStep stateRelated adapted
  | inr supported =>
      exact right supported sourceStep stateRelated adapted

/--
Default-only cases satisfy the generic case runtime condition without a host
step: executable compilation erases the wrapper to its selected branch.
-/
theorem caseRuntimeRefines_defaultOnly
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host} :
    CaseRuntimeRefines context sourceModule sourceFunction labels module hostEnv
      DefaultOnlyCaseSupported := by
  intro sourceRuntime sourceEnv cases selected target targetStore targetLocals
    witness supported sourceStep stateRelated adapted
  have selectedAdapted :=
    CodeAdapted.defaultOnlyCases_selected supported adapted
  refine ⟨labels, target, selectedAdapted, sourceStep, ?_⟩
  intro tail Q _stable continued
  exact ⟨adapted, stateRelated, continued.2.2⟩

/--
Arbitrary normalized object-constructor cases satisfy the uniform runtime
condition.

The interpreter supplies the selected source branch and semantic tag. Generic
compiler inversion recovers the fallback and constructor chain, and
`objectConstructorCaseChainRefines` follows exactly that selected path through
the concrete `getTag` calls.
-/
theorem ConcreteSupportedFunction.caseRuntimeRefines_objectConstructorCases
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    CaseRuntimeRefines context sourceModule sourceFunction labels
      target.wasmModule hosts.env
      (ObjectConstructorCasesSupported context) := by
  intro sourceRuntime sourceEnv cases selected fullTarget targetStore
    targetLocals witness supported sourceStep stateRelated adapted
  rcases supported with
    ⟨altsSupported, modeEq, discriminator⟩
  rcases discriminator with ⟨discrKind, discrCompiled, discrRefines⟩
  rcases sourceStep with
    ⟨sourceObject, actualTag, lookupFound, tagged, chosen⟩
  have sourceLookup :
      lookup sourceEnv cases.discr = some sourceObject := by
    cases lookupEq : lookup sourceEnv cases.discr with
    | none =>
        simp [lookupValue, lookupEq] at lookupFound
    | some value =>
        have valueEq : value = sourceObject := by
          simpa [lookupValue, lookupEq] using lookupFound
        subst value
        rfl
  rcases CodeAdapted.cases_eq adapted with
    ⟨fallback, fallbackCompiled, chainAdapted⟩
  obtain ⟨selectedLabels, selectedTarget, selectedAdapted, liftChain⟩ :=
    spec.objectConstructorCaseChainRefines altsSupported modeEq
      discrCompiled discrRefines chosen sourceLookup tagged
      stateRelated fallbackCompiled chainAdapted
  refine ⟨selectedLabels, selectedTarget, selectedAdapted,
    ⟨sourceObject, actualTag, lookupFound, tagged, chosen⟩, ?_⟩
  intro tail Q stable continued
  apply codeWP_cases fallbackCompiled
  exact liftChain tail Q stable continued

/--
Arbitrary normalized scalar `UInt8` constructor cases satisfy the uniform
runtime condition.

The interpreter supplies the selected branch and semantic tag. Production
compiler inversion recovers the direct local comparisons, while the related
`.uint8` discriminator proves that every executed comparison observes the
same tag without consulting the concrete host.
-/
theorem ConcreteSupportedFunction.caseRuntimeRefines_scalarUInt8Cases
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    CaseRuntimeRefines context sourceModule sourceFunction labels
      target.wasmModule hosts.env
      (ScalarUInt8CasesSupported context) := by
  intro sourceRuntime sourceEnv cases selected fullTarget targetStore
    targetLocals witness supported sourceStep stateRelated adapted
  rcases supported with
    ⟨altsSupported, modeEq, discrCompiled⟩
  rcases sourceStep with
    ⟨sourceValue, actualTag, lookupFound, tagged, chosen⟩
  have sourceLookup :
      lookup sourceEnv cases.discr = some sourceValue := by
    cases lookupEq : lookup sourceEnv cases.discr with
    | none =>
        simp [lookupValue, lookupEq] at lookupFound
    | some value =>
        have valueEq : value = sourceValue := by
          simpa [lookupValue, lookupEq] using lookupFound
        subst value
        rfl
  rcases CodeAdapted.cases_eq adapted with
    ⟨fallback, fallbackCompiled, chainAdapted⟩
  obtain ⟨selectedLabels, selectedTarget, selectedAdapted, liftChain⟩ :=
    spec.scalarUInt8CaseChainRefines altsSupported modeEq discrCompiled
      chosen sourceLookup tagged stateRelated fallbackCompiled chainAdapted
  refine ⟨selectedLabels, selectedTarget, selectedAdapted,
    ⟨sourceValue, actualTag, lookupFound, tagged, chosen⟩, ?_⟩
  intro tail Q stable continued
  apply codeWP_cases fallbackCompiled
  exact liftChain tail Q stable continued

/-- Every currently proved production case mode satisfies one uniform runtime
law, so different generated declarations may use different case modes. -/
theorem ConcreteSupportedFunction.caseRuntimeRefines_productionCases
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    CaseRuntimeRefines context sourceModule sourceFunction labels
      target.wasmModule hosts.env (ProductionCasesSupported context) := by
  apply CaseRuntimeRefines.or caseRuntimeRefines_defaultOnly
  exact CaseRuntimeRefines.or spec.caseRuntimeRefines_objectConstructorCases
    spec.caseRuntimeRefines_scalarUInt8Cases

/--
The production compiler, adapter, concrete resolver, and reusable external
implementation law jointly discharge every name in
`PureIntegerExternalName` for the budgeted structural theorem.

All physical arguments, decoded lanes, the import/local indices, allocation
address, response, and extended witness are constructed inside the proof.
-/
theorem
    ConcreteSupportedFunction.externalLetRuntimeRefinesWithCostAndTransports_pureInteger
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    (externals : ExternalImpl)
    {labels : LabelContext} :
    ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
      sourceFunction labels target.wasmModule hosts.env externals
      (PureIntegerExternalSupported context externals)
      (ConcreteBudgetedIntegerExternalFrame sourceFunction externals) := by
  intro sourceRuntime nextRuntime sourceEnv decl continuation sourceValue
    valueCode targetValue targetStore targetLocals resultIndex remainingBytes
    stepCost witness supported stepFits invariant sourceStep stateRelated
    valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨name, args, argumentCode, declarationArgumentCode, argumentKinds,
      semanticArgs, declaration, value,
      valueEq, _family, nonempty, targetFound, targetExternal, valueKind,
      argumentsCompiled, declarationArgumentsCompiled, argumentsEvaluated,
      signature, resultCompiled, semanticCalled, nextRuntimeEq, sourceValueEq,
      stepCostEq⟩
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok (declarationArgumentCode ++ [.call (.declaration name)]) := by
    simp [Fir.Wasm.compileLetValue, valueEq, valueKind,
      declarationArgumentsCompiled,
      targetFound, nonempty, Bind.bind, Except.bind, pure, Except.pure]
  have valueCodeEq :
      valueCode = declarationArgumentCode ++ [.call (.declaration name)] := by
    rw [expectedCompiled] at valueCompiled
    exact (Except.ok.inj valueCompiled).symm
  subst valueCode
  obtain ⟨targetArguments, callIndex, argumentsAdapted, callFound,
      targetValueEq⟩ :=
    instructions_append_declaration_call_eq valueAdapted
  subst targetValue
  obtain ⟨physicalArgs, argumentsReady, physicalLength, argumentsRelated⟩ :=
    constructorArgsReady_of_compileDeclarationArguments spec.localsAligned
      argumentsCompiled declarationArgumentsCompiled argumentsAdapted
      argumentsEvaluated stateRelated
  obtain ⟨concreteArgs, decoded, concreteLength, semanticLength,
      concreteRelated⟩ :=
    argumentsRelated.decodePhysicalLanes 0
  have programTargetFound :
      program.findDecl? name = some declaration := by
    rw [← spec.contextProgram]
    exact targetFound
  obtain ⟨externalOperation, resultKind, imp, operationName,
      operationMatches, resultSignature, imported, inBounds, contracted,
      parameterCount, resultCount⟩ :=
    spec.externalCallSingleton programTargetFound targetExternal callFound signature
  have operationSignature :
      externalOperation.signature =
        { params := argumentKinds, results := #[.tobject] } := by
    have signatureMatch := operationMatches.signature
    rw [signature] at signatureMatch
    exact (Except.ok.inj signatureMatch).symm
  have resultKindEq : resultKind = .tobject := by
    have resultAt :=
      congrArg (fun results : Array AbiKind => results[0]?) resultSignature
    symm
    simpa [operationSignature] using resultAt
  have declarationName : name = declaration.name :=
    operationName.symm.trans operationMatches.name
  have requestEq :
      externalOperation.request semanticArgs =
        declarationExternalRequest declaration semanticArgs := by
    simp [ExternalOperation.request, declarationExternalRequest,
      operationName, declarationName, operationMatches.paramTypes,
      operationMatches.resultType]
  have requestRelated :
      ConcreteExternalRequestRel witness
        (concreteExternalRequest externalOperation resultKind
          concreteArgs.toArray)
        (externalOperation.request semanticArgs) := by
    refine {
      name := rfl
      paramTypes := rfl
      resultType := rfl
      paramTypesSize := operationMatches.paramTypesSize
      paramKindsSize := ?_
      argsSize := ?_
      arguments := ?_ }
    · change externalOperation.signature.params.size = semanticArgs.size
      rw [operationSignature]
      simpa using semanticLength.symm
    · change concreteArgs.toArray.size = semanticArgs.size
      simpa using concreteLength.trans semanticLength.symm
    · intro index kind lane semantic kindAt laneAt semanticAt
      change externalOperation.signature.params[index]? = some kind at kindAt
      change concreteArgs.toArray[index]? = some lane at laneAt
      change semanticArgs[index]? = some semantic at semanticAt
      exact concreteRelated index kind lane semantic
        (by rw [operationSignature] at kindAt; simpa using kindAt)
        (by simpa using laneAt) (by simpa using semanticAt)
  have semanticCalled' :
      externals.call (externalOperation.request semanticArgs) sourceRuntime =
        .ok (semanticIntegerExternalResponse sourceRuntime value) := by
    rw [requestEq]
    exact semanticCalled
  have fits : integerAllocationBytes value ≤ remainingBytes := by
    simpa [stepCostEq] using stepFits
  have decoded' :
      decodePhysicalLanes 0 externalOperation.signature.params.toList
        physicalArgs = .ok concreteArgs := by
    simpa [operationSignature] using decoded
  obtain ⟨allocatedHeap, address, allocated, operationStep, _,
      witnessExtension, nextRuntimeRelated, resultRelated, remainingBudget,
      closureAllocationsPersistent⟩ :=
    integerExternalStep_of_budget externalOperation resultKind targetStore
      physicalArgs concreteArgs semanticArgs witness sourceRuntime externals
      value remainingBytes decoded' stateRelated.1 requestRelated invariant.2
      resultKindEq semanticCalled' invariant.1.2 fits
  have resultKindAt :
      (functionBindings sourceFunction)[resultIndex]?.map Prod.snd =
        some (.tobject) := by
    obtain ⟨actualIndex, actualFound, actualKindAt⟩ :=
      spec.localsAligned resultCompiled
    rw [resultFound] at actualFound
    injection actualFound with indexEq
    subst actualIndex
    exact actualKindAt
  let response :=
    concreteIntegerExternalResponse targetStore.host.runtime allocatedHeap
      address
  let nextStore :=
    replaceRuntime targetStore
      (targetStore.host.runtime.applyExternalResponse
        (concreteExternalRequest externalOperation resultKind
          concreteArgs.toArray)
        response)
  let nextWitness :=
    witness.bindInteger sourceRuntime.nextLocation address value
  obtain ⟨updated, targetSet, updatedFrame⟩ :=
    invariant.1.1.set?
      (nextRuntime := semanticExternalRuntimeAfter
        (externalOperation.request semanticArgs) sourceRuntime
        (semanticIntegerExternalResponse sourceRuntime value))
      (nextEnv := bind sourceEnv decl.fvarId
        (semanticIntegerExternalResponse sourceRuntime value).value)
      (nextStore := nextStore) (nextWitness := nextWitness)
      (physical := physicalOfLane response.value) resultFound
  have failureClear : nextStore.host.failure? = none := by
    simp [nextStore, replaceRuntime, clearFailure]
  have nextRuntimeRelated' :
      ConcreteRuntimeRel nextStore.host.runtime nextWitness
        (semanticExternalRuntimeAfter
          (externalOperation.request semanticArgs) sourceRuntime
          (semanticIntegerExternalResponse sourceRuntime value)) := by
    simpa [nextStore, nextWitness, response, replaceRuntime, clearFailure] using
      nextRuntimeRelated
  have nextStateRelated :
      StateRelated sourceFunction
        (semanticExternalRuntimeAfter
          (externalOperation.request semanticArgs) sourceRuntime
          (semanticIntegerExternalResponse sourceRuntime value))
        (bind sourceEnv decl.fvarId
          (semanticIntegerExternalResponse sourceRuntime value).value)
        nextStore updated nextWitness :=
    stateRelated.bindAfter witnessExtension nextRuntimeRelated' failureClear
      resultFound resultKindAt
      (by simpa [resultKindEq, response, nextWitness] using resultRelated)
      targetSet
  have parameterCount' : imp.params.length = physicalArgs.length := by
    calc
      imp.params.length = externalOperation.signature.params.size :=
        parameterCount
      _ = argumentKinds.size := by simp [operationSignature]
      _ = physicalArgs.length := physicalLength.symm
  have step :
      ExternalLetStepSimulates context sourceFunction target.wasmModule
        hosts.env externals decl continuation
        (targetArguments ++ [.call callIndex]) sourceRuntime
        (semanticExternalRuntimeAfter
          (externalOperation.request semanticArgs) sourceRuntime
          (semanticIntegerExternalResponse sourceRuntime value))
        sourceEnv (semanticIntegerExternalResponse sourceRuntime value).value
        targetStore nextStore targetLocals updated resultIndex witness
        nextWitness := by
    refine ⟨?_, stateRelated, nextStateRelated, ?_⟩
    · simpa [nextRuntimeEq, sourceValueEq, requestEq] using sourceStep
    · intro rest Q tail continued
      simpa [List.append_assoc] using
        wp_external_ready_let externalOperation resultKind tail
          argumentsReady imported spec.hostsSatisfy inBounds contracted
          parameterCount' resultCount operationStep targetSet continued
  have nextBudget :
      nextStore.host.runtime.heap.AddressSpaceBudget
        (remainingBytes - integerAllocationBytes value) := by
    simpa [nextStore, response, replaceRuntime, clearFailure,
      concreteIntegerExternalResponse,
      ConcreteRuntimeState.applyExternalResponse] using remainingBudget
  have nextImplementation :
      nextStore.host.externals.IntegerResultRefines externals := by
    change targetStore.host.externals.IntegerResultRefines externals
    exact invariant.2
  have localUpdate :
      LocalUpdate targetLocals updated resultIndex
        (physicalOfLane response.value) :=
    localUpdate_of_set? targetSet
  have witnessTransport : WitnessTransport witness nextWitness :=
    WitnessTransport.ofExtension witnessExtension
  have capacityTransport :
      HeaderCapacityTransport targetStore.host.runtime.heap
        nextStore.host.runtime.heap witness := by
    have allocatedTransport :=
      HeaderCapacityTransport.allocateInteger targetStore.host.runtime.heap
        allocatedHeap witness value address stateRelated.1.heap.frontier
        allocated
    simpa [nextStore, response, replaceRuntime, clearFailure,
      concreteIntegerExternalResponse,
      ConcreteRuntimeState.applyExternalResponse] using allocatedTransport
  have ordinaryTransport :
      OrdinaryPersistenceTransport sourceRuntime nextRuntime := by
    rw [nextRuntimeEq]
    exact
      semanticIntegerExternalResponse_ordinaryPersistenceTransport
        (declarationExternalRequest declaration semanticArgs) sourceRuntime value
  subst nextRuntime
  subst sourceValue
  subst stepCost
  have closureTables :
      ClosureTablesTransport targetStore nextStore witness nextWitness := {
    hostDispatchPreserved := by
      simp [nextStore, replaceRuntime, clearFailure]
    witnessDispatchPreserved := witnessExtension.closureDispatch
    hostDescriptorsPreserved := by
      simp [nextStore, replaceRuntime, clearFailure]
    witnessDescriptorsPreserved := witnessExtension.closureDescriptors }
  exact ⟨nextStore, updated, nextWitness, physicalOfLane response.value,
    by simpa [requestEq] using step,
    by simp [nextStore, replaceRuntime, clearFailure],
    closureTables, localUpdate, witnessTransport,
    closureAllocationsPersistent, capacityTransport, ordinaryTransport,
    by simp [semanticExternalRuntimeAfter],
    by simp [nextStore, replaceRuntime, clearFailure],
    by simp [nextStore, response, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse],
    ⟨⟨by simpa [requestEq] using updatedFrame, nextBudget⟩,
      nextImplementation⟩⟩

/--
The production compiler, adapter, concrete resolver, and reusable
natural-result implementation law jointly discharge `Int.natAbs`.

The proof constructs the physical arguments, target indices, concrete natural
representation, and post-witness from the generated export and source result;
none of those target artifacts appear in the source admission relation.
-/
theorem
    ConcreteSupportedFunction.externalLetRuntimeRefinesWithCostAndTransports_pureNatural
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    (externals : ExternalImpl)
    {labels : LabelContext} :
    ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
      sourceFunction labels target.wasmModule hosts.env externals
      (PureNaturalExternalSupported context externals)
      (ConcreteBudgetedNaturalExternalFrame sourceFunction externals) := by
  intro sourceRuntime nextRuntime sourceEnv decl continuation sourceValue
    valueCode targetValue targetStore targetLocals resultIndex remainingBytes
    stepCost witness supported stepFits invariant sourceStep stateRelated
    valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨name, args, argumentCode, declarationArgumentCode, argumentKinds,
      semanticArgs, declaration, value,
      valueEq, _family, nonempty, targetFound, targetExternal, valueKind,
      argumentsCompiled, declarationArgumentsCompiled, argumentsEvaluated,
      signature, resultCompiled, semanticCalled, nextRuntimeEq, sourceValueEq,
      stepCostEq⟩
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok (declarationArgumentCode ++ [.call (.declaration name)]) := by
    simp [Fir.Wasm.compileLetValue, valueEq, valueKind,
      declarationArgumentsCompiled,
      targetFound, nonempty, Bind.bind, Except.bind, pure, Except.pure]
  have valueCodeEq :
      valueCode = declarationArgumentCode ++ [.call (.declaration name)] := by
    rw [expectedCompiled] at valueCompiled
    exact (Except.ok.inj valueCompiled).symm
  subst valueCode
  obtain ⟨targetArguments, callIndex, argumentsAdapted, callFound,
      targetValueEq⟩ :=
    instructions_append_declaration_call_eq valueAdapted
  subst targetValue
  obtain ⟨physicalArgs, argumentsReady, physicalLength, argumentsRelated⟩ :=
    constructorArgsReady_of_compileDeclarationArguments spec.localsAligned
      argumentsCompiled declarationArgumentsCompiled argumentsAdapted
      argumentsEvaluated stateRelated
  obtain ⟨concreteArgs, decoded, concreteLength, semanticLength,
      concreteRelated⟩ :=
    argumentsRelated.decodePhysicalLanes 0
  have programTargetFound :
      program.findDecl? name = some declaration := by
    rw [← spec.contextProgram]
    exact targetFound
  obtain ⟨externalOperation, resultKind, imp, operationName,
      operationMatches, resultSignature, imported, inBounds, contracted,
      parameterCount, resultCount⟩ :=
    spec.externalCallSingleton programTargetFound targetExternal callFound signature
  have operationSignature :
      externalOperation.signature =
        { params := argumentKinds, results := #[.tobject] } := by
    have signatureMatch := operationMatches.signature
    rw [signature] at signatureMatch
    exact (Except.ok.inj signatureMatch).symm
  have resultKindEq : resultKind = .tobject := by
    have resultAt :=
      congrArg (fun results : Array AbiKind => results[0]?) resultSignature
    symm
    simpa [operationSignature] using resultAt
  have declarationName : name = declaration.name :=
    operationName.symm.trans operationMatches.name
  have requestEq :
      externalOperation.request semanticArgs =
        declarationExternalRequest declaration semanticArgs := by
    simp [ExternalOperation.request, declarationExternalRequest,
      operationName, declarationName, operationMatches.paramTypes,
      operationMatches.resultType]
  have requestRelated :
      ConcreteExternalRequestRel witness
        (concreteExternalRequest externalOperation resultKind
          concreteArgs.toArray)
        (externalOperation.request semanticArgs) := by
    refine {
      name := rfl
      paramTypes := rfl
      resultType := rfl
      paramTypesSize := operationMatches.paramTypesSize
      paramKindsSize := ?_
      argsSize := ?_
      arguments := ?_ }
    · change externalOperation.signature.params.size = semanticArgs.size
      rw [operationSignature]
      simpa using semanticLength.symm
    · change concreteArgs.toArray.size = semanticArgs.size
      simpa using concreteLength.trans semanticLength.symm
    · intro index kind lane semantic kindAt laneAt semanticAt
      change externalOperation.signature.params[index]? = some kind at kindAt
      change concreteArgs.toArray[index]? = some lane at laneAt
      change semanticArgs[index]? = some semantic at semanticAt
      exact concreteRelated index kind lane semantic
        (by rw [operationSignature] at kindAt; simpa using kindAt)
        (by simpa using laneAt) (by simpa using semanticAt)
  have semanticCalled' :
      externals.call (externalOperation.request semanticArgs) sourceRuntime =
        .ok (semanticNaturalExternalResponse sourceRuntime value) := by
    rw [requestEq]
    exact semanticCalled
  have fits : naturalAllocationBytes value ≤ remainingBytes := by
    simpa [stepCostEq] using stepFits
  have decoded' :
      decodePhysicalLanes 0 externalOperation.signature.params.toList
        physicalArgs = .ok concreteArgs := by
    simpa [operationSignature] using decoded
  obtain ⟨allocatedHeap, word, nextWitness, allocated, operationStep, _,
      witnessExtension, nextRuntimeRelated, resultRelated, remainingBudget,
      closureAllocationsPersistent⟩ :=
    naturalExternalStep_of_budget externalOperation resultKind targetStore
      physicalArgs concreteArgs semanticArgs witness sourceRuntime externals
      value remainingBytes decoded' stateRelated.1 requestRelated invariant.2
      resultKindEq semanticCalled' invariant.1.2 fits
  have resultKindAt :
      (functionBindings sourceFunction)[resultIndex]?.map Prod.snd =
        some (.tobject) := by
    obtain ⟨actualIndex, actualFound, actualKindAt⟩ :=
      spec.localsAligned resultCompiled
    rw [resultFound] at actualFound
    injection actualFound with indexEq
    subst actualIndex
    exact actualKindAt
  let response :=
    concreteNaturalExternalResponse targetStore.host.runtime allocatedHeap word
  let nextStore :=
    replaceRuntime targetStore
      (targetStore.host.runtime.applyExternalResponse
        (concreteExternalRequest externalOperation resultKind
          concreteArgs.toArray)
        response)
  obtain ⟨updated, targetSet, updatedFrame⟩ :=
    invariant.1.1.set?
      (nextRuntime := semanticExternalRuntimeAfter
        (externalOperation.request semanticArgs) sourceRuntime
        (semanticNaturalExternalResponse sourceRuntime value))
      (nextEnv := bind sourceEnv decl.fvarId
        (semanticNaturalExternalResponse sourceRuntime value).value)
      (nextStore := nextStore) (nextWitness := nextWitness)
      (physical := physicalOfLane response.value) resultFound
  have failureClear : nextStore.host.failure? = none := by
    simp [nextStore, replaceRuntime, clearFailure]
  have nextRuntimeRelated' :
      ConcreteRuntimeRel nextStore.host.runtime nextWitness
        (semanticExternalRuntimeAfter
          (externalOperation.request semanticArgs) sourceRuntime
          (semanticNaturalExternalResponse sourceRuntime value)) := by
    simpa [nextStore, response, replaceRuntime, clearFailure] using
      nextRuntimeRelated
  have nextStateRelated :
      StateRelated sourceFunction
        (semanticExternalRuntimeAfter
          (externalOperation.request semanticArgs) sourceRuntime
          (semanticNaturalExternalResponse sourceRuntime value))
        (bind sourceEnv decl.fvarId
          (semanticNaturalExternalResponse sourceRuntime value).value)
        nextStore updated nextWitness :=
    stateRelated.bindAfter witnessExtension nextRuntimeRelated' failureClear
      resultFound resultKindAt
      (by simpa [resultKindEq, response] using resultRelated)
      targetSet
  have parameterCount' : imp.params.length = physicalArgs.length := by
    calc
      imp.params.length = externalOperation.signature.params.size :=
        parameterCount
      _ = argumentKinds.size := by simp [operationSignature]
      _ = physicalArgs.length := physicalLength.symm
  have step :
      ExternalLetStepSimulates context sourceFunction target.wasmModule
        hosts.env externals decl continuation
        (targetArguments ++ [.call callIndex]) sourceRuntime
        (semanticExternalRuntimeAfter
          (externalOperation.request semanticArgs) sourceRuntime
          (semanticNaturalExternalResponse sourceRuntime value))
        sourceEnv (semanticNaturalExternalResponse sourceRuntime value).value
        targetStore nextStore targetLocals updated resultIndex witness
        nextWitness := by
    refine ⟨?_, stateRelated, nextStateRelated, ?_⟩
    · simpa [nextRuntimeEq, sourceValueEq, requestEq] using sourceStep
    · intro rest Q tail continued
      simpa [List.append_assoc] using
        wp_external_ready_let externalOperation resultKind tail
          argumentsReady imported spec.hostsSatisfy inBounds contracted
          parameterCount' resultCount operationStep targetSet continued
  have nextBudget :
      nextStore.host.runtime.heap.AddressSpaceBudget
        (remainingBytes - naturalAllocationBytes value) := by
    simpa [nextStore, response, replaceRuntime, clearFailure,
      concreteNaturalExternalResponse,
      ConcreteRuntimeState.applyExternalResponse] using remainingBudget
  have nextImplementation :
      FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
        nextStore.host.externals externals := by
    change
      FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
        targetStore.host.externals externals
    exact invariant.2
  have localUpdate :
      LocalUpdate targetLocals updated resultIndex
        (physicalOfLane response.value) :=
    localUpdate_of_set? targetSet
  have witnessTransport : WitnessTransport witness nextWitness :=
    WitnessTransport.ofExtension witnessExtension
  have capacityTransport :
      HeaderCapacityTransport targetStore.host.runtime.heap
        nextStore.host.runtime.heap witness := by
    have allocatedTransport :=
      HeaderCapacityTransport.allocateNatural targetStore.host.runtime.heap
        allocatedHeap witness value word stateRelated.1.heap.frontier allocated
    simpa [nextStore, response, replaceRuntime, clearFailure,
      concreteNaturalExternalResponse,
      ConcreteRuntimeState.applyExternalResponse] using allocatedTransport
  have ordinaryTransport :
      OrdinaryPersistenceTransport sourceRuntime nextRuntime := by
    rw [nextRuntimeEq]
    exact
      semanticNaturalExternalResponse_ordinaryPersistenceTransport
        (declarationExternalRequest declaration semanticArgs) sourceRuntime value
  subst nextRuntime
  subst sourceValue
  subst stepCost
  have closureTables :
      ClosureTablesTransport targetStore nextStore witness nextWitness := {
    hostDispatchPreserved := by
      simp [nextStore, replaceRuntime, clearFailure]
    witnessDispatchPreserved := witnessExtension.closureDispatch
    hostDescriptorsPreserved := by
      simp [nextStore, replaceRuntime, clearFailure]
    witnessDescriptorsPreserved := witnessExtension.closureDescriptors }
  exact ⟨nextStore, updated, nextWitness, physicalOfLane response.value,
    by simpa [requestEq] using step,
    by simp [nextStore, replaceRuntime, clearFailure],
    closureTables, localUpdate, witnessTransport,
    closureAllocationsPersistent, capacityTransport, ordinaryTransport,
    by simp [semanticExternalRuntimeAfter],
    by simp [nextStore, replaceRuntime, clearFailure],
    by simp [nextStore, response, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse],
    ⟨⟨by simpa [requestEq] using updatedFrame, nextBudget⟩,
      nextImplementation⟩⟩

/--
Compiler-shaped correctness for the admitted pure scalar-result family,
initially `Int.decLt`.

The semantic scalar determines the result ABI and exact lane. Production
compilation, adaptation, static resolution, operand decoding, and destination
binding are all reconstructed internally, while the heap budget and witness
remain unchanged.
-/
theorem
    ConcreteSupportedFunction.externalLetRuntimeRefinesWithCostAndTransports_pureScalar
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    (externals : ExternalImpl)
    {labels : LabelContext} :
    ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
      sourceFunction labels target.wasmModule hosts.env externals
      (PureScalarExternalSupported context externals)
      (ConcreteBudgetedScalarExternalFrame sourceFunction externals) := by
  intro sourceRuntime nextRuntime sourceEnv decl continuation sourceValue
    valueCode targetValue targetStore targetLocals resultIndex remainingBytes
    stepCost witness supported _stepFits invariant sourceStep stateRelated
    valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨name, args, argumentCode, declarationArgumentCode, argumentKinds,
      semanticArgs, declaration, scalar,
      valueEq, _family, nonempty, targetFound, targetExternal, valueKind,
      argumentsCompiled, declarationArgumentsCompiled, argumentsEvaluated,
      signature, resultCompiled, semanticCalled, nextRuntimeEq, sourceValueEq,
      stepCostEq⟩
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok (declarationArgumentCode ++ [.call (.declaration name)]) := by
    simp [Fir.Wasm.compileLetValue, valueEq, valueKind,
      declarationArgumentsCompiled,
      targetFound, nonempty, Bind.bind, Except.bind, pure, Except.pure]
  have valueCodeEq :
      valueCode = declarationArgumentCode ++ [.call (.declaration name)] := by
    rw [expectedCompiled] at valueCompiled
    exact (Except.ok.inj valueCompiled).symm
  subst valueCode
  obtain ⟨targetArguments, callIndex, argumentsAdapted, callFound,
      targetValueEq⟩ :=
    instructions_append_declaration_call_eq valueAdapted
  subst targetValue
  obtain ⟨physicalArgs, argumentsReady, physicalLength, argumentsRelated⟩ :=
    constructorArgsReady_of_compileDeclarationArguments spec.localsAligned
      argumentsCompiled declarationArgumentsCompiled argumentsAdapted
      argumentsEvaluated stateRelated
  obtain ⟨concreteArgs, decoded, concreteLength, semanticLength,
      concreteRelated⟩ :=
    argumentsRelated.decodePhysicalLanes 0
  have programTargetFound :
      program.findDecl? name = some declaration := by
    rw [← spec.contextProgram]
    exact targetFound
  obtain ⟨externalOperation, resultKind, imp, operationName,
      operationMatches, resultSignature, imported, inBounds, contracted,
      parameterCount, resultCount⟩ :=
    spec.externalCallSingleton programTargetFound targetExternal callFound signature
  have operationSignature :
      externalOperation.signature = {
        params := argumentKinds
        results := #[scalar.kind.abiKind] } := by
    have signatureMatch := operationMatches.signature
    rw [signature] at signatureMatch
    exact (Except.ok.inj signatureMatch).symm
  have resultKindEq : resultKind = scalar.kind.abiKind := by
    have resultAt :=
      congrArg (fun results : Array AbiKind => results[0]?) resultSignature
    symm
    simpa [operationSignature] using resultAt
  have declarationName : name = declaration.name :=
    operationName.symm.trans operationMatches.name
  have requestEq :
      externalOperation.request semanticArgs =
        declarationExternalRequest declaration semanticArgs := by
    simp [ExternalOperation.request, declarationExternalRequest,
      operationName, declarationName, operationMatches.paramTypes,
      operationMatches.resultType]
  have requestRelated :
      ConcreteExternalRequestRel witness
        (concreteExternalRequest externalOperation resultKind
          concreteArgs.toArray)
        (externalOperation.request semanticArgs) := by
    refine {
      name := rfl
      paramTypes := rfl
      resultType := rfl
      paramTypesSize := operationMatches.paramTypesSize
      paramKindsSize := ?_
      argsSize := ?_
      arguments := ?_ }
    · change externalOperation.signature.params.size = semanticArgs.size
      rw [operationSignature]
      simpa using semanticLength.symm
    · change concreteArgs.toArray.size = semanticArgs.size
      simpa using concreteLength.trans semanticLength.symm
    · intro index kind lane semantic kindAt laneAt semanticAt
      change externalOperation.signature.params[index]? = some kind at kindAt
      change concreteArgs.toArray[index]? = some lane at laneAt
      change semanticArgs[index]? = some semantic at semanticAt
      exact concreteRelated index kind lane semantic
        (by rw [operationSignature] at kindAt; simpa using kindAt)
        (by simpa using laneAt) (by simpa using semanticAt)
  have semanticCalled' :
      externals.call (externalOperation.request semanticArgs) sourceRuntime =
        .ok (semanticScalarExternalResponse sourceRuntime scalar) := by
    rw [requestEq]
    exact semanticCalled
  have decoded' :
      decodePhysicalLanes 0 externalOperation.signature.params.toList
        physicalArgs = .ok concreteArgs := by
    simpa [operationSignature] using decoded
  obtain ⟨operationStep, _, nextRuntimeRelated, resultRelated⟩ :=
    scalarExternalStep externalOperation resultKind targetStore physicalArgs
      concreteArgs semanticArgs witness sourceRuntime externals scalar decoded'
      stateRelated.1 requestRelated invariant.2 resultKindEq semanticCalled'
  have resultKindAt :
      (functionBindings sourceFunction)[resultIndex]?.map Prod.snd =
        some scalar.kind.abiKind := by
    obtain ⟨actualIndex, actualFound, actualKindAt⟩ :=
      spec.localsAligned resultCompiled
    rw [resultFound] at actualFound
    injection actualFound with indexEq
    subst actualIndex
    exact actualKindAt
  let response :=
    concreteScalarExternalResponse targetStore.host.runtime scalar
  let nextStore :=
    replaceRuntime targetStore
      (targetStore.host.runtime.applyExternalResponse
        (concreteExternalRequest externalOperation resultKind
          concreteArgs.toArray)
        response)
  obtain ⟨updated, targetSet, updatedFrame⟩ :=
    invariant.1.1.set?
      (nextRuntime := semanticExternalRuntimeAfter
        (externalOperation.request semanticArgs) sourceRuntime
        (semanticScalarExternalResponse sourceRuntime scalar))
      (nextEnv := bind sourceEnv decl.fvarId
        (semanticScalarExternalResponse sourceRuntime scalar).value)
      (nextStore := nextStore) (nextWitness := witness)
      (physical := physicalOfLane response.value) resultFound
  have failureClear : nextStore.host.failure? = none := by
    simp [nextStore, replaceRuntime, clearFailure]
  have nextRuntimeRelated' :
      ConcreteRuntimeRel nextStore.host.runtime witness
        (semanticExternalRuntimeAfter
          (externalOperation.request semanticArgs) sourceRuntime
          (semanticScalarExternalResponse sourceRuntime scalar)) := by
    simpa [nextStore, response, replaceRuntime, clearFailure] using
      nextRuntimeRelated
  have nextStateRelated :
      StateRelated sourceFunction
        (semanticExternalRuntimeAfter
          (externalOperation.request semanticArgs) sourceRuntime
          (semanticScalarExternalResponse sourceRuntime scalar))
        (bind sourceEnv decl.fvarId
          (semanticScalarExternalResponse sourceRuntime scalar).value)
        nextStore updated witness :=
    stateRelated.bindAfter (.refl witness) nextRuntimeRelated' failureClear
      resultFound resultKindAt
      (by simpa [resultKindEq, response] using resultRelated)
      targetSet
  have parameterCount' : imp.params.length = physicalArgs.length := by
    calc
      imp.params.length = externalOperation.signature.params.size :=
        parameterCount
      _ = argumentKinds.size := by simp [operationSignature]
      _ = physicalArgs.length := physicalLength.symm
  have step :
      ExternalLetStepSimulates context sourceFunction target.wasmModule
        hosts.env externals decl continuation
        (targetArguments ++ [.call callIndex]) sourceRuntime
        (semanticExternalRuntimeAfter
          (externalOperation.request semanticArgs) sourceRuntime
          (semanticScalarExternalResponse sourceRuntime scalar))
        sourceEnv (semanticScalarExternalResponse sourceRuntime scalar).value
        targetStore nextStore targetLocals updated resultIndex witness
        witness := by
    refine ⟨?_, stateRelated, nextStateRelated, ?_⟩
    · simpa [nextRuntimeEq, sourceValueEq, requestEq] using sourceStep
    · intro rest Q tail continued
      simpa [List.append_assoc] using
        wp_external_ready_let externalOperation resultKind tail
          argumentsReady imported spec.hostsSatisfy inBounds contracted
          parameterCount' resultCount operationStep targetSet continued
  have nextBudget :
      nextStore.host.runtime.heap.AddressSpaceBudget remainingBytes := by
    simpa [nextStore, response, replaceRuntime, clearFailure,
      concreteScalarExternalResponse,
      ConcreteRuntimeState.applyExternalResponse] using invariant.1.2
  have nextImplementation :
      FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
        nextStore.host.externals externals := by
    change
      FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
        targetStore.host.externals externals
    exact invariant.2
  have localUpdate :
      LocalUpdate targetLocals updated resultIndex
        (physicalOfLane response.value) :=
    localUpdate_of_set? targetSet
  have capacityTransport :
      HeaderCapacityTransport targetStore.host.runtime.heap
        nextStore.host.runtime.heap witness := by
    simpa [nextStore, response, replaceRuntime, clearFailure,
      concreteScalarExternalResponse,
      ConcreteRuntimeState.applyExternalResponse] using
      (HeaderCapacityTransport.refl targetStore.host.runtime.heap witness)
  have ordinaryTransport :
      OrdinaryPersistenceTransport sourceRuntime nextRuntime := by
    rw [nextRuntimeEq]
    exact
      semanticScalarExternalResponse_ordinaryPersistenceTransport
        (declarationExternalRequest declaration semanticArgs) sourceRuntime
        scalar
  subst nextRuntime
  subst sourceValue
  subst stepCost
  have closureTables :
      ClosureTablesTransport targetStore nextStore witness witness := {
    hostDispatchPreserved := by
      simp [nextStore, replaceRuntime, clearFailure]
    witnessDispatchPreserved := rfl
    hostDescriptorsPreserved := by
      simp [nextStore, replaceRuntime, clearFailure]
    witnessDescriptorsPreserved := rfl }
  exact ⟨nextStore, updated, witness, physicalOfLane response.value,
    by simpa [requestEq] using step,
    by simp [nextStore, replaceRuntime, clearFailure],
    closureTables, localUpdate, WitnessTransport.refl witness,
    ClosureAllocationsPersistent.refl witness, capacityTransport,
    ordinaryTransport,
    by simp [semanticExternalRuntimeAfter],
    by simp [nextStore, replaceRuntime, clearFailure],
    by simp [nextStore, response, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse],
    ⟨⟨by simpa [requestEq] using updatedFrame, nextBudget⟩,
      nextImplementation⟩⟩

/-- Uniform runtime laws with the same resource invariant compose by source
admission disjunction. This is the structural bridge for mixed direct-value
spines; it combines verified operation families without constructing a
source/target certificate. -/
theorem DirectLetRuntimeRefines.or
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Left Right : LCNF.LetDecl .impure → Prop}
    {Invariant :
      RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (left :
      DirectLetRuntimeRefines context sourceModule sourceFunction labels module
        hostEnv Left Invariant)
    (right :
      DirectLetRuntimeRefines context sourceModule sourceFunction labels module
        hostEnv Right Invariant) :
    DirectLetRuntimeRefines context sourceModule sourceFunction labels module
      hostEnv (fun decl => Left decl ∨ Right decl) Invariant := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex witness supported
    invariant sourceStep stateRelated valueCompiled valueAdapted resultFound
  cases supported with
  | inl leftSupported =>
      exact left leftSupported invariant sourceStep stateRelated valueCompiled
        valueAdapted resultFound
  | inr rightSupported =>
      exact right rightSupported invariant sourceStep stateRelated valueCompiled
        valueAdapted resultFound

/-- Cost-indexed runtime laws compose when they use the same source cost
function and indexed invariant. -/
theorem DirectLetRuntimeRefinesWithCost.or
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Left Right : LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (left :
      DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
        module hostEnv Left letCost Invariant)
    (right :
      DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
        module hostEnv Right letCost Invariant) :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      module hostEnv (fun decl => Left decl ∨ Right decl) letCost Invariant := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep stateRelated valueCompiled
    valueAdapted resultFound
  cases supported with
  | inl leftSupported =>
      exact left leftSupported stepFits invariant sourceStep stateRelated
        valueCompiled valueAdapted resultFound
  | inr rightSupported =>
      exact right rightSupported stepFits invariant sourceStep stateRelated
        valueCompiled valueAdapted resultFound

/--
One compiler-produced immediate literal is simulated by its generated
constant and destination write. No host call, heap transition, or witness
extension is involved.
-/
theorem letStepSimulates_immediateLiteral
    {context : Fir.Wasm.Context}
    {sourceFunction : Fir.Wasm.Function}
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {initial : Wasm.Store Host} {locals updated : Wasm.Locals}
    {resultIndex : Nat} {witness : RefinementWitness}
    {literal : LCNF.LitValue} {kind : AbiKind}
    (shape : ImmediateLiteralKind literal kind)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl sourceRuntime
        shape.sourceValue)
    (initialRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals witness)
    (resultFound :
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex)
    (resultKindAt :
      (functionBindings sourceFunction)[resultIndex]?.map Prod.snd =
        some kind)
    (targetSet :
      locals.set? resultIndex shape.physical = some updated) :
    LetStepSimulates context sourceFunction module hostEnv decl
      [shape.targetInstruction]
      sourceRuntime sourceRuntime sourceEnv shape.sourceValue initial initial
      locals updated resultIndex witness witness := by
  have nextRelated :
      StateRelated sourceFunction sourceRuntime
        (bind sourceEnv decl.fvarId shape.sourceValue) initial updated witness := by
    have bound :=
      initialRelated.bindPhysical resultFound resultKindAt
        (shape.physicalRelated witness) targetSet
    simpa [initialRelated.clearFailure] using bound
  refine ⟨sourceStep, initialRelated, nextRelated, ?_⟩
  intro rest Q tail continued
  exact shape.wp_let targetSet continued

/--
One zero-argument local alias is simulated by the generated `local.get` /
`local.set` pair.  No host operation or heap transition is involved.
-/
theorem letStepSimulates_localAlias
    {context : Fir.Wasm.Context} {sourceFunction : Fir.Wasm.Function}
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    {sourceId : FVarId} {kind : AbiKind}
    {sourceRuntime : RuntimeState} {sourceValue : Value}
    {initial : Wasm.Store Host} {locals updated : Wasm.Locals}
    {sourceIndex resultIndex : Nat} {physical : Wasm.Value}
    {witness : RefinementWitness}
    (valueEq : decl.value = .fvar sourceId #[])
    (sourceLookup : lookup sourceEnv sourceId = some sourceValue)
    (initialRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals witness)
    (resultFound :
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex)
    (resultKindAt :
      (functionBindings sourceFunction)[resultIndex]?.map Prod.snd = some kind)
    (sourcePhysical : locals.get sourceIndex = some physical)
    (physicalRelated :
      PhysicalValueRel witness kind physical sourceValue)
    (targetSet : locals.set? resultIndex physical = some updated) :
    LetStepSimulates context sourceFunction module hostEnv decl
      [.localGet sourceIndex]
      sourceRuntime sourceRuntime sourceEnv sourceValue initial initial locals
      updated resultIndex witness witness := by
  have nextRelated :
      StateRelated sourceFunction sourceRuntime
        (bind sourceEnv decl.fvarId sourceValue) initial updated witness := by
    have bound := initialRelated.bindPhysical resultFound resultKindAt
      physicalRelated targetSet
    simpa [initialRelated.clearFailure] using bound
  refine ⟨?_, initialRelated, nextRelated, ?_⟩
  · unfold SourceLetResult
    have sourceLookupValue :
        lookupValue sourceEnv sourceId = .ok sourceValue := by
      simp [lookupValue, sourceLookup]
    have emptyArgs : evalArgs sourceEnv #[] = .ok #[] := by
      unfold evalArgs
      simp
      rfl
    simp only [evalLetValue, valueEq]
    rw [sourceLookupValue, emptyArgs]
    change
      Except.ok (sourceRuntime, LetAction.value sourceValue) =
        Except.ok (sourceRuntime, LetAction.value sourceValue)
    rfl
  · intro rest Q tail continued
    simp only [List.singleton_append, Wasm.wp_localGet_cons]
    have sourcePhysicalWithTail :
        ({ locals with values := tail } : Wasm.Locals).get sourceIndex =
          some physical := by
      simpa [Wasm.Locals.get] using sourcePhysical
    rw [sourcePhysicalWithTail]
    exact FirTalos.Concrete.wp_localSet_of_set targetSet continued

/-- Cost-zero indexed instance for local aliases. The generated local copy
leaves the concrete heap and therefore the complete address-space budget
unchanged. -/
theorem directLetRuntimeRefinesWithCost_localAlias
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    (localsAligned : LocalLayoutAligned context sourceFunction) :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      module hostEnv (LocalAliasSupported context) directLetAllocationCost
      (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ budgeted sourceStep stateRelated valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨sourceId, kind, valueEq, resultKind, sourceCompiled, resultCompiled⟩
  have sourceFacts :
      nextRuntime = sourceRuntime ∧
        lookup sourceEnv sourceId = some sourceValue := by
    unfold SourceLetResult at sourceStep
    simp only [evalLetValue, valueEq] at sourceStep
    have emptyArgs : evalArgs sourceEnv #[] = .ok #[] := by
      unfold evalArgs
      simp
      rfl
    cases sourceLookupEq : lookup sourceEnv sourceId with
    | none =>
        have lookupFailed :
            lookupValue sourceEnv sourceId =
              .error (.unknownVar sourceId) := by
          simp [lookupValue, sourceLookupEq]
        rw [lookupFailed] at sourceStep
        contradiction
    | some actual =>
        have lookupSucceeded :
            lookupValue sourceEnv sourceId = .ok actual := by
          simp [lookupValue, sourceLookupEq]
        rw [lookupSucceeded, emptyArgs] at sourceStep
        have pairEq :
            (sourceRuntime, LetAction.value actual) =
              (nextRuntime, LetAction.value sourceValue) := by
          change
            Except.ok (sourceRuntime, LetAction.value actual) =
              Except.ok (nextRuntime, LetAction.value sourceValue)
            at sourceStep
          exact Except.ok.inj sourceStep
        have runtimeEq : sourceRuntime = nextRuntime :=
          congrArg Prod.fst pairEq
        have actionEq :
            LetAction.value actual = LetAction.value sourceValue :=
          congrArg Prod.snd pairEq
        have actualEq : actual = sourceValue :=
          LetAction.value.inj actionEq
        exact ⟨runtimeEq.symm, congrArg some actualEq⟩
  rcases sourceFacts with ⟨rfl, sourceLookup⟩
  obtain ⟨sourceIndex, sourceFound, sourceKindAt⟩ :=
    localsAligned sourceCompiled
  obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
    localsAligned resultCompiled
  rw [resultFound] at alignedResultFound
  injection alignedResultFound with resultIndexEq
  subst alignedResultIndex
  obtain ⟨physical, sourcePhysical, physicalRelated⟩ :=
    stateRelated.resolve sourceLookup sourceFound sourceKindAt
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet sourceId] := by
    have emptyCompiled :
        Fir.Wasm.compileArgs context #[] = .ok ([], #[]) := by
      rfl
    simp [Fir.Wasm.compileLetValue, valueEq, resultKind, sourceCompiled,
      emptyCompiled]
    rfl
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  have expectedAdapted :
      instructions sourceModule sourceFunction labels [.localGet sourceId] =
        .ok [.localGet sourceIndex] := by
    have sourceFound' :
        findFVar?
            (sourceFunction.params.toList ++ sourceFunction.locals.toList)
            sourceId =
          some sourceIndex := by
      simpa [functionBindings] using sourceFound
    simp [instructions, instruction, sourceFound']
    rfl
  rw [expectedAdapted] at valueAdapted
  injection valueAdapted with targetValueEq
  subst targetValue
  obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
    budgeted.1.set? (nextRuntime := nextRuntime)
      (nextEnv := bind sourceEnv decl.fvarId sourceValue)
      (nextStore := targetStore) (nextWitness := witness)
      (physical := physical) resultFound
  have costZero : directLetAllocationCost decl = 0 := by
    simp [directLetAllocationCost, valueEq]
  exact ⟨targetStore, updated, witness,
    letStepSimulates_localAlias valueEq sourceLookup stateRelated resultFound
      resultKindAt sourcePhysical physicalRelated targetSet,
    rfl, rfl, rfl, nextFrameAligned, by simpa [costZero] using budgeted.2⟩

/-- Cost-zero indexed instance for immediate integer and `USize` literals.
The generated constant/local write preserves the entire heap budget. -/
theorem ConcreteSupportedExport.directLetRuntimeRefinesWithCost_immediateLiteral
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (ImmediateLiteralSupported context)
      directLetAllocationCost
      (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ budgeted sourceStep stateRelated valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨literal, resultKind, valueEq, valueKind, resultCompiled, shape⟩
  obtain ⟨rfl, rfl⟩ :=
    sourceLetResult_immediateLiteral_eq shape valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [shape.symbolicInstruction] :=
    shape.compileLetValue_eq valueEq valueKind
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  have expectedAdapted :
      instructions sourceModule sourceFunction labels
          [shape.symbolicInstruction] =
        .ok [shape.targetInstruction] :=
    shape.instructions_eq
  rw [expectedAdapted] at valueAdapted
  injection valueAdapted with targetValueEq
  subst targetValue
  obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
    spec.localsAligned resultCompiled
  rw [resultFound] at alignedResultFound
  injection alignedResultFound with resultIndexEq
  subst alignedResultIndex
  obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
    budgeted.1.set?
      (nextRuntime := nextRuntime)
      (nextEnv := bind sourceEnv decl.fvarId shape.sourceValue)
      (nextStore := targetStore)
      (nextWitness := witness)
      (physical := shape.physical) resultFound
  have costZero : directLetAllocationCost decl = 0 := by
    cases shape <;> simp [directLetAllocationCost, valueEq]
  exact ⟨targetStore, updated, witness,
    letStepSimulates_immediateLiteral shape sourceStep stateRelated resultFound
      resultKindAt targetSet,
    rfl, rfl, rfl, nextFrameAligned, by simpa [costZero] using budgeted.2⟩

/--
Cost-indexed runtime-law instance for representation-polymorphic natural
literals.

`naturalAllocationBytes` selects zero cost or a variable limb-object extent
from the source value. The constructive allocator
returns both the exact concrete representation and its residual budget; the
ordinary generated literal-call theorem then establishes the related
continuation state.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefines_naturalLiteral
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (NaturalLiteralSupported context)
      directLetAllocationCost (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported allocationFits budgeted sourceStep stateRelated valueCompiled
    valueAdapted resultFound
  rcases supported with
    ⟨value, valueEq, valueKind, resultCompiled⟩
  have naturalFits :
      naturalAllocationBytes value ≤ remainingBytes := by
    simpa [directLetAllocationCost, valueEq] using allocationFits
  obtain ⟨heap, word, allocated, remainingBudget⟩ :=
    stateRelated.1.heap.frontier.allocateNatural_eq_ok_of_budget value
      budgeted.2 naturalFits
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.call (.runtime (.literal (.nat value) .tobject))] :=
    compileLetValue_naturalLiteral valueEq valueKind
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  cases callFound :
      callIndex? sourceModule
        (.runtime (.literal (.nat value) .tobject)) with
  | none =>
      simp [instructions, instruction, callFound] at valueAdapted
  | some callIndex =>
      have expectedAdapted :
          instructions sourceModule sourceFunction labels
              [.call (.runtime (.literal (.nat value) .tobject))] =
            .ok [.call callIndex] := by
        simp [instructions, instruction, callFound]
        rfl
      rw [expectedAdapted] at valueAdapted
      injection valueAdapted with targetValueEq
      subst targetValue
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨updated, targetSet⟩ :=
        FirTalos.Correctness.locals_set?_exists
          (locals := targetLocals)
          (budgeted.1.validIndex resultFound)
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        spec.naturalLiteralCall callFound
      obtain ⟨nextWitness, extension, _closureAllocationsPersistent,
          nextRuntimeRelated, valueRelated, step⟩ :=
        letStepSimulates_naturalLiteral (context := context) valueEq stateRelated
          resultFound resultKindAt allocated imported spec.hostsSatisfy
          inBounds contracted params results targetSet
      obtain ⟨runtimeEq, sourceValueEq⟩ :=
        SourceLetResult.deterministic sourceStep step.1
      subst nextRuntime
      subst sourceValue
      have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
      have nextFrame :
          ConcreteLocalFrameAligned sourceFunction
            (literal sourceRuntime (.nat value)).1
            (bind sourceEnv decl.fvarId
              (literal sourceRuntime (.nat value)).2)
            (replaceHeap targetStore heap) updated nextWitness :=
        ⟨lengths.1.trans budgeted.1.1, lengths.2.trans budgeted.1.2⟩
      have nextBudget :
          (replaceHeap targetStore heap).host.runtime.heap.AddressSpaceBudget
            (remainingBytes - naturalAllocationBytes value) := by
        simpa [replaceHeap, clearFailure] using remainingBudget
      exact ⟨replaceHeap targetStore heap, updated, nextWitness, step,
        by simp [replaceHeap, clearFailure],
        by simp [replaceHeap, clearFailure], extension.closureDescriptors,
        nextFrame, by
          simpa [directLetAllocationCost, valueEq] using nextBudget⟩

/--
Cost-indexed runtime-law instance for allocating UTF-8 String literals.

The source declaration determines its exact aligned allocation cost.
`ConcreteBudgetedLocalFrame` supplies that headroom and the local-frame shape;
the concrete allocator returns the residual budget that is paired with the
generated call/local-write simulation for the continuation.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefines_stringLiteral
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (StringLiteralSupported context)
      directLetAllocationCost (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported allocationFits budgeted sourceStep stateRelated valueCompiled
    valueAdapted resultFound
  rcases supported with
    ⟨value, valueEq, valueKind, resultCompiled⟩
  have stringFits :
      align8 (headerBytes + containerExtent (stringUtf8Bytes value).length) ≤
        remainingBytes := by
    simpa [directLetAllocationCost, valueEq] using allocationFits
  obtain ⟨heap, word, allocated, remainingBudget⟩ :=
    stateRelated.1.heap.frontier.allocateString_eq_ok_of_budget value
      budgeted.2 stringFits
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.call (.runtime (.literal (.str value) .object))] :=
    compileLetValue_stringLiteral valueEq valueKind
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  cases callFound :
      callIndex? sourceModule
        (.runtime (.literal (.str value) .object)) with
  | none =>
      simp [instructions, instruction, callFound] at valueAdapted
  | some callIndex =>
      have expectedAdapted :
          instructions sourceModule sourceFunction labels
              [.call (.runtime (.literal (.str value) .object))] =
            .ok [.call callIndex] := by
        simp [instructions, instruction, callFound]
        rfl
      rw [expectedAdapted] at valueAdapted
      injection valueAdapted with targetValueEq
      subst targetValue
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨updated, targetSet⟩ :=
        FirTalos.Correctness.locals_set?_exists
          (locals := targetLocals)
          (budgeted.1.validIndex resultFound)
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        spec.stringLiteralCall callFound
      obtain ⟨nextWitness, extension, _closureAllocationsPersistent,
          nextRuntimeRelated, valueRelated, step⟩ :=
        letStepSimulates_stringLiteral (context := context) valueEq stateRelated
          resultFound resultKindAt allocated imported spec.hostsSatisfy
          inBounds contracted params results targetSet
      obtain ⟨runtimeEq, sourceValueEq⟩ :=
        SourceLetResult.deterministic sourceStep step.1
      subst nextRuntime
      subst sourceValue
      have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
      have nextFrame :
          ConcreteLocalFrameAligned sourceFunction
            (literal sourceRuntime (.str value)).1
            (bind sourceEnv decl.fvarId
              (literal sourceRuntime (.str value)).2)
            (replaceHeap targetStore heap) updated nextWitness :=
        ⟨lengths.1.trans budgeted.1.1, lengths.2.trans budgeted.1.2⟩
      have nextBudget :
          (replaceHeap targetStore heap).host.runtime.heap.AddressSpaceBudget
            (remainingBytes -
              align8
                (headerBytes + containerExtent (stringUtf8Bytes value).length)) := by
        simpa [replaceHeap, clearFailure] using remainingBudget
      exact ⟨replaceHeap targetStore heap, updated, nextWitness, step,
        by simp [replaceHeap, clearFailure],
        by simp [replaceHeap, clearFailure], extension.closureDescriptors,
        nextFrame, by
          simpa [directLetAllocationCost, valueEq] using nextBudget⟩

/--
Cost-indexed runtime-law instance for nonempty constructor allocations.

Source evaluation supplies the semantic arguments and allocation result.
Production compilation/adaptation and `StateRelated` derive the mixed
local/erased physical prefix. The constructive concrete constructor theorem
then returns the generated step together with the exact residual layout
budget.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefines_nonemptyConstructor
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (NonemptyConstructorSupported context)
      directLetAllocationCost (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported allocationFits budgeted sourceStep stateRelated valueCompiled
    valueAdapted resultFound
  rcases supported with
    ⟨info, args, argumentCode, fieldKinds, resultKind, valueEq, tagFits,
      valueKind, argumentsCompiled, resultCompiled, operationWellFormed,
      nonempty, objectFieldsFit, usizeFieldsFit, scalarBytesFit⟩
  obtain ⟨semanticArgs, evaluated, semanticStep⟩ :=
    sourceLetResult_constructor_eq valueEq sourceStep
  have operationFacts :
      (info.size = fieldKinds.size ∧
        fieldKinds.all AbiKind.isObjectField = true) ∧
        (constructorKind info).refines resultKind = true := by
    simpa [RuntimeOp.abiWellFormed] using operationWellFormed
  have semanticArity : semanticArgs.size = info.size := by
    by_contra mismatch
    simp [allocCtor, mismatch, Bind.bind, Except.bind] at semanticStep
  have tagFits' : info.cidx < UInt32.size := by
    simpa [Fir.Wasm.constructorTagFitsI32] using tagFits
  have constructorFits :
      (ConstructorLayout.ofInfo info).allocationBytes ≤ remainingBytes := by
    simpa [directLetAllocationCost, valueEq] using allocationFits
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok (argumentCode ++
          [.call (.runtime (.allocCtor info fieldKinds resultKind))]) :=
    compileLetValue_constructor valueEq tagFits valueKind argumentsCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨targetArguments, callIndex, argumentsAdapted, callFound,
      targetValueEq⟩ :=
    instructions_append_call_eq valueAdapted
  subst targetValue
  obtain ⟨physicalArgs, argumentsReady, physicalArity, argumentsRelated⟩ :=
    constructorArgsReady_of_compileArgs spec.localsAligned argumentsCompiled
      argumentsAdapted evaluated stateRelated
  obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
    spec.localsAligned resultCompiled
  rw [resultFound] at alignedResultFound
  injection alignedResultFound with resultIndexEq
  subst alignedResultIndex
  obtain ⟨nextStore, word, nextWitness, operation, externalsPreserved,
      _hostDispatchPreserved, hostDescriptorsPreserved,
      _witnessDispatchPreserved, witnessDescriptorsPreserved, _wasmGlobals,
      _hostStaticLayout, extension, _closureAllocationsPersistent,
      nextRuntimeRelated, failureClear,
      valueRelated, _capacityValue, _capacityTransport, remainingBudget,
      _witnessEq⟩ :=
    constructorNonemptyStep_of_budget stateRelated.1 physicalArity
      argumentsRelated semanticStep semanticArity operationFacts.1.1.symm
      operationFacts.1.2 nonempty tagFits' objectFieldsFit usizeFieldsFit
      scalarBytesFit operationFacts.2 budgeted.2 constructorFits
  obtain ⟨updated, targetSet⟩ :=
    FirTalos.Correctness.locals_set?_exists
      (locals := targetLocals)
      (budgeted.1.validIndex resultFound)
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    spec.allocCtorCall callFound
  have physicalParams : imp.params.length = physicalArgs.length :=
    params.trans physicalArity.symm
  have step :=
    letStepSimulates_constructorArgs (context := context) valueEq evaluated
      semanticStep stateRelated resultFound resultKindAt argumentsReady imported
      spec.hostsSatisfy inBounds contracted physicalParams results operation
      extension nextRuntimeRelated failureClear valueRelated targetSet
  have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
  have nextFrame :
      ConcreteLocalFrameAligned sourceFunction nextRuntime
        (bind sourceEnv decl.fvarId sourceValue) nextStore updated
        nextWitness :=
    ⟨lengths.1.trans budgeted.1.1, lengths.2.trans budgeted.1.2⟩
  exact ⟨nextStore, updated, nextWitness, step, externalsPreserved,
    hostDescriptorsPreserved, witnessDescriptorsPreserved, nextFrame, by
      simpa [directLetAllocationCost, valueEq] using remainingBudget⟩

/--
Cost-indexed runtime-law instance for direct `USize` projections.

The generated reader only clears the host failure slot and leaves the concrete
heap unchanged, so the declaration has zero allocation cost and preserves the
complete residual address-space budget.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefinesWithCost_usizeProjection
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (USizeProjectionSupported context)
      directLetAllocationCost
      (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ budgeted sourceStep stateRelated valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨index, objectId, objectKind, valueEq, resultKind, objectCompiled,
      objectRefines, resultCompiled⟩
  obtain ⟨sourceObject, value, rfl, rfl, sourceLookup, projected⟩ :=
    sourceLetResult_usizeProjection_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId,
          .call (.runtime (.usizeProj index))] :=
    compileLetValue_usizeProjection valueEq resultKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId]) (operation := .usizeProj index) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          obtain ⟨info, fieldKinds, descriptor⟩ :=
            FirTalos.Concrete.ConcreteRuntimeRel.constructorDescriptor_of_getUSizeSlot
              stateRelated.1 objectRelated projected
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            budgeted.1.set?
              (nextRuntime := nextRuntime)
              (nextEnv := bind sourceEnv decl.fvarId (.usize value))
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := .i32 (UInt32.ofNat value.toNat)) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.usizeProjectionCall callFound
          exact ⟨clearFailure targetStore, updated, witness,
            letStepSimulates_usizeProjection valueEq sourceLookup projected
              stateRelated resultFound resultKindAt hObject objectRelated
              descriptor imported spec.hostsSatisfy inBounds contracted params
              results targetSet,
            by simp [clearFailure], by simp [clearFailure], rfl,
            nextFrameAligned, by
              simpa [directLetAllocationCost, valueEq, clearFailure] using
                budgeted.2⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/--
Cost-indexed runtime-law instance for direct object projections.

Successful field reads preserve the concrete heap exactly.  Consequently the
projection threads the same address-space budget through the compiler-emitted
host call and destination-local write.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefinesWithCost_objectProjection
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (ObjectProjectionSupported context)
      directLetAllocationCost
      (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ budgeted sourceStep stateRelated valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨index, objectId, objectKind, resultKind, valueEq, valueKind,
      objectCompiled, objectRefines, resultCompiled, fieldKindAligned⟩
  obtain ⟨sourceObject, rfl, sourceLookup, projected⟩ :=
    sourceLetResult_objectProjection_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId,
          .call (.runtime (.objectProj index resultKind))] :=
    compileLetValue_objectProjection valueEq valueKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId])
      (operation := .objectProj index resultKind) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          obtain ⟨info, fieldKinds, descriptor⟩ :=
            FirTalos.Concrete.ConcreteRuntimeRel.constructorDescriptor_of_getObjectField
              stateRelated.1 objectRelated projected
          have fieldKind :=
            fieldKindAligned sourceLookup objectRelated descriptor
          obtain ⟨resultWord, concreteRead, valueRelated⟩ :=
            FirTalos.Concrete.ConcreteRuntimeRel.readObjectField_refines
              stateRelated.1 objectRelated descriptor fieldKind projected
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            budgeted.1.set?
              (nextRuntime := nextRuntime)
              (nextEnv := bind sourceEnv decl.fvarId sourceValue)
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := .i32 (UInt32.ofNat resultWord.value)) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.objectProjectionCall callFound
          exact ⟨clearFailure targetStore, updated, witness,
            letStepSimulates_objectProjection valueEq sourceLookup projected
              stateRelated resultFound resultKindAt hObject objectRelated
              descriptor fieldKind concreteRead imported spec.hostsSatisfy
              inBounds contracted params results targetSet,
            by simp [clearFailure], by simp [clearFailure], rfl,
            nextFrameAligned, by
              simpa [directLetAllocationCost, valueEq, clearFailure] using
                budgeted.2⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/--
Cost-indexed runtime-law instance for successful packed-integer scalar
projections.

As with the other projection families, the concrete reader changes only the
failure slot.  The source-facing allocation cost is zero and the exact heap
budget is therefore available unchanged to the continuation.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefinesWithCost_scalarProjection
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (ScalarProjectionSupported context)
      directLetAllocationCost
      (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ budgeted sourceStep stateRelated valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨width, offset, objectId, objectKind, resultKind, valueEq, valueKind,
      objectCompiled, objectRefines, resultCompiled, valueKindAligned⟩
  obtain ⟨sourceObject, scalar, rfl, rfl, sourceLookup, projected⟩ :=
    sourceLetResult_scalarProjection_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId,
          .call (.runtime (.scalarProj width offset resultKind))] :=
    compileLetValue_scalarProjection valueEq valueKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId])
      (operation := .scalarProj width offset resultKind) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          have kindAligned := valueKindAligned sourceLookup projected
          obtain ⟨physical, operation, resultRelated⟩ :=
            scalarProjStep_of_refines stateRelated.1 objectRelated projected
              kindAligned
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            budgeted.1.set?
              (nextRuntime := nextRuntime)
              (nextEnv := bind sourceEnv decl.fvarId (.scalar scalar))
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := physical) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.scalarProjectionCall callFound
          exact ⟨clearFailure targetStore, updated, witness,
            letStepSimulates_scalarProjection valueEq sourceLookup projected
              stateRelated resultFound resultKindAt hObject resultRelated
              imported spec.hostsSatisfy inBounds contracted params results
              operation targetSet,
            by simp [clearFailure], by simp [clearFailure], rfl,
            nextFrameAligned, by
              simpa [directLetAllocationCost, valueEq, clearFailure] using
                budgeted.2⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/--
Cost-indexed runtime-law instance for integer boxing.

Production compilation and adaptation recover the scalar local and concrete
boxing import. `StateRelated` reconstructs the canonical `BoxedScalar` from
the source binding and its ABI lane. A fixed one-slot reservation then makes
both representations constructive: immediate or ordinary heap box. The
resulting source step is identified with the given interpreter step by
determinism, not by a supplied translation certificate.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefinesWithCost_box
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (BoxSupported context)
      directLetAllocationCost
      (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported allocationFits budgeted sourceStep stateRelated valueCompiled
    valueAdapted resultFound
  rcases supported with
    ⟨scalarId, kind, resultKind, valueEq, valueKind, resultKindEq,
      scalarCompiled, annotationKind, resultCompiled⟩
  obtain ⟨sourceScalar, sourceLookup, _⟩ :=
    sourceLetResult_box_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet scalarId,
          .call (.runtime (.box kind.abiKind resultKind))] :=
    compileLetValue_box valueEq valueKind scalarCompiled annotationKind
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, scalarFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [scalarId])
      (operation := .box kind.abiKind resultKind) valueAdapted
  cases scalarFound with
  | cons scalarFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedScalarIndex, alignedScalarFound, scalarKindAt⟩ :=
        spec.localsAligned scalarCompiled
      rw [scalarFound] at alignedScalarFound
      injection alignedScalarFound with scalarIndexEq
      subst alignedScalarIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨physical, hScalar, physicalRelated⟩ :=
        stateRelated.resolve sourceLookup scalarFound scalarKindAt
      obtain ⟨scalar, kindEq, sourceScalarEq, physicalEq⟩ :=
        physicalRelated.boxedScalar_of_kind
      subst sourceScalar
      subst physical
      have boxFits :
          boxScalarAllocationBytes ≤ remainingBytes := by
        simpa [directLetAllocationCost, valueEq] using allocationFits
      obtain ⟨heap, word, boxed, remainingBudget⟩ :=
        stateRelated.1.heap.frontier.boxScalar_eq_ok_of_budget scalar
          budgeted.2 boxFits
      obtain ⟨updated, targetSet⟩ :=
        FirTalos.Correctness.locals_set?_exists
          (locals := targetLocals)
          (budgeted.1.validIndex resultFound)
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        spec.boxCall callFound
      obtain ⟨actualRuntime, actualValue, nextWitness, extension,
          _closureAllocationsPersistent, nextRuntimeRelated, valueRelated,
          step⟩ :=
        letStepSimulates_box (context := context) kindEq resultKindEq valueEq
          sourceLookup stateRelated resultFound resultKindAt hScalar boxed imported
          spec.hostsSatisfy inBounds contracted params results targetSet
      obtain ⟨runtimeEq, sourceValueEq⟩ :=
        SourceLetResult.deterministic sourceStep step.1
      subst actualRuntime
      subst actualValue
      have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
      have nextFrame :
          ConcreteLocalFrameAligned sourceFunction nextRuntime
            (bind sourceEnv decl.fvarId sourceValue)
            (replaceHeap targetStore heap) updated nextWitness :=
        ⟨lengths.1.trans budgeted.1.1, lengths.2.trans budgeted.1.2⟩
      have nextBudget :
          (replaceHeap targetStore heap).host.runtime.heap.AddressSpaceBudget
            (remainingBytes - boxScalarAllocationBytes) := by
        simpa [replaceHeap, clearFailure] using remainingBudget
      exact ⟨replaceHeap targetStore heap, updated, nextWitness, step,
        by simp [replaceHeap, clearFailure],
        by simp [replaceHeap, clearFailure], extension.closureDescriptors,
        nextFrame, by
          simpa [directLetAllocationCost, valueEq] using nextBudget⟩

/--
Cost-indexed runtime-law instance for successful typed unboxing.

The source step and source-only kind-compatibility premise determine the
semantic scalar. Production lowering and adaptation determine the object
local and typed runtime call. `StateRelated` then reconstructs the concrete
word, frozen heap descriptor (when needed), checked read, and exact physical
result lane. The operation preserves the full heap budget.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefinesWithCost_unbox
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (UnboxSupported context)
      directLetAllocationCost
      (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ budgeted sourceStep stateRelated valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨objectId, objectKind, kind, valueEq, resultTypeEq, valueKind,
      objectCompiled, objectRefines, resultCompiled, kindCompatible⟩
  obtain ⟨sourceObject, rfl, sourceLookup, unboxed⟩ :=
    sourceLetResult_unbox_eq valueEq resultTypeEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId,
          .call (.runtime (.unbox kind.abiKind))] :=
    compileLetValue_unbox valueEq valueKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId])
      (operation := .unbox kind.abiKind) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          have compatible := kindCompatible sourceLookup unboxed
          obtain ⟨scalar, unboxObjectRelated, concreteRead, sourceValueEq⟩ :=
            FirTalos.Concrete.ConcreteRuntimeRel.unboxFacts_of_sourceCompatible
              stateRelated.1 objectRelated compatible unboxed
          subst sourceValue
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            budgeted.1.set?
              (nextRuntime := nextRuntime)
              (nextEnv := bind sourceEnv decl.fvarId scalar.semanticValue)
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := physicalOfLane scalar.lane) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.unboxCall callFound
          exact ⟨clearFailure targetStore, updated, witness,
            letStepSimulates_unbox valueEq resultTypeEq sourceLookup unboxed
              stateRelated resultFound resultKindAt hObject
              unboxObjectRelated concreteRead imported spec.hostsSatisfy
              inBounds contracted params results targetSet,
            by simp [clearFailure], by simp [clearFailure], rfl,
            nextFrameAligned, by
              simpa [directLetAllocationCost, valueEq, clearFailure] using
                budgeted.2⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/--
Cost-indexed runtime-law instance for successful sharing observations.

Production lowering and adaptation determine the object local and concrete
host call. `StateRelated` supplies the physical object representation, while
the source result fixes the direct `UInt8` destination. The read-only helper
preserves the heap frontier, installed external implementation, and closure
descriptor tables.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefinesWithCost_isShared
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (IsSharedSupported context)
      directLetAllocationCost
      (ConcreteBudgetedLocalFrame sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ budgeted sourceStep stateRelated valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨objectId, objectKind, valueEq, valueKind, objectCompiled, objectRefines,
      resultCompiled⟩
  obtain ⟨sourceObject, shared, rfl, rfl, sourceLookup, evaluated⟩ :=
    sourceLetResult_isShared_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId, .call (.runtime .isShared)] :=
    compileLetValue_isShared valueEq valueKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId]) (operation := .isShared) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            budgeted.1.set?
              (nextRuntime := nextRuntime)
              (nextEnv :=
                bind sourceEnv decl.fvarId (.scalar (.uint8 shared)))
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := .i32 (UInt32.ofNat shared.toNat)) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.isSharedCall callFound
          exact ⟨clearFailure targetStore, updated, witness,
            letStepSimulates_isShared valueEq sourceLookup evaluated
              stateRelated resultFound resultKindAt hObject objectRelated
              imported spec.hostsSatisfy inBounds contracted params results
              targetSet,
            by simp [clearFailure], by simp [clearFailure], rfl,
            nextFrameAligned, by
              simpa [directLetAllocationCost, valueEq, clearFailure] using
                budgeted.2⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/-- Direct `let` compatibility name for the shared runtime transport package. -/
abbrev DirectLetStepTransports := RuntimeStepTransports

/-- A direct local-only step has reflexive representation transports. -/
theorem DirectLetStepTransports.refl
    (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) :
    DirectLetStepTransports runtime runtime store store witness witness :=
  RuntimeStepTransports.refl runtime store witness

/-- Clearing structured failure metadata preserves every cache and
representation component used by a direct reader. -/
theorem DirectLetStepTransports.clearFailure
    (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) :
    DirectLetStepTransports runtime runtime store (clearFailure store)
      witness witness :=
  RuntimeStepTransports.clearFailure runtime store witness

/-- Heap replacement transports the cache state whenever the semantic
operation and representation proof supply their monotone source/heap facts. -/
theorem DirectLetStepTransports.replaceHeap
    {sourceRuntime nextRuntime : RuntimeState}
    {store : Wasm.Store Host} {heap : MemoryState}
    {witness nextWitness : RefinementWitness}
    (witnessTransport : WitnessTransport witness nextWitness)
    (witnessDispatch :
      nextWitness.closureDispatch = witness.closureDispatch)
    (witnessDescriptors :
      nextWitness.closureDescriptors = witness.closureDescriptors)
    (closureAllocationsPersistent :
      ClosureAllocationsPersistent witness nextWitness)
    (capacity :
      HeaderCapacityTransport store.host.runtime.heap heap witness)
    (ordinary : OrdinaryPersistenceTransport sourceRuntime nextRuntime)
    (sourceGlobals : nextRuntime.globals = sourceRuntime.globals) :
    DirectLetStepTransports sourceRuntime nextRuntime store
      (replaceHeap store heap) witness nextWitness :=
  RuntimeStepTransports.replaceHeap witnessTransport witnessDispatch
    witnessDescriptors closureAllocationsPersistent capacity ordinary
    sourceGlobals

/-- Source/compiler shape that determines the constructor-schema successor of
one allocating or reusing direct declaration.

The declaration equation and source token lookup are semantic/compiler facts;
the concrete witness transition is kept separately in `DirectLetUpdate`. -/
inductive ConstructorSchema.DirectLetShape
    (context : Fir.Wasm.Context)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (decl : LCNF.LetDecl .impure) :
    ConstructorSchema → ConstructorSchema → Prop where
  | constructor
      {schema : ConstructorSchema}
      (info : LCNF.CtorInfo) (args : Array (LCNF.Arg .impure))
      (argumentCode : List Fir.Wasm.Instruction)
      (fieldKinds : Array AbiKind)
      (valueEq : decl.value = .ctor info args)
      (argumentsCompiled :
        Fir.Wasm.compileArgs context args = .ok (argumentCode, fieldKinds))
      (nonempty : ¬ ((info.size = 0 ∧ info.usize = 0) ∧ info.ssize = 0)) :
      ConstructorSchema.DirectLetShape context sourceRuntime sourceEnv decl
        schema (schema.bind sourceRuntime.nextLocation info fieldKinds)
  | reuse
      {schema nextSchema : ConstructorSchema}
      (tokenId : FVarId) (info : LCNF.CtorInfo) (updateHeader : Bool)
      (args : Array (LCNF.Arg .impure))
      (argumentCode : List Fir.Wasm.Instruction)
      (fieldKinds : Array AbiKind)
      (sourceToken : Value)
      (valueEq : decl.value = .reuse tokenId info updateHeader args)
      (tokenLookup : lookup sourceEnv tokenId = some sourceToken)
      (argumentsCompiled :
        Fir.Wasm.compileArgs context args = .ok (argumentCode, fieldKinds))
      (shape : ConstructorSchema.ReuseShape sourceRuntime sourceToken info
        fieldKinds schema nextSchema) :
      ConstructorSchema.DirectLetShape context sourceRuntime sourceEnv decl
        schema nextSchema

/-- One direct declaration's source/compiler schema shape paired with the
matching concrete witness evolution. -/
structure ConstructorSchema.DirectLetUpdate
    (context : Fir.Wasm.Context)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (decl : LCNF.LetDecl .impure)
    (before after : RefinementWitness)
    (schema nextSchema : ConstructorSchema) : Prop where
  shape : ConstructorSchema.DirectLetShape context sourceRuntime sourceEnv decl
    schema nextSchema
  witness : ConstructorSchema.WitnessUpdate before after schema nextSchema

theorem ConstructorSchema.DirectLetUpdate.agrees
    {sourceRuntime : RuntimeState} {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure}
    {before after : RefinementWitness}
    {schema nextSchema : ConstructorSchema}
    (update : ConstructorSchema.DirectLetUpdate context sourceRuntime sourceEnv
      decl before after schema nextSchema)
    (agrees : schema.WitnessAgrees before) :
    nextSchema.WitnessAgrees after :=
  update.witness.agrees agrees

/-- A schema-changing direct declaration focused in one source machine state.

This relation keeps only source syntax, source runtime/environment, and the
exact compiler argument-kinding equation.  In particular it contains no
concrete address, refinement witness, target state, or Wasm execution path. -/
def ConstructorSchema.DirectLetShapeAt
    (source : MachineState) (schema nextSchema : ConstructorSchema) : Prop :=
  ∃ (context : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure)
      (continuation : LCNF.Code .impure),
    source.control = .code (.let decl continuation) ∧
      ConstructorSchema.DirectLetShape context source.runtime source.env decl
        schema nextSchema

/-- Code-focus form of `DirectLetShapeAt`, before the source machine equalities
retained by the compiler relation are applied. -/
def ConstructorSchema.DirectLetCodeShape
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (sourceCode : LCNF.Code .impure)
    (schema nextSchema : ConstructorSchema) : Prop :=
  ∃ (context : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure)
      (continuation : LCNF.Code .impure),
    sourceCode = .let decl continuation ∧
      ConstructorSchema.DirectLetShape context sourceRuntime sourceEnv decl
        schema nextSchema

/-- Compiler-focus equalities transport code-local absence of a direct schema
shape to the machine-state relation used by the trace simulation. -/
theorem ConstructorSchema.noDirectLetShapeAt_of_noCodeShape
    {source : MachineState} {sourceRuntime : RuntimeState} {sourceEnv : Env}
    {sourceCode : LCNF.Code .impure} {schema : ConstructorSchema}
    (controlEq : source.control = .code sourceCode)
    (runtimeEq : source.runtime = sourceRuntime)
    (envEq : source.env = sourceEnv)
    (noShape : ¬ ∃ nextSchema,
      ConstructorSchema.DirectLetCodeShape sourceRuntime sourceEnv sourceCode
        schema nextSchema) :
    ¬ ∃ nextSchema,
      ConstructorSchema.DirectLetShapeAt source schema nextSchema := by
  rintro ⟨nextSchema, context, decl, continuation, sourceControl, shape⟩
  have codeEq : sourceCode = .let decl continuation :=
    Control.code.inj (controlEq.symm.trans sourceControl)
  apply noShape
  exact ⟨nextSchema, context, decl, continuation, codeEq, by
    simpa [runtimeEq, envEq] using shape⟩

theorem ConstructorSchema.noDirectLetCodeShape_of_noDeclShape
    {sourceRuntime : RuntimeState} {sourceEnv : Env}
    {decl : LCNF.LetDecl .impure} {continuation : LCNF.Code .impure}
    {schema : ConstructorSchema}
    (noDeclShape : ∀ {context nextSchema},
      ¬ ConstructorSchema.DirectLetShape context sourceRuntime sourceEnv decl
        schema nextSchema) :
    ¬ ∃ nextSchema,
      ConstructorSchema.DirectLetCodeShape sourceRuntime sourceEnv
        (.let decl continuation) schema nextSchema := by
  rintro ⟨nextSchema, context, otherDecl, otherContinuation, codeEq, shape⟩
  injection codeEq with declEq continuationEq
  subst otherDecl
  exact noDeclShape shape

/-- Source/compiler constructor-schema evolution for one successful semantic
step.

The direct constructor records the exact compiler-derived layout selected by
the active declaration.  The preservation constructor is available only when
the current source focus admits no allocating/reusing direct shape.  This
exclusion prevents a constructor allocation from being spuriously replayed as
an unchanged-schema step. -/
inductive ConstructorSchema.SourceStep
    (externals : ExternalImpl) (source sourceAfter : MachineState) :
    ConstructorSchema → ConstructorSchema → Prop where
  | directLet
      {schema nextSchema : ConstructorSchema}
      (sourceStep : executeStep externals source = .next sourceAfter)
      (shape : ConstructorSchema.DirectLetShapeAt source schema nextSchema) :
      ConstructorSchema.SourceStep externals source sourceAfter schema
        nextSchema
  | preserved
      {schema : ConstructorSchema}
      (sourceStep : executeStep externals source = .next sourceAfter)
      (noShape : ¬ ∃ nextSchema,
        ConstructorSchema.DirectLetShapeAt source schema nextSchema) :
      ConstructorSchema.SourceStep externals source sourceAfter schema schema

theorem ConstructorSchema.DirectLetShape.not_of_fap
    {context : Fir.Wasm.Context} {sourceRuntime : RuntimeState}
    {sourceEnv : Env} {decl : LCNF.LetDecl .impure}
    {schema nextSchema : ConstructorSchema}
    (shape : ConstructorSchema.DirectLetShape context sourceRuntime sourceEnv
      decl schema nextSchema)
    {name : Lean.Name} {args : Array (LCNF.Arg .impure)}
    (valueEq : decl.value = .fap name args) : False := by
  cases shape <;> simp_all

theorem ConstructorSchema.DirectLetShape.not_of_fvar
    {context : Fir.Wasm.Context} {sourceRuntime : RuntimeState}
    {sourceEnv : Env} {decl : LCNF.LetDecl .impure}
    {schema nextSchema : ConstructorSchema}
    (shape : ConstructorSchema.DirectLetShape context sourceRuntime sourceEnv
      decl schema nextSchema)
    {function : Lean.FVarId} {args : Array (LCNF.Arg .impure)}
    (valueEq : decl.value = .fvar function args) : False := by
  cases shape <;> simp_all

/--
Certificate-free compiler composition for one successful capacity-validated
reuse declaration.

Production compilation/adaptation derives the token local, mixed
local/erased field prefix, runtime import, and result local. Static capacity
evidence plus its dynamic state relation derives zero versus retained
execution; a representation-sensitive source budget constructs the fresh
branch. `ReuseTokenOrdinaryRel` is consumed as threaded source state and
re-established after the successful reuse; the shared validator gap tracked
by `FIR-BUG-wasm-none-reuse-retained-token-ordinary` is now confined to
intervening operations that may make a retained-token alias persistent.
-/
theorem ConcreteSupportedFunction.reuseLetStep_of_capacity
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {facts : ReuseCapacityFacts}
    {labels : LabelContext}
    {decl : LCNF.LetDecl .impure}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceValue : Value}
    {valueCode : List Fir.Wasm.Instruction}
    {targetValue : Wasm.Program}
    {targetStore : Wasm.Store Host}
    {targetLocals : Wasm.Locals}
    {resultIndex remainingBytes : Nat}
    {witness : RefinementWitness}
    (supported : ReuseSupported context facts decl)
    (allocationFits :
      directLetAllocationCost decl ≤ remainingBytes)
    (related :
      ReuseCapacityStateRelated facts sourceFunction sourceRuntime sourceEnv
        targetStore targetLocals witness)
    (ordinaryTokens :
      ReuseTokenOrdinaryRel facts sourceRuntime sourceEnv)
    (budget :
      targetStore.host.runtime.heap.AddressSpaceBudget remainingBytes)
    (localFrame :
      ConcreteLocalFrameAligned sourceFunction sourceRuntime sourceEnv
        targetStore targetLocals witness)
    (sourceStep :
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue)
    (valueCompiled :
      Fir.Wasm.compileLetValue context decl = .ok valueCode)
    (valueAdapted :
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue)
    (resultFound :
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex) :
    ∃ nextStore nextLocals nextWitness nextFacts,
      LetStepSimulates context sourceFunction target.wasmModule hosts.env decl
        targetValue sourceRuntime nextRuntime sourceEnv sourceValue targetStore
        nextStore targetLocals nextLocals resultIndex witness nextWitness ∧
      nextStore.host.externals = targetStore.host.externals ∧
      nextStore.host.closureDescriptors =
        targetStore.host.closureDescriptors ∧
      nextWitness.closureDescriptors = witness.closureDescriptors ∧
      DirectLetStepTransports sourceRuntime nextRuntime targetStore nextStore
        witness nextWitness ∧
      reuseCapacityLetFacts? facts decl = some nextFacts ∧
      ReuseCapacityStateRelated nextFacts sourceFunction nextRuntime
        (bind sourceEnv decl.fvarId sourceValue) nextStore nextLocals
        nextWitness ∧
      ReuseTokenOrdinaryRel nextFacts nextRuntime
        (bind sourceEnv decl.fvarId sourceValue) ∧
      ConcreteLocalFrameAligned sourceFunction nextRuntime
        (bind sourceEnv decl.fvarId sourceValue) nextStore nextLocals
        nextWitness ∧
      nextStore.host.runtime.heap.AddressSpaceBudget
        (remainingBytes - directLetAllocationCost decl) ∧
      ∀ schema, ∃ nextSchema,
        ConstructorSchema.DirectLetUpdate context sourceRuntime sourceEnv decl
          witness nextWitness schema nextSchema := by
  rcases supported with
    ⟨tokenId, info, updateHeader, args, argumentCode, fieldKinds, resultKind,
      evidence, valueEq, tagFits, nullaryTagFits, valueKind, tokenCompiled, argumentsCompiled,
      resultCompiled, operationWellFormed, capacityFitting, resultCompatible,
      objectFieldsFit, usizeFieldsFit, scalarBytesFit⟩
  obtain ⟨sourceToken, semanticFields, tokenLookup, argumentsEvaluated,
      semanticReuse⟩ :=
    sourceLetResult_reuse_eq valueEq sourceStep
  have operationFacts :
      (info.size = fieldKinds.size ∧
        fieldKinds.all AbiKind.isObjectField = true) ∧
        (constructorKind info).refines resultKind = true := by
    simpa [RuntimeOp.abiWellFormed] using operationWellFormed
  have tagFits' : info.cidx < UInt32.size := by
    simpa [Fir.Wasm.constructorTagFitsI32] using tagFits
  have freshCostFits :
      constructorAllocationBytes info ≤ remainingBytes := by
    simpa [directLetAllocationCost, valueEq] using allocationFits
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok (.localGet tokenId :: argumentCode ++
          [.call
            (.runtime
              (.reuse info updateHeader fieldKinds resultKind))]) :=
    compileLetValue_reuse valueEq valueKind tokenCompiled argumentsCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨targetArguments, callIndex, argumentsAdapted, callFound,
      targetValueEq⟩ :=
    instructions_append_call_eq valueAdapted
  subst targetValue
  obtain ⟨targetToken, targetFields, tokenAdapted, fieldsAdapted,
      targetArgumentsEq⟩ :=
    instructions_cons_eq_ok argumentsAdapted
  obtain ⟨tokenIndex, tokenFound, tokenKindAt⟩ :=
    spec.localsAligned tokenCompiled
  have targetTokenEq : targetToken = .localGet tokenIndex := by
    have tokenFound' :
        findFVar?
            (sourceFunction.params.toList ++ sourceFunction.locals.toList)
            tokenId =
          some tokenIndex := by
      simpa [functionBindings] using tokenFound
    have adaptedEq :
        (Except.ok (.localGet tokenIndex) :
          Except AdapterError Wasm.Instruction) =
            Except.ok targetToken := by
      simpa [instruction, tokenFound', pure, Except.pure]
        using tokenAdapted
    exact (Except.ok.inj adaptedEq).symm
  obtain ⟨physicalFields, fieldsReady, physicalArity, argumentsRelated⟩ :=
    constructorArgsReady_of_compileArgs spec.localsAligned argumentsCompiled
      fieldsAdapted argumentsEvaluated related.stateRelated
  obtain ⟨tokenLane, tokenPhysicalFound, tokenCapacity⟩ :=
    related.resolveFittingToken capacityFitting tokenLookup tokenFound
      tokenKindAt
  obtain ⟨tokenWord, tokenLaneEq⟩ := tokenCapacity.reuseTokenWord
  subst tokenLane
  obtain ⟨fields, fieldsDecoded, fieldsLength, fieldsRelated⟩ :=
    argumentsRelated.decodeObjectWords
      (by simpa using operationFacts.1.2) 1
  have fieldsArity : fields.toArray.size = info.size := by
    have fieldKindLength : fieldKinds.toList.length = info.size := by
      simpa using operationFacts.1.1.symm
    simpa using fieldsLength.trans fieldKindLength
  have semanticArity : semanticFields.size = info.size := by
    have fieldKindLength : fieldKinds.toList.length = info.size := by
      simpa using operationFacts.1.1.symm
    simpa using argumentsRelated.semanticLength.trans fieldKindLength
  have fieldRelated :
      ∀ (index : Nat) (kind : AbiKind) (value : Value),
        fieldKinds[index]? = some kind →
        semanticFields[index]? = some value →
        ∃ field, fields.toArray[index]? = some field ∧
          ValueRel witness kind (.word32 field) value := by
    intro index kind value kindAt valueAt
    obtain ⟨field, fieldAt, relatedField⟩ :=
      fieldsRelated index kind value (by simpa using kindAt)
        (by simpa using valueAt)
    exact ⟨field, by simpa using fieldAt, relatedField⟩
  have argsLength :
      (.i32 (UInt32.ofNat tokenWord.value) :: physicalFields).length =
        fieldKinds.size + 1 := by
    simp [physicalArity]
  have decoded :
      decodeReuseWords
          (.i32 (UInt32.ofNat tokenWord.value) :: physicalFields) =
        .ok (tokenWord, fields) := by
    simp [decodeReuseWords, fieldsDecoded,
      Word32.ofUInt32_ofNat_value]
  have fullReady :
      ConstructorArgsReady targetLocals
        (.localGet tokenIndex :: targetFields)
        (.i32 (UInt32.ofNat tokenWord.value) :: physicalFields) := by
    apply ConstructorArgsReady.localGet
    · simpa [physicalOfLane] using tokenPhysicalFound
    · exact fieldsReady
  have freshAllocated :
      sourceToken = .reuseToken none →
        ∃ heap word,
          reuseObject targetStore.host.runtime.heap Word32.zero info
              updateHeader fields.toArray =
            .ok (heap, word) ∧
          heap.AddressSpaceBudget
            (remainingBytes - constructorAllocationBytes info) := by
    intro _
    obtain ⟨heap, word, allocated, remainingBudget⟩ :=
      FirTalos.Concrete.MemoryState.FrontierInvariant.reuseObject_zero_eq_ok_of_budget
        related.stateRelated.1.heap.frontier info updateHeader fields.toArray
        fieldsArity (by
          intro notRef
          have archBound := nullaryTagFits notRef
          have sameBound :
              Fir.LeanIR.WordSize.bits32.maxTaggedPayload = maxTaggedPayload := by
            decide
          rw [sameBound] at archBound
          exact archBound) tagFits' objectFieldsFit usizeFieldsFit scalarBytesFit
        budget freshCostFits
    exact ⟨heap, word, allocated, remainingBudget⟩
  have tokenOrdinary :
      ∀ (location : Location) (cell : HeapCell),
        sourceToken = .reuseToken (some location) →
        findCell? sourceRuntime.heap location = some cell →
        cell.persistent = false := by
    intro location cell tokenEq found
    cases evidence with
    | emptyToken =>
        have tokenNone := tokenCapacity.emptyToken_eq
        rw [tokenEq] at tokenNone
        cases tokenNone.2
    | retainedAtLeast available =>
        have tracked :=
          (findFittingReuseCapacityEvidence?_eq_some facts tokenId info
            (.retainedAtLeast available) capacityFitting).1
        have tokenLookup' :
            lookup sourceEnv tokenId =
              some (.reuseToken (some location)) := by
          simpa [tokenEq] using tokenLookup
        exact ordinaryTokens tokenId available location cell tracked
          tokenLookup' found
  obtain ⟨heap, word, nextWitness, operation, transport,
      closureAllocationsPersistent, nextRuntimeRelated, valueRelated,
      capacityValue, witnessDispatchPreserved,
      witnessDescriptorsPreserved,
      capacityTransport, remainingBudget, schemaUpdates⟩ :=
    reuseStep_of_capacityEvidence related.stateRelated.1 argsLength decoded
      tokenCapacity capacityFitting fieldsArity semanticArity
      operationFacts.1.1.symm operationFacts.1.2 fieldRelated tagFits'
      objectFieldsFit usizeFieldsFit scalarBytesFit operationFacts.2
      resultCompatible budget freshAllocated tokenOrdinary semanticReuse
  obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
    spec.localsAligned resultCompiled
  rw [resultFound] at alignedResultFound
  injection alignedResultFound with resultIndexEq
  subst alignedResultIndex
  obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
    localFrame.set?
      (nextRuntime := nextRuntime)
      (nextEnv := bind sourceEnv decl.fvarId sourceValue)
      (nextStore := replaceHeap targetStore heap)
      (nextWitness := nextWitness)
      (physical := .i32 (UInt32.ofNat word.value)) resultFound
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    spec.reuseCall callFound
  have physicalParams :
      imp.params.length =
        (.i32 (UInt32.ofNat tokenWord.value) :: physicalFields).length :=
    params.trans argsLength.symm
  subst targetToken
  subst targetArguments
  have step :=
    letStepSimulates_reuseArgs (context := context) valueEq tokenLookup
      argumentsEvaluated semanticReuse related.stateRelated transport
      nextRuntimeRelated (by simp [replaceHeap, clearFailure]) resultFound
      resultKindAt fullReady valueRelated imported spec.hostsSatisfy inBounds
      contracted physicalParams results operation targetSet
  let nextFacts :=
    insertReuseCapacityFact facts decl.fvarId (evidence.afterReuse info)
  have transfer : reuseCapacityLetFacts? facts decl = some nextFacts := by
    simp [reuseCapacityLetFacts?, valueEq, capacityFitting, nextFacts]
  have nextCapacity :
      ReuseCapacityStateRelated nextFacts sourceFunction nextRuntime
        (bind sourceEnv decl.fvarId sourceValue)
        (replaceHeap targetStore heap) updated nextWitness := by
    exact related.ofReuseLetStep step resultFound resultKindAt targetSet
      transport capacityTransport capacityValue
  have nextOrdinary :
      ReuseTokenOrdinaryRel nextFacts nextRuntime
        (bind sourceEnv decl.fvarId sourceValue) := by
    simpa [nextFacts] using
      ordinaryTokens.bindReuse
        (nextEvidence := evidence.afterReuse info) semanticReuse
  have sourceTransports := reuse_sourceTransports semanticReuse
  exact ⟨replaceHeap targetStore heap, updated, nextWitness, nextFacts, step,
    by simp [replaceHeap, clearFailure],
    by simp [replaceHeap, clearFailure], witnessDescriptorsPreserved,
    DirectLetStepTransports.replaceHeap transport witnessDispatchPreserved
      witnessDescriptorsPreserved closureAllocationsPersistent
      capacityTransport
      sourceTransports.2 sourceTransports.1,
    transfer, nextCapacity, nextOrdinary, nextFrameAligned, by
      change heap.AddressSpaceBudget
        (remainingBytes - directLetAllocationCost decl)
      simpa [directLetAllocationCost, valueEq] using remainingBudget,
    fun schema => by
      obtain ⟨nextSchema, shape, witnessUpdate⟩ := schemaUpdates schema
      exact ⟨nextSchema,
        ⟨.reuse tokenId info updateHeader args argumentCode fieldKinds
            sourceToken valueEq tokenLookup argumentsCompiled shape,
          witnessUpdate⟩⟩⟩

/--
Facts-indexed resource invariant for structural reuse proofs.

The static fact map and its concrete meaning advance together. The separate
ordinary-token relation records the source ownership protocol, while local
frame alignment and the wasm32 address-space budget provide the two
constructive resources needed by the production step.
-/
def ConcreteReuseCapacityFrame
    (sourceFunction : Fir.Wasm.Function)
    (facts : ReuseCapacityFacts) (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (witness : RefinementWitness) : Prop :=
  ReuseCapacityStateRelated facts sourceFunction sourceRuntime sourceEnv
      targetStore targetLocals witness ∧
    ReuseTokenOrdinaryRel facts sourceRuntime sourceEnv ∧
      ConcreteLocalFrameAligned sourceFunction sourceRuntime sourceEnv
        targetStore targetLocals witness ∧
        targetStore.host.runtime.heap.AddressSpaceBudget remainingBytes

/--
Facts-indexed resource invariant for code that may call any currently proved
pure integer-, natural-, or scalar-result external.

The reuse relation and source ownership protocol are independent of the
installed handlers. Successful direct and external steps preserve the handler
table, so the three reusable implementation laws can be threaded alongside
the exact fact map without changing the source admission relation.
-/
def ConcreteReuseCapacityPureExternalFrame
    (sourceFunction : Fir.Wasm.Function) (externals : ExternalImpl)
    (facts : ReuseCapacityFacts) (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (witness : RefinementWitness) : Prop :=
  ConcreteReuseCapacityFrame sourceFunction facts remainingBytes sourceRuntime
      sourceEnv targetStore targetLocals witness ∧
    targetStore.host.externals.IntegerResultRefines externals ∧
    FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
      targetStore.host.externals externals ∧
    FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
      targetStore.host.externals externals

/--
The facts-indexed reuse frame strengthened with the immutable closure
descriptor agreement required by recursive ownership operations.
-/
def ConcreteReuseCapacityOwnershipFrame
    (sourceFunction : Fir.Wasm.Function)
    (facts : ReuseCapacityFacts) (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (witness : RefinementWitness) : Prop :=
  ConcreteReuseCapacityFrame sourceFunction facts remainingBytes sourceRuntime
      sourceEnv targetStore targetLocals witness ∧
    targetStore.host.closureDescriptors = witness.closureDescriptors

/--
Canonical facts-indexed frame for code that may interleave pure external
results with recursive ownership and constructor mutation.

The pure-external frame owns the authoritative reuse facts, source ordinary
tokens, local alignment, wasm32 budget, and all installed result-handler laws.
The final conjunct supplies the immutable closure-descriptor agreement needed
by recursive decrement and deletion.
-/
def ConcreteReuseCapacityPureExternalOwnershipFrame
    (sourceFunction : Fir.Wasm.Function) (externals : ExternalImpl)
    (facts : ReuseCapacityFacts) (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env)
    (targetStore : Wasm.Store Host) (targetLocals : Wasm.Locals)
    (witness : RefinementWitness) : Prop :=
  ConcreteReuseCapacityPureExternalFrame sourceFunction externals facts
      remainingBytes sourceRuntime sourceEnv targetStore targetLocals witness ∧
    targetStore.host.closureDescriptors = witness.closureDescriptors

/--
Thread the ownership-strengthened reuse frame across a same-witness heap
effect.

Operation-specific proofs supply the executable simulation, mapped-header
capacity transport, source ordinary-persistence transport, and unchanged
heap frontier. This theorem performs the common invariant reconstruction for
ownership and constructor-mutation helpers.
-/
theorem ConcreteReuseCapacityOwnershipFrame.ofReplaceHeapEffectStep
    {facts : ReuseCapacityFacts}
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext} {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {sourceRuntime nextRuntime : RuntimeState} {sourceEnv : Env}
    {code continuation : LCNF.Code .impure}
    {target targetRest : Wasm.Program}
    {initial : Wasm.Store Host} {heap : MemoryState}
    {targetLocals : Wasm.Locals} {witness : RefinementWitness}
    {remainingBytes : Nat}
    (invariant :
      ConcreteReuseCapacityOwnershipFrame sourceFunction facts remainingBytes
        sourceRuntime sourceEnv initial targetLocals witness)
    (step :
      EffectStepSimulates context sourceModule sourceFunction labels module
        hostEnv sourceRuntime nextRuntime sourceEnv code continuation target
        targetRest initial (replaceHeap initial heap) targetLocals witness
        witness)
    (capacity :
      HeaderCapacityTransport initial.host.runtime.heap heap witness)
    (ordinaryTransport :
      OrdinaryPersistenceTransport sourceRuntime nextRuntime)
    (cursor : heap.heapCursor = initial.host.runtime.heap.heapCursor) :
    ConcreteReuseCapacityOwnershipFrame sourceFunction facts remainingBytes
      nextRuntime sourceEnv (replaceHeap initial heap) targetLocals witness := by
  rcases invariant with
    ⟨⟨capacityRelated, ordinaryTokens, frameAligned, budget⟩, agreement⟩
  have nextCapacity :
      ReuseCapacityStateRelated facts sourceFunction nextRuntime sourceEnv
        (replaceHeap initial heap) targetLocals witness :=
    capacityRelated.ofReplaceHeapEffectStep step capacity
  have nextOrdinary :
      ReuseTokenOrdinaryRel facts nextRuntime sourceEnv :=
    ordinaryTokens.transport ordinaryTransport
  have nextBudget : heap.AddressSpaceBudget remainingBytes := by
    constructor
    · simpa [cursor] using budget.cursorPositive
    · simpa [cursor] using budget.endWithinAddressSpace
  have nextAgreement :
      (replaceHeap initial heap).host.closureDescriptors =
        witness.closureDescriptors := by
    simpa [replaceHeap, clearFailure] using agreement
  exact ⟨⟨nextCapacity, nextOrdinary, frameAligned, by
    change heap.AddressSpaceBudget remainingBytes
    exact nextBudget⟩, nextAgreement⟩

/--
Uniform facts-indexed direct-`let` law for successful reuse.

Unlike the older program-specific reuse simulation, this interface contains
no translated program, target index, concrete token word, branch witness, or
execution certificate. It universally quantifies the executable compiler and
adapter outputs, computes the authoritative successor fact map, threads the
complete indexed resource invariant to that successor, and retains the
current-to-successor representation transports used by recursive cached
declarations.
-/
def ReuseCapacityDirectLetRuntimeRefinesWithCost
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop)
    (letCost : LCNF.LetDecl .impure → Nat)
    (Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop) : Prop :=
  ∀ {facts : ReuseCapacityFacts}
      {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex remainingBytes : Nat}
      {witness : RefinementWitness},
    Supported facts decl →
      letCost decl ≤ remainingBytes →
      Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
        targetLocals witness →
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness nextFacts,
        LetStepSimulates context sourceFunction module hostEnv decl targetValue
          sourceRuntime nextRuntime sourceEnv sourceValue targetStore nextStore
          targetLocals nextLocals resultIndex witness nextWitness ∧
        nextStore.host.externals = targetStore.host.externals ∧
          nextStore.host.closureDescriptors =
              targetStore.host.closureDescriptors ∧
            nextWitness.closureDescriptors = witness.closureDescriptors ∧
              DirectLetStepTransports sourceRuntime nextRuntime targetStore
                  nextStore witness nextWitness ∧
                reuseCapacityLetFacts? facts decl = some nextFacts ∧
                  Invariant nextFacts (remainingBytes - letCost decl)
                    nextRuntime (bind sourceEnv decl.fvarId sourceValue)
                    nextStore nextLocals nextWitness

/-- Direct runtime law that retains the constructor-schema update paired with
the same concrete store, locals, and witness as the ordinary resource
successor.  This is an additive ghost-state strengthening of
`ReuseCapacityDirectLetRuntimeRefinesWithCost`. -/
def ReuseCapacityDirectLetRuntimeRefinesWithSchema
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop)
    (letCost : LCNF.LetDecl .impure → Nat)
    (Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop) : Prop :=
  ∀ {facts : ReuseCapacityFacts}
      {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex remainingBytes : Nat}
      {witness : RefinementWitness},
    (schema : ConstructorSchema) →
    Supported facts decl →
      letCost decl ≤ remainingBytes →
      Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
        targetLocals witness →
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness nextFacts nextSchema,
        LetStepSimulates context sourceFunction module hostEnv decl targetValue
          sourceRuntime nextRuntime sourceEnv sourceValue targetStore nextStore
          targetLocals nextLocals resultIndex witness nextWitness ∧
        nextStore.host.externals = targetStore.host.externals ∧
          nextStore.host.closureDescriptors =
              targetStore.host.closureDescriptors ∧
            nextWitness.closureDescriptors = witness.closureDescriptors ∧
              DirectLetStepTransports sourceRuntime nextRuntime targetStore
                  nextStore witness nextWitness ∧
                reuseCapacityLetFacts? facts decl = some nextFacts ∧
                  Invariant nextFacts (remainingBytes - letCost decl)
                    nextRuntime (bind sourceEnv decl.fvarId sourceValue)
                    nextStore nextLocals nextWitness ∧
                  ConstructorSchema.DirectLetUpdate context sourceRuntime
                    sourceEnv decl witness nextWitness schema nextSchema

/-- Direct runtime law for operations whose refinement witness evolves only
monotonically.  This is the unchanged-schema companion of the richer
constructor/reuse update law. -/
def ReuseCapacityDirectLetRuntimeRefinesWithExtension
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop)
    (letCost : LCNF.LetDecl .impure → Nat)
    (Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop) : Prop :=
  ∀ {facts : ReuseCapacityFacts}
      {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex remainingBytes : Nat}
      {witness : RefinementWitness},
    Supported facts decl →
      letCost decl ≤ remainingBytes →
      Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
        targetLocals witness →
      SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
        sourceValue →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness nextFacts,
        LetStepSimulates context sourceFunction module hostEnv decl targetValue
          sourceRuntime nextRuntime sourceEnv sourceValue targetStore nextStore
          targetLocals nextLocals resultIndex witness nextWitness ∧
        nextStore.host.externals = targetStore.host.externals ∧
          nextStore.host.closureDescriptors =
              targetStore.host.closureDescriptors ∧
            nextWitness.closureDescriptors = witness.closureDescriptors ∧
              DirectLetStepTransports sourceRuntime nextRuntime targetStore
                  nextStore witness nextWitness ∧
                reuseCapacityLetFacts? facts decl = some nextFacts ∧
                  Invariant nextFacts (remainingBytes - letCost decl)
                    nextRuntime (bind sourceEnv decl.fvarId sourceValue)
                    nextStore nextLocals nextWitness ∧
                  witness.Extends nextWitness

/-- Forget only the explicit monotone-witness fact. -/
theorem ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop}
    (runtimeRefines :
      ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
        sourceFunction labels module hostEnv Supported letCost Invariant) :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels module hostEnv Supported letCost Invariant := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
      externalsPreserved, hostDescriptorsPreserved,
      witnessDescriptorsPreserved, transports, transfer, nextInvariant,
      _extension⟩ :=
    runtimeRefines supported stepFits invariant sourceStep valueCompiled
      valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
    externalsPreserved, hostDescriptorsPreserved, witnessDescriptorsPreserved,
    transports, transfer, nextInvariant⟩

/-- Monotone direct laws preserve installed external-table properties. -/
theorem
    ReuseCapacityDirectLetRuntimeRefinesWithExtension.preservingExternalInvariant
    {context : Fir.Wasm.Context} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {labels : LabelContext}
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant : ReuseCapacityFacts → Nat → RuntimeState → Env →
      Wasm.Store Host → Wasm.Locals → RefinementWitness → Prop}
    {ExternalInvariant : ConcreteExternalImpl → Prop}
    (runtimeRefines : ReuseCapacityDirectLetRuntimeRefinesWithExtension context
      sourceModule sourceFunction labels module hostEnv Supported letCost
      Invariant) :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels module hostEnv Supported letCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
            targetLocals witness ∧ ExternalInvariant targetStore.host.externals) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
      externalsPreserved, hostDescriptorsPreserved,
      witnessDescriptorsPreserved, transports, transfer, nextInvariant,
      extension⟩ :=
    runtimeRefines supported stepFits invariant.1 sourceStep valueCompiled
      valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
    externalsPreserved, hostDescriptorsPreserved, witnessDescriptorsPreserved,
    transports, transfer, ⟨nextInvariant,
      by simpa [externalsPreserved] using invariant.2⟩, extension⟩

/-- Monotone direct laws preserve closure-descriptor agreement. -/
theorem
    ReuseCapacityDirectLetRuntimeRefinesWithExtension.preservingClosureDescriptorAgreement
    {context : Fir.Wasm.Context} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {labels : LabelContext}
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant : ReuseCapacityFacts → Nat → RuntimeState → Env →
      Wasm.Store Host → Wasm.Locals → RefinementWitness → Prop}
    (runtimeRefines : ReuseCapacityDirectLetRuntimeRefinesWithExtension context
      sourceModule sourceFunction labels module hostEnv Supported letCost
      Invariant) :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels module hostEnv Supported letCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
            targetLocals witness ∧
          targetStore.host.closureDescriptors = witness.closureDescriptors) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
      externalsPreserved, hostDescriptorsPreserved,
      witnessDescriptorsPreserved, transports, transfer, nextInvariant,
      extension⟩ :=
    runtimeRefines supported stepFits invariant.1 sourceStep valueCompiled
      valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
    externalsPreserved, hostDescriptorsPreserved, witnessDescriptorsPreserved,
    transports, transfer, ⟨nextInvariant,
      hostDescriptorsPreserved.trans
        (invariant.2.trans witnessDescriptorsPreserved.symm)⟩, extension⟩

/-- Forget only the constructor-schema ghost update. -/
theorem ReuseCapacityDirectLetRuntimeRefinesWithSchema.toRuntimeRefines
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop}
    (runtimeRefines :
      ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
        sourceFunction labels module hostEnv Supported letCost Invariant) :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels module hostEnv Supported letCost Invariant := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, _nextSchema, step,
      externalsPreserved, hostDescriptorsPreserved,
      witnessDescriptorsPreserved, transports, transfer, nextInvariant,
      _schemaUpdate⟩ :=
    runtimeRefines ConstructorSchema.empty supported stepFits invariant
      sourceStep valueCompiled valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
    externalsPreserved, hostDescriptorsPreserved, witnessDescriptorsPreserved,
    transports, transfer, nextInvariant⟩

/-- Schema-retaining direct laws preserve properties of the installed
external table while carrying the same schema successor. -/
theorem
    ReuseCapacityDirectLetRuntimeRefinesWithSchema.preservingExternalInvariant
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop}
    {ExternalInvariant : ConcreteExternalImpl → Prop}
    (runtimeRefines :
      ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
        sourceFunction labels module hostEnv Supported letCost Invariant) :
    ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
      sourceFunction labels module hostEnv Supported letCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
            targetLocals witness ∧
          ExternalInvariant targetStore.host.externals) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    schema supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, nextSchema, step,
      externalsPreserved, hostDescriptorsPreserved,
      witnessDescriptorsPreserved, transports, transfer, nextInvariant,
      schemaUpdate⟩ :=
    runtimeRefines schema supported stepFits invariant.1 sourceStep
      valueCompiled valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, nextSchema, step,
    externalsPreserved, hostDescriptorsPreserved, witnessDescriptorsPreserved,
    transports, transfer, ⟨nextInvariant,
      by simpa [externalsPreserved] using invariant.2⟩, schemaUpdate⟩

/-- Schema-retaining direct laws lift through closure-descriptor agreement. -/
theorem
    ReuseCapacityDirectLetRuntimeRefinesWithSchema.preservingClosureDescriptorAgreement
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop}
    (runtimeRefines :
      ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
        sourceFunction labels module hostEnv Supported letCost Invariant) :
    ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
      sourceFunction labels module hostEnv Supported letCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
            targetLocals witness ∧
          targetStore.host.closureDescriptors = witness.closureDescriptors) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    schema supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, nextSchema, step,
      externalsPreserved, hostDescriptorsPreserved,
      witnessDescriptorsPreserved, transports, transfer, nextInvariant,
      schemaUpdate⟩ :=
    runtimeRefines schema supported stepFits invariant.1 sourceStep
      valueCompiled valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, nextSchema, step,
    externalsPreserved, hostDescriptorsPreserved, witnessDescriptorsPreserved,
    transports, transfer, ⟨nextInvariant,
      hostDescriptorsPreserved.trans
        (invariant.2.trans witnessDescriptorsPreserved.symm)⟩, schemaUpdate⟩

/--
Facts-indexed runtime laws compose by source-admission disjunction when they
advance the same authoritative fact transfer and threaded invariant.
-/
theorem ReuseCapacityDirectLetRuntimeRefinesWithCost.or
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Left Right : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop}
    (left :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels module hostEnv Left letCost Invariant)
    (right :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels module hostEnv Right letCost Invariant) :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels module hostEnv
      (fun facts decl => Left facts decl ∨ Right facts decl) letCost
      Invariant := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  cases supported with
  | inl leftSupported =>
      exact left leftSupported stepFits invariant sourceStep valueCompiled
        valueAdapted resultFound
  | inr rightSupported =>
      exact right rightSupported stepFits invariant sourceStep valueCompiled
        valueAdapted resultFound

/-- A facts-indexed direct law retains any property of the installed external
handler table because every successful generated direct step preserves that
table exactly. -/
theorem
    ReuseCapacityDirectLetRuntimeRefinesWithCost.preservingExternalInvariant
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop}
    {ExternalInvariant : ConcreteExternalImpl → Prop}
    (runtimeRefines :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels module hostEnv Supported letCost Invariant) :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels module hostEnv Supported letCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
            targetLocals witness ∧
          ExternalInvariant targetStore.host.externals) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
      externalsPreserved, hostDescriptorsPreserved,
      witnessDescriptorsPreserved, transports, transfer, nextInvariant⟩ :=
    runtimeRefines supported stepFits invariant.1 sourceStep valueCompiled
      valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
    externalsPreserved, hostDescriptorsPreserved, witnessDescriptorsPreserved,
    transports, transfer, nextInvariant,
    by simpa [externalsPreserved] using invariant.2⟩

/--
A facts-indexed direct law lifts through closure-descriptor agreement. Every
successful direct step already exposes preservation of the host and witness
descriptor tables independently.
-/
theorem
    ReuseCapacityDirectLetRuntimeRefinesWithCost.preservingClosureDescriptorAgreement
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {Supported : ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop}
    (runtimeRefines :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels module hostEnv Supported letCost Invariant) :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels module hostEnv Supported letCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
            targetLocals witness ∧
          targetStore.host.closureDescriptors =
            witness.closureDescriptors) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
      externalsPreserved, hostDescriptorsPreserved,
      witnessDescriptorsPreserved, transports, transfer, nextInvariant⟩ :=
    runtimeRefines supported stepFits invariant.1 sourceStep valueCompiled
      valueAdapted resultFound
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
    externalsPreserved, hostDescriptorsPreserved,
    witnessDescriptorsPreserved, transports, transfer, nextInvariant,
    hostDescriptorsPreserved.trans
      (invariant.2.trans witnessDescriptorsPreserved.symm)⟩

/--
The production compiler, adapter, resolver, concrete runtime, and source reuse
semantics instantiate the uniform facts-indexed law.
-/
theorem ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseSupported context) directLetAllocationCost
      (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported allocationFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  obtain ⟨related, ordinaryTokens, localFrame, budget⟩ := invariant
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
      externalsPreserved, descriptorsPreserved, witnessDescriptorsPreserved,
      transports, transfer, nextRelated, nextOrdinary, nextFrame, nextBudget,
      _schemaUpdates⟩ :=
    spec.reuseLetStep_of_capacity supported allocationFits related
      ordinaryTokens budget localFrame sourceStep valueCompiled valueAdapted
      resultFound
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
    externalsPreserved, descriptorsPreserved, witnessDescriptorsPreserved,
    transports, transfer, nextRelated, nextOrdinary, nextFrame, nextBudget⟩

/-- Successful validated reuse retains its source-determined schema update
through the complete facts-indexed resource successor. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithSchema_reuse
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseSupported context) directLetAllocationCost
      (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    schema supported allocationFits invariant sourceStep valueCompiled
    valueAdapted resultFound
  obtain ⟨related, ordinaryTokens, localFrame, budget⟩ := invariant
  obtain ⟨nextStore, nextLocals, nextWitness, nextFacts, step,
      externalsPreserved, descriptorsPreserved, witnessDescriptorsPreserved,
      transports, transfer, nextRelated, nextOrdinary, nextFrame, nextBudget,
      schemaUpdates⟩ :=
    spec.reuseLetStep_of_capacity supported allocationFits related
      ordinaryTokens budget localFrame sourceStep valueCompiled valueAdapted
      resultFound
  obtain ⟨nextSchema, schemaUpdate⟩ := schemaUpdates schema
  exact ⟨nextStore, nextLocals, nextWitness, nextFacts, nextSchema, step,
    externalsPreserved, descriptorsPreserved, witnessDescriptorsPreserved,
    transports, transfer, ⟨nextRelated, nextOrdinary, nextFrame, nextBudget⟩,
    schemaUpdate⟩

/--
Cost-zero local aliases preserve the facts-indexed reuse frame.

The authoritative validator transfer erases only the destination's shadowed
fact. Source and concrete heaps are unchanged, so old capacity evidence and
ordinary-token provenance cross the step by reflexive transport.
-/
theorem ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_localAlias
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => LocalAliasSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ invariant sourceStep valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨sourceId, kind, valueEq, resultKind, sourceCompiled, resultCompiled⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  have sourceFacts :
      nextRuntime = sourceRuntime ∧
        lookup sourceEnv sourceId = some sourceValue := by
    unfold SourceLetResult at sourceStep
    simp only [evalLetValue, valueEq] at sourceStep
    have emptyArgs : evalArgs sourceEnv #[] = .ok #[] := by
      unfold evalArgs
      simp
      rfl
    cases sourceLookupEq : lookup sourceEnv sourceId with
    | none =>
        have lookupFailed :
            lookupValue sourceEnv sourceId =
              .error (.unknownVar sourceId) := by
          simp [lookupValue, sourceLookupEq]
        rw [lookupFailed] at sourceStep
        contradiction
    | some actual =>
        have lookupSucceeded :
            lookupValue sourceEnv sourceId = .ok actual := by
          simp [lookupValue, sourceLookupEq]
        rw [lookupSucceeded, emptyArgs] at sourceStep
        have pairEq :
            (sourceRuntime, LetAction.value actual) =
              (nextRuntime, LetAction.value sourceValue) := by
          change
            Except.ok (sourceRuntime, LetAction.value actual) =
              Except.ok (nextRuntime, LetAction.value sourceValue)
            at sourceStep
          exact Except.ok.inj sourceStep
        have runtimeEq : sourceRuntime = nextRuntime :=
          congrArg Prod.fst pairEq
        have actionEq :
            LetAction.value actual = LetAction.value sourceValue :=
          congrArg Prod.snd pairEq
        have actualEq : actual = sourceValue :=
          LetAction.value.inj actionEq
        exact ⟨runtimeEq.symm, congrArg some actualEq⟩
  rcases sourceFacts with ⟨rfl, sourceLookup⟩
  obtain ⟨sourceIndex, sourceFound, sourceKindAt⟩ :=
    spec.localsAligned sourceCompiled
  obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
    spec.localsAligned resultCompiled
  rw [resultFound] at alignedResultFound
  injection alignedResultFound with resultIndexEq
  subst alignedResultIndex
  obtain ⟨physical, sourcePhysical, physicalRelated⟩ :=
    related.stateRelated.resolve sourceLookup sourceFound sourceKindAt
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet sourceId] := by
    have emptyCompiled :
        Fir.Wasm.compileArgs context #[] = .ok ([], #[]) := by
      rfl
    simp [Fir.Wasm.compileLetValue, valueEq, resultKind, sourceCompiled,
      emptyCompiled]
    rfl
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  have expectedAdapted :
      instructions sourceModule sourceFunction labels [.localGet sourceId] =
        .ok [.localGet sourceIndex] := by
    have sourceFound' :
        findFVar?
            (sourceFunction.params.toList ++ sourceFunction.locals.toList)
            sourceId =
          some sourceIndex := by
      simpa [functionBindings] using sourceFound
    simp [instructions, instruction, sourceFound']
    rfl
  rw [expectedAdapted] at valueAdapted
  injection valueAdapted with targetValueEq
  subst targetValue
  obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
    frameAligned.set? (nextRuntime := nextRuntime)
      (nextEnv := bind sourceEnv decl.fvarId sourceValue)
      (nextStore := targetStore) (nextWitness := witness)
      (physical := physical) resultFound
  have step :
      LetStepSimulates context sourceFunction target.wasmModule hosts.env decl
        [.localGet sourceIndex] nextRuntime nextRuntime sourceEnv
        sourceValue targetStore targetStore targetLocals updated resultIndex
        witness witness :=
    letStepSimulates_localAlias valueEq sourceLookup related.stateRelated
      resultFound resultKindAt sourcePhysical physicalRelated targetSet
  have nextRelated :
      ReuseCapacityStateRelated
        (eraseReuseCapacityFact facts decl.fvarId) sourceFunction nextRuntime
        (bind sourceEnv decl.fvarId sourceValue) targetStore updated witness :=
    related.ofLetStepEraseOfSet step resultFound targetSet
      (WitnessTransport.refl witness)
      (HeaderCapacityTransport.refl targetStore.host.runtime.heap witness)
  have nextOrdinary :
      ReuseTokenOrdinaryRel (eraseReuseCapacityFact facts decl.fvarId)
        nextRuntime (bind sourceEnv decl.fvarId sourceValue) :=
    ordinaryTokens.eraseBind
      (OrdinaryPersistenceTransport.refl nextRuntime)
  have transfer :
      reuseCapacityLetFacts? facts decl =
        some (eraseReuseCapacityFact facts decl.fvarId) := by
    simp [reuseCapacityLetFacts?, valueEq]
  have costZero : directLetAllocationCost decl = 0 := by
    simp [directLetAllocationCost, valueEq]
  exact ⟨targetStore, updated, witness,
    eraseReuseCapacityFact facts decl.fvarId, step, rfl, rfl, rfl,
    DirectLetStepTransports.refl nextRuntime targetStore witness, transfer,
    ⟨nextRelated, nextOrdinary, nextFrameAligned,
      by simpa [costZero] using budget⟩,
    RefinementWitness.Extends.refl witness⟩

/-- Compatibility projection of the extension-strengthened alias law. -/
theorem ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_localAlias
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => LocalAliasSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  exact ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
    (context := context) (sourceModule := sourceModule)
    (sourceFunction := sourceFunction) (labels := labels)
    (module := target.wasmModule) (hostEnv := hosts.env)
    (Supported := fun _ decl => LocalAliasSupported context decl)
    (letCost := directLetAllocationCost)
    (Invariant := ConcreteReuseCapacityFrame sourceFunction)
    spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_localAlias

/--
Immediate integer and `USize` literals preserve the facts-indexed reuse frame.
Their source and target heap transitions are both identities.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_immediateLiteral
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => ImmediateLiteralSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ invariant sourceStep valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨literal, resultKind, valueEq, valueKind, resultCompiled, shape⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  obtain ⟨rfl, rfl⟩ :=
    sourceLetResult_immediateLiteral_eq shape valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [shape.symbolicInstruction] :=
    shape.compileLetValue_eq valueEq valueKind
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  have expectedAdapted :
      instructions sourceModule sourceFunction labels
          [shape.symbolicInstruction] =
        .ok [shape.targetInstruction] :=
    shape.instructions_eq
  rw [expectedAdapted] at valueAdapted
  injection valueAdapted with targetValueEq
  subst targetValue
  obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
    spec.localsAligned resultCompiled
  rw [resultFound] at alignedResultFound
  injection alignedResultFound with resultIndexEq
  subst alignedResultIndex
  obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
    frameAligned.set?
      (nextRuntime := nextRuntime)
      (nextEnv := bind sourceEnv decl.fvarId shape.sourceValue)
      (nextStore := targetStore)
      (nextWitness := witness)
      (physical := shape.physical) resultFound
  have step :
      LetStepSimulates context sourceFunction target.wasmModule hosts.env decl
        [shape.targetInstruction] nextRuntime nextRuntime sourceEnv
        shape.sourceValue targetStore targetStore targetLocals updated
        resultIndex witness witness :=
    letStepSimulates_immediateLiteral shape sourceStep related.stateRelated
      resultFound resultKindAt targetSet
  have nextRelated :
      ReuseCapacityStateRelated
        (eraseReuseCapacityFact facts decl.fvarId) sourceFunction nextRuntime
        (bind sourceEnv decl.fvarId shape.sourceValue) targetStore updated
        witness :=
    related.ofHeapPreservingLetStepErase step resultFound targetSet
      (WitnessTransport.refl witness) rfl
  have nextOrdinary :
      ReuseTokenOrdinaryRel (eraseReuseCapacityFact facts decl.fvarId)
        nextRuntime (bind sourceEnv decl.fvarId shape.sourceValue) :=
    ordinaryTokens.eraseBind
      (OrdinaryPersistenceTransport.refl nextRuntime)
  have transfer :
      reuseCapacityLetFacts? facts decl =
        some (eraseReuseCapacityFact facts decl.fvarId) := by
    simp [reuseCapacityLetFacts?, valueEq]
  have costZero : directLetAllocationCost decl = 0 := by
    cases shape <;> simp [directLetAllocationCost, valueEq]
  exact ⟨targetStore, updated, witness,
    eraseReuseCapacityFact facts decl.fvarId, step, rfl, rfl, rfl,
    DirectLetStepTransports.refl nextRuntime targetStore witness, transfer,
    ⟨nextRelated, nextOrdinary, nextFrameAligned,
      by simpa [costZero] using budget⟩,
    RefinementWitness.Extends.refl witness⟩

/-- Compatibility projection of the extension-strengthened immediate law. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_immediateLiteral
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => ImmediateLiteralSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  exact ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
    (context := context) (sourceModule := sourceModule)
    (sourceFunction := sourceFunction) (labels := labels)
    (module := target.wasmModule) (hostEnv := hosts.env)
    (Supported := fun _ decl => ImmediateLiteralSupported context decl)
    (letCost := directLetAllocationCost)
    (Invariant := ConcreteReuseCapacityFrame sourceFunction)
    spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_immediateLiteral

/--
Successful `USize` projections preserve the facts-indexed reuse frame. Both
source and concrete heaps are unchanged; the concrete host only clears its
failure slot before writing the projected local.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_usizeProjection
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => USizeProjectionSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ invariant sourceStep valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨index, objectId, objectKind, valueEq, resultKind, objectCompiled,
      objectRefines, resultCompiled⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  obtain ⟨sourceObject, value, rfl, rfl, sourceLookup, projected⟩ :=
    sourceLetResult_usizeProjection_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId,
          .call (.runtime (.usizeProj index))] :=
    compileLetValue_usizeProjection valueEq resultKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId]) (operation := .usizeProj index) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        related.stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          obtain ⟨info, fieldKinds, descriptor⟩ :=
            FirTalos.Concrete.ConcreteRuntimeRel.constructorDescriptor_of_getUSizeSlot
              related.stateRelated.1 objectRelated projected
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            frameAligned.set?
              (nextRuntime := nextRuntime)
              (nextEnv := bind sourceEnv decl.fvarId (.usize value))
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := .i32 (UInt32.ofNat value.toNat)) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.usizeProjectionCall callFound
          have step :=
            letStepSimulates_usizeProjection (context := context) valueEq
              sourceLookup projected related.stateRelated resultFound
              resultKindAt hObject objectRelated descriptor imported
              spec.hostsSatisfy inBounds contracted params results targetSet
          have nextRelated :
              ReuseCapacityStateRelated
                (eraseReuseCapacityFact facts decl.fvarId) sourceFunction
                nextRuntime (bind sourceEnv decl.fvarId (.usize value))
                (clearFailure targetStore) updated witness :=
            related.ofHeapPreservingLetStepErase step resultFound targetSet
              (WitnessTransport.refl witness) (by simp [clearFailure])
          have nextOrdinary :
              ReuseTokenOrdinaryRel
                (eraseReuseCapacityFact facts decl.fvarId) nextRuntime
                (bind sourceEnv decl.fvarId (.usize value)) :=
            ordinaryTokens.eraseBind
              (OrdinaryPersistenceTransport.refl nextRuntime)
          have transfer :
              reuseCapacityLetFacts? facts decl =
                some (eraseReuseCapacityFact facts decl.fvarId) := by
            simp [reuseCapacityLetFacts?, valueEq]
          have costZero : directLetAllocationCost decl = 0 := by
            simp [directLetAllocationCost, valueEq]
          exact ⟨clearFailure targetStore, updated, witness,
            eraseReuseCapacityFact facts decl.fvarId, step,
            by simp [clearFailure], by simp [clearFailure], rfl,
            DirectLetStepTransports.clearFailure nextRuntime targetStore witness,
            transfer,
            ⟨nextRelated, nextOrdinary, nextFrameAligned,
              by simpa [costZero, clearFailure] using budget⟩,
            RefinementWitness.Extends.refl witness⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/-- Compatibility projection of the extension-strengthened `USize` reader. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_usizeProjection
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => USizeProjectionSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  apply ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
  exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_usizeProjection

/--
Successful object-field projections preserve the facts-indexed reuse frame.
The checked read clears only the concrete failure slot.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_objectProjection
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => ObjectProjectionSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ invariant sourceStep valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨index, objectId, objectKind, resultKind, valueEq, valueKind,
      objectCompiled, objectRefines, resultCompiled, fieldKindAligned⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  obtain ⟨sourceObject, rfl, sourceLookup, projected⟩ :=
    sourceLetResult_objectProjection_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId,
          .call (.runtime (.objectProj index resultKind))] :=
    compileLetValue_objectProjection valueEq valueKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId])
      (operation := .objectProj index resultKind) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        related.stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          obtain ⟨info, fieldKinds, descriptor⟩ :=
            FirTalos.Concrete.ConcreteRuntimeRel.constructorDescriptor_of_getObjectField
              related.stateRelated.1 objectRelated projected
          have fieldKind :=
            fieldKindAligned sourceLookup objectRelated descriptor
          obtain ⟨resultWord, concreteRead, valueRelated⟩ :=
            FirTalos.Concrete.ConcreteRuntimeRel.readObjectField_refines
              related.stateRelated.1 objectRelated descriptor fieldKind
              projected
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            frameAligned.set?
              (nextRuntime := nextRuntime)
              (nextEnv := bind sourceEnv decl.fvarId sourceValue)
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := .i32 (UInt32.ofNat resultWord.value)) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.objectProjectionCall callFound
          have step :=
            letStepSimulates_objectProjection (context := context) valueEq
              sourceLookup projected related.stateRelated resultFound
              resultKindAt hObject objectRelated descriptor fieldKind
              concreteRead imported spec.hostsSatisfy inBounds contracted
              params results targetSet
          have nextRelated :
              ReuseCapacityStateRelated
                (eraseReuseCapacityFact facts decl.fvarId) sourceFunction
                nextRuntime (bind sourceEnv decl.fvarId sourceValue)
                (clearFailure targetStore) updated witness :=
            related.ofHeapPreservingLetStepErase step resultFound targetSet
              (WitnessTransport.refl witness) (by simp [clearFailure])
          have nextOrdinary :
              ReuseTokenOrdinaryRel
                (eraseReuseCapacityFact facts decl.fvarId) nextRuntime
                (bind sourceEnv decl.fvarId sourceValue) :=
            ordinaryTokens.eraseBind
              (OrdinaryPersistenceTransport.refl nextRuntime)
          have transfer :
              reuseCapacityLetFacts? facts decl =
                some (eraseReuseCapacityFact facts decl.fvarId) := by
            simp [reuseCapacityLetFacts?, valueEq]
          have costZero : directLetAllocationCost decl = 0 := by
            simp [directLetAllocationCost, valueEq]
          exact ⟨clearFailure targetStore, updated, witness,
            eraseReuseCapacityFact facts decl.fvarId, step,
            by simp [clearFailure], by simp [clearFailure], rfl,
            DirectLetStepTransports.clearFailure nextRuntime targetStore witness,
            transfer,
            ⟨nextRelated, nextOrdinary, nextFrameAligned,
              by simpa [costZero, clearFailure] using budget⟩,
            RefinementWitness.Extends.refl witness⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/-- Compatibility projection of the extension-strengthened object reader. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_objectProjection
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => ObjectProjectionSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  apply ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
  exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_objectProjection

/--
Successful packed-scalar projections preserve the facts-indexed reuse frame.
As with the other readers, the source heap is unchanged and the concrete host
only clears failure metadata.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_scalarProjection
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => ScalarProjectionSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ invariant sourceStep valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨width, offset, objectId, objectKind, resultKind, valueEq, valueKind,
      objectCompiled, objectRefines, resultCompiled, valueKindAligned⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  obtain ⟨sourceObject, scalar, rfl, rfl, sourceLookup, projected⟩ :=
    sourceLetResult_scalarProjection_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId,
          .call (.runtime (.scalarProj width offset resultKind))] :=
    compileLetValue_scalarProjection valueEq valueKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId])
      (operation := .scalarProj width offset resultKind) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        related.stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          have kindAligned := valueKindAligned sourceLookup projected
          obtain ⟨physical, operation, resultRelated⟩ :=
            scalarProjStep_of_refines related.stateRelated.1 objectRelated
              projected kindAligned
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            frameAligned.set?
              (nextRuntime := nextRuntime)
              (nextEnv := bind sourceEnv decl.fvarId (.scalar scalar))
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := physical) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.scalarProjectionCall callFound
          have step :=
            letStepSimulates_scalarProjection (context := context) valueEq
              sourceLookup projected related.stateRelated resultFound
              resultKindAt hObject resultRelated imported spec.hostsSatisfy
              inBounds contracted params results operation targetSet
          have nextRelated :
              ReuseCapacityStateRelated
                (eraseReuseCapacityFact facts decl.fvarId) sourceFunction
                nextRuntime (bind sourceEnv decl.fvarId (.scalar scalar))
                (clearFailure targetStore) updated witness :=
            related.ofHeapPreservingLetStepErase step resultFound targetSet
              (WitnessTransport.refl witness) (by simp [clearFailure])
          have nextOrdinary :
              ReuseTokenOrdinaryRel
                (eraseReuseCapacityFact facts decl.fvarId) nextRuntime
                (bind sourceEnv decl.fvarId (.scalar scalar)) :=
            ordinaryTokens.eraseBind
              (OrdinaryPersistenceTransport.refl nextRuntime)
          have transfer :
              reuseCapacityLetFacts? facts decl =
                some (eraseReuseCapacityFact facts decl.fvarId) := by
            simp [reuseCapacityLetFacts?, valueEq]
          have costZero : directLetAllocationCost decl = 0 := by
            simp [directLetAllocationCost, valueEq]
          exact ⟨clearFailure targetStore, updated, witness,
            eraseReuseCapacityFact facts decl.fvarId, step,
            by simp [clearFailure], by simp [clearFailure], rfl,
            DirectLetStepTransports.clearFailure nextRuntime targetStore witness,
            transfer,
            ⟨nextRelated, nextOrdinary, nextFrameAligned,
              by simpa [costZero, clearFailure] using budget⟩,
            RefinementWitness.Extends.refl witness⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/-- Compatibility projection of the extension-strengthened scalar reader. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_scalarProjection
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => ScalarProjectionSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  apply ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
  exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_scalarProjection

/--
Successful integer boxing erases the destination reuse fact and preserves all
older facts across its immediate and fresh heap-box branches.
The source transition likewise either preserves the heap or appends one fresh
ordinary cell.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_box
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => BoxSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported allocationFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨scalarId, kind, resultKind, valueEq, valueKind, resultKindEq,
      scalarCompiled, annotationKind, resultCompiled⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  obtain ⟨sourceScalar, sourceLookup, semanticBox⟩ :=
    sourceLetResult_box_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet scalarId,
          .call (.runtime (.box kind.abiKind resultKind))] :=
    compileLetValue_box valueEq valueKind scalarCompiled annotationKind
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, scalarFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [scalarId])
      (operation := .box kind.abiKind resultKind) valueAdapted
  cases scalarFound with
  | cons scalarFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedScalarIndex, alignedScalarFound, scalarKindAt⟩ :=
        spec.localsAligned scalarCompiled
      rw [scalarFound] at alignedScalarFound
      injection alignedScalarFound with scalarIndexEq
      subst alignedScalarIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨physical, hScalar, physicalRelated⟩ :=
        related.stateRelated.resolve sourceLookup scalarFound scalarKindAt
      obtain ⟨scalar, kindEq, sourceScalarEq, physicalEq⟩ :=
        physicalRelated.boxedScalar_of_kind
      subst sourceScalar
      subst physical
      have boxFits :
          boxScalarAllocationBytes ≤ remainingBytes := by
        simpa [directLetAllocationCost, valueEq] using allocationFits
      obtain ⟨heap, word, boxed, remainingBudget⟩ :=
        related.stateRelated.1.heap.frontier.boxScalar_eq_ok_of_budget scalar
          budget boxFits
      obtain ⟨updated, targetSet⟩ :=
        FirTalos.Correctness.locals_set?_exists
          (locals := targetLocals)
          (frameAligned.validIndex resultFound)
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        spec.boxCall callFound
      obtain ⟨actualRuntime, actualValue, nextWitness, extension,
          closureAllocationsPersistent, nextRuntimeRelated, valueRelated,
          step⟩ :=
        letStepSimulates_box (context := context) kindEq resultKindEq valueEq
          sourceLookup related.stateRelated resultFound resultKindAt hScalar boxed imported
          spec.hostsSatisfy inBounds contracted params results targetSet
      obtain ⟨runtimeEq, sourceValueEq⟩ :=
        SourceLetResult.deterministic sourceStep step.1
      subst actualRuntime
      subst actualValue
      have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
      have nextFrame :
          ConcreteLocalFrameAligned sourceFunction nextRuntime
            (bind sourceEnv decl.fvarId sourceValue)
            (replaceHeap targetStore heap) updated nextWitness :=
        ⟨lengths.1.trans frameAligned.1, lengths.2.trans frameAligned.2⟩
      have capacityTransport :
          HeaderCapacityTransport targetStore.host.runtime.heap heap witness :=
        HeaderCapacityTransport.boxScalar targetStore.host.runtime.heap heap
          witness scalar word related.stateRelated.1.heap.frontier boxed
      have nextRelated :
          ReuseCapacityStateRelated
            (eraseReuseCapacityFact facts decl.fvarId) sourceFunction
            nextRuntime (bind sourceEnv decl.fvarId sourceValue)
            (replaceHeap targetStore heap) updated nextWitness :=
        related.ofLetStepEraseOfSet step resultFound targetSet
          (WitnessTransport.ofExtension extension) capacityTransport
      have nextOrdinary :
          ReuseTokenOrdinaryRel
            (eraseReuseCapacityFact facts decl.fvarId) nextRuntime
            (bind sourceEnv decl.fvarId sourceValue) :=
        ordinaryTokens.eraseBind
          (box_ordinaryPersistenceTransport semanticBox)
      have transfer :
          reuseCapacityLetFacts? facts decl =
            some (eraseReuseCapacityFact facts decl.fvarId) := by
        simp [reuseCapacityLetFacts?, valueEq]
      have nextBudget :
          (replaceHeap targetStore heap).host.runtime.heap.AddressSpaceBudget
            (remainingBytes - boxScalarAllocationBytes) := by
        simpa [replaceHeap, clearFailure] using remainingBudget
      exact ⟨replaceHeap targetStore heap, updated, nextWitness,
        eraseReuseCapacityFact facts decl.fvarId, step,
        by simp [replaceHeap, clearFailure],
        by simp [replaceHeap, clearFailure], extension.closureDescriptors,
        DirectLetStepTransports.replaceHeap
          (WitnessTransport.ofExtension extension) extension.closureDispatch
          extension.closureDescriptors closureAllocationsPersistent
          capacityTransport
          (box_ordinaryPersistenceTransport semanticBox)
          (box_preserves_globals semanticBox),
        transfer, ⟨nextRelated, nextOrdinary, nextFrame, by
          simpa [directLetAllocationCost, valueEq] using nextBudget⟩,
        extension⟩

/-- Compatibility projection of the extension-strengthened boxing law. -/
theorem ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_box
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => BoxSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  apply ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
  exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_box

/--
Natural literals erase the destination reuse fact while transporting older
facts through the immediate or fresh limb-object branch selected by the
concrete allocator.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_naturalLiteral
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => NaturalLiteralSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported allocationFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨value, valueEq, valueKind, resultCompiled⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  have naturalFits :
      naturalAllocationBytes value ≤ remainingBytes := by
    simpa [directLetAllocationCost, valueEq] using allocationFits
  obtain ⟨heap, word, allocated, remainingBudget⟩ :=
    related.stateRelated.1.heap.frontier.allocateNatural_eq_ok_of_budget value
      budget naturalFits
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.call (.runtime (.literal (.nat value) .tobject))] :=
    compileLetValue_naturalLiteral valueEq valueKind
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  cases callFound :
      callIndex? sourceModule
        (.runtime (.literal (.nat value) .tobject)) with
  | none =>
      simp [instructions, instruction, callFound] at valueAdapted
  | some callIndex =>
      have expectedAdapted :
          instructions sourceModule sourceFunction labels
              [.call (.runtime (.literal (.nat value) .tobject))] =
            .ok [.call callIndex] := by
        simp [instructions, instruction, callFound]
        rfl
      rw [expectedAdapted] at valueAdapted
      injection valueAdapted with targetValueEq
      subst targetValue
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨updated, targetSet⟩ :=
        FirTalos.Correctness.locals_set?_exists
          (locals := targetLocals)
          (frameAligned.validIndex resultFound)
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        spec.naturalLiteralCall callFound
      obtain ⟨nextWitness, extension, closureAllocationsPersistent,
          nextRuntimeRelated, valueRelated, step⟩ :=
        letStepSimulates_naturalLiteral (context := context) valueEq
          related.stateRelated resultFound resultKindAt allocated imported
          spec.hostsSatisfy inBounds contracted params results targetSet
      obtain ⟨runtimeEq, sourceValueEq⟩ :=
        SourceLetResult.deterministic sourceStep step.1
      subst nextRuntime
      subst sourceValue
      have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
      have nextFrame :
          ConcreteLocalFrameAligned sourceFunction
            (literal sourceRuntime (.nat value)).1
            (bind sourceEnv decl.fvarId
              (literal sourceRuntime (.nat value)).2)
            (replaceHeap targetStore heap) updated nextWitness :=
        ⟨lengths.1.trans frameAligned.1, lengths.2.trans frameAligned.2⟩
      have capacityTransport :
          HeaderCapacityTransport targetStore.host.runtime.heap heap witness :=
        HeaderCapacityTransport.allocateNatural targetStore.host.runtime.heap
          heap witness value word related.stateRelated.1.heap.frontier allocated
      have nextRelated :
          ReuseCapacityStateRelated
            (eraseReuseCapacityFact facts decl.fvarId) sourceFunction
            (literal sourceRuntime (.nat value)).1
            (bind sourceEnv decl.fvarId
              (literal sourceRuntime (.nat value)).2)
            (replaceHeap targetStore heap) updated nextWitness :=
        related.ofLetStepEraseOfSet step resultFound targetSet
          (WitnessTransport.ofExtension extension) capacityTransport
      have nextOrdinary :
          ReuseTokenOrdinaryRel
            (eraseReuseCapacityFact facts decl.fvarId)
            (literal sourceRuntime (.nat value)).1
            (bind sourceEnv decl.fvarId
              (literal sourceRuntime (.nat value)).2) :=
        ordinaryTokens.eraseBind
          (literal_ordinaryPersistenceTransport sourceRuntime (.nat value))
      have transfer :
          reuseCapacityLetFacts? facts decl =
            some (eraseReuseCapacityFact facts decl.fvarId) := by
        simp [reuseCapacityLetFacts?, valueEq]
      have nextBudget :
          (replaceHeap targetStore heap).host.runtime.heap.AddressSpaceBudget
            (remainingBytes - naturalAllocationBytes value) := by
        simpa [replaceHeap, clearFailure] using remainingBudget
      exact ⟨replaceHeap targetStore heap, updated, nextWitness,
        eraseReuseCapacityFact facts decl.fvarId, step,
        by simp [replaceHeap, clearFailure],
        by simp [replaceHeap, clearFailure], extension.closureDescriptors,
        DirectLetStepTransports.replaceHeap
          (WitnessTransport.ofExtension extension) extension.closureDispatch
          extension.closureDescriptors closureAllocationsPersistent
          capacityTransport
          (literal_ordinaryPersistenceTransport sourceRuntime (.nat value))
          (literal_preserves_globals sourceRuntime (.nat value)),
        transfer, ⟨nextRelated, nextOrdinary, nextFrame, by
          simpa [directLetAllocationCost, valueEq] using nextBudget⟩,
        extension⟩

/-- Compatibility projection of the extension-strengthened natural law. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_naturalLiteral
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => NaturalLiteralSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  apply ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
  exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_naturalLiteral

/--
UTF-8 String literals erase the destination reuse fact and transport all older
facts through the fresh ordinary source cell and concrete prefix extension.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_stringLiteral
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => StringLiteralSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported allocationFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  rcases supported with
    ⟨value, valueEq, valueKind, resultCompiled⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  have stringFits :
      align8 (headerBytes + containerExtent (stringUtf8Bytes value).length) ≤
        remainingBytes := by
    simpa [directLetAllocationCost, valueEq] using allocationFits
  obtain ⟨heap, word, allocated, remainingBudget⟩ :=
    related.stateRelated.1.heap.frontier.allocateString_eq_ok_of_budget value
      budget stringFits
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.call (.runtime (.literal (.str value) .object))] :=
    compileLetValue_stringLiteral valueEq valueKind
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  cases callFound :
      callIndex? sourceModule
        (.runtime (.literal (.str value) .object)) with
  | none =>
      simp [instructions, instruction, callFound] at valueAdapted
  | some callIndex =>
      have expectedAdapted :
          instructions sourceModule sourceFunction labels
              [.call (.runtime (.literal (.str value) .object))] =
            .ok [.call callIndex] := by
        simp [instructions, instruction, callFound]
        rfl
      rw [expectedAdapted] at valueAdapted
      injection valueAdapted with targetValueEq
      subst targetValue
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨updated, targetSet⟩ :=
        FirTalos.Correctness.locals_set?_exists
          (locals := targetLocals)
          (frameAligned.validIndex resultFound)
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        spec.stringLiteralCall callFound
      obtain ⟨nextWitness, extension, closureAllocationsPersistent,
          nextRuntimeRelated, valueRelated, step⟩ :=
        letStepSimulates_stringLiteral (context := context) valueEq
          related.stateRelated resultFound resultKindAt allocated imported
          spec.hostsSatisfy inBounds contracted params results targetSet
      obtain ⟨runtimeEq, sourceValueEq⟩ :=
        SourceLetResult.deterministic sourceStep step.1
      subst nextRuntime
      subst sourceValue
      have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
      have nextFrame :
          ConcreteLocalFrameAligned sourceFunction
            (literal sourceRuntime (.str value)).1
            (bind sourceEnv decl.fvarId
              (literal sourceRuntime (.str value)).2)
            (replaceHeap targetStore heap) updated nextWitness :=
        ⟨lengths.1.trans frameAligned.1, lengths.2.trans frameAligned.2⟩
      have capacityTransport :
          HeaderCapacityTransport targetStore.host.runtime.heap heap witness :=
        HeaderCapacityTransport.allocateString targetStore.host.runtime.heap
          heap witness value word related.stateRelated.1.heap.frontier allocated
      have nextRelated :
          ReuseCapacityStateRelated
            (eraseReuseCapacityFact facts decl.fvarId) sourceFunction
            (literal sourceRuntime (.str value)).1
            (bind sourceEnv decl.fvarId
              (literal sourceRuntime (.str value)).2)
            (replaceHeap targetStore heap) updated nextWitness :=
        related.ofLetStepEraseOfSet step resultFound targetSet
          (WitnessTransport.ofExtension extension) capacityTransport
      have nextOrdinary :
          ReuseTokenOrdinaryRel
            (eraseReuseCapacityFact facts decl.fvarId)
            (literal sourceRuntime (.str value)).1
            (bind sourceEnv decl.fvarId
              (literal sourceRuntime (.str value)).2) :=
        ordinaryTokens.eraseBind
          (literal_ordinaryPersistenceTransport sourceRuntime (.str value))
      have transfer :
          reuseCapacityLetFacts? facts decl =
            some (eraseReuseCapacityFact facts decl.fvarId) := by
        simp [reuseCapacityLetFacts?, valueEq]
      have nextBudget :
          (replaceHeap targetStore heap).host.runtime.heap.AddressSpaceBudget
            (remainingBytes -
              align8
                (headerBytes + containerExtent (stringUtf8Bytes value).length)) := by
        simpa [replaceHeap, clearFailure] using remainingBudget
      exact ⟨replaceHeap targetStore heap, updated, nextWitness,
        eraseReuseCapacityFact facts decl.fvarId, step,
        by simp [replaceHeap, clearFailure],
        by simp [replaceHeap, clearFailure], extension.closureDescriptors,
        DirectLetStepTransports.replaceHeap
          (WitnessTransport.ofExtension extension) extension.closureDispatch
          extension.closureDescriptors closureAllocationsPersistent
          capacityTransport
          (literal_ordinaryPersistenceTransport sourceRuntime (.str value))
          (literal_preserves_globals sourceRuntime (.str value)),
        transfer, ⟨nextRelated, nextOrdinary, nextFrame, by
          simpa [directLetAllocationCost, valueEq] using nextBudget⟩,
        extension⟩

/-- Compatibility projection of the extension-strengthened String law. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_stringLiteral
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => StringLiteralSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  apply ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
  exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_stringLiteral

/--
Successful typed unboxing preserves the facts-indexed reuse frame. The source
heap and concrete heap are unchanged, so the destination fact is erased while
all older capacity facts and ordinary-token obligations cross reflexively.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_unbox
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => UnboxSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ invariant sourceStep valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨objectId, objectKind, kind, valueEq, resultTypeEq, valueKind,
      objectCompiled, objectRefines, resultCompiled, kindCompatible⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  obtain ⟨sourceObject, rfl, sourceLookup, unboxed⟩ :=
    sourceLetResult_unbox_eq valueEq resultTypeEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId,
          .call (.runtime (.unbox kind.abiKind))] :=
    compileLetValue_unbox valueEq valueKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId])
      (operation := .unbox kind.abiKind) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        related.stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          have compatible := kindCompatible sourceLookup unboxed
          obtain ⟨scalar, unboxObjectRelated, concreteRead, sourceValueEq⟩ :=
            FirTalos.Concrete.ConcreteRuntimeRel.unboxFacts_of_sourceCompatible
              related.stateRelated.1 objectRelated compatible unboxed
          subst sourceValue
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            frameAligned.set?
              (nextRuntime := nextRuntime)
              (nextEnv := bind sourceEnv decl.fvarId scalar.semanticValue)
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := physicalOfLane scalar.lane) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.unboxCall callFound
          have step :=
            letStepSimulates_unbox (context := context) valueEq resultTypeEq
              sourceLookup unboxed related.stateRelated resultFound
              resultKindAt hObject unboxObjectRelated concreteRead imported
              spec.hostsSatisfy inBounds contracted params results targetSet
          have nextRelated :
              ReuseCapacityStateRelated
                (eraseReuseCapacityFact facts decl.fvarId) sourceFunction
                nextRuntime
                (bind sourceEnv decl.fvarId scalar.semanticValue)
                (clearFailure targetStore) updated witness :=
            related.ofHeapPreservingLetStepErase step resultFound targetSet
              (WitnessTransport.refl witness) (by simp [clearFailure])
          have nextOrdinary :
              ReuseTokenOrdinaryRel
                (eraseReuseCapacityFact facts decl.fvarId) nextRuntime
                (bind sourceEnv decl.fvarId scalar.semanticValue) :=
            ordinaryTokens.eraseBind
              (OrdinaryPersistenceTransport.refl nextRuntime)
          have transfer :
              reuseCapacityLetFacts? facts decl =
                some (eraseReuseCapacityFact facts decl.fvarId) := by
            simp [reuseCapacityLetFacts?, valueEq]
          have costZero : directLetAllocationCost decl = 0 := by
            simp [directLetAllocationCost, valueEq]
          exact ⟨clearFailure targetStore, updated, witness,
            eraseReuseCapacityFact facts decl.fvarId, step,
            by simp [clearFailure], by simp [clearFailure], rfl,
            DirectLetStepTransports.clearFailure nextRuntime targetStore witness,
            transfer,
            ⟨nextRelated, nextOrdinary, nextFrameAligned,
              by simpa [costZero, clearFailure] using budget⟩,
            RefinementWitness.Extends.refl witness⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/-- Compatibility projection of the extension-strengthened unbox law. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_unbox
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => UnboxSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  apply ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
  exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_unbox

/--
Successful sharing observations preserve the facts-indexed reuse frame. They
only inspect ownership state and clear the concrete failure slot.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_isShared
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => IsSharedSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ invariant sourceStep valueCompiled valueAdapted resultFound
  rcases supported with
    ⟨objectId, objectKind, valueEq, valueKind, objectCompiled, objectRefines,
      resultCompiled⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  obtain ⟨sourceObject, shared, rfl, rfl, sourceLookup, evaluated⟩ :=
    sourceLetResult_isShared_eq valueEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId, .call (.runtime .isShared)] :=
    compileLetValue_isShared valueEq valueKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId]) (operation := .isShared) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        related.stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            frameAligned.set?
              (nextRuntime := nextRuntime)
              (nextEnv :=
                bind sourceEnv decl.fvarId (.scalar (.uint8 shared)))
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := .i32 (UInt32.ofNat shared.toNat)) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.isSharedCall callFound
          have step :=
            letStepSimulates_isShared (context := context) valueEq sourceLookup
              evaluated related.stateRelated resultFound resultKindAt hObject
              objectRelated imported spec.hostsSatisfy inBounds contracted
              params results targetSet
          have nextRelated :
              ReuseCapacityStateRelated
                (eraseReuseCapacityFact facts decl.fvarId) sourceFunction
                nextRuntime
                (bind sourceEnv decl.fvarId (.scalar (.uint8 shared)))
                (clearFailure targetStore) updated witness :=
            related.ofHeapPreservingLetStepErase step resultFound targetSet
              (WitnessTransport.refl witness) (by simp [clearFailure])
          have nextOrdinary :
              ReuseTokenOrdinaryRel
                (eraseReuseCapacityFact facts decl.fvarId) nextRuntime
                (bind sourceEnv decl.fvarId (.scalar (.uint8 shared))) :=
            ordinaryTokens.eraseBind
              (OrdinaryPersistenceTransport.refl nextRuntime)
          have transfer :
              reuseCapacityLetFacts? facts decl =
                some (eraseReuseCapacityFact facts decl.fvarId) := by
            simp [reuseCapacityLetFacts?, valueEq]
          have costZero : directLetAllocationCost decl = 0 := by
            simp [directLetAllocationCost, valueEq]
          exact ⟨clearFailure targetStore, updated, witness,
            eraseReuseCapacityFact facts decl.fvarId, step,
            by simp [clearFailure], by simp [clearFailure], rfl,
            DirectLetStepTransports.clearFailure nextRuntime targetStore witness,
            transfer,
            ⟨nextRelated, nextOrdinary, nextFrameAligned,
              by simpa [costZero, clearFailure] using budget⟩,
            RefinementWitness.Extends.refl witness⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/-- Compatibility projection of the extension-strengthened sharing law. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_isShared
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => IsSharedSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  apply ReuseCapacityDirectLetRuntimeRefinesWithExtension.toRuntimeRefines
  exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_isShared

/--
Nonempty constructor allocation inserts the validator's exact constructor
capacity fact while preserving every older fact and ordinary token.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithSchema_nonemptyConstructor
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => NonemptyConstructorSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    schema supported allocationFits invariant sourceStep valueCompiled
    valueAdapted resultFound
  rcases supported with
    ⟨info, args, argumentCode, fieldKinds, resultKind, valueEq, tagFits,
      valueKind, argumentsCompiled, resultCompiled, operationWellFormed,
      nonempty, objectFieldsFit, usizeFieldsFit, scalarBytesFit⟩
  obtain ⟨related, ordinaryTokens, frameAligned, budget⟩ := invariant
  obtain ⟨semanticArgs, evaluated, semanticStep⟩ :=
    sourceLetResult_constructor_eq valueEq sourceStep
  have operationFacts :
      (info.size = fieldKinds.size ∧
        fieldKinds.all AbiKind.isObjectField = true) ∧
        (constructorKind info).refines resultKind = true := by
    simpa [RuntimeOp.abiWellFormed] using operationWellFormed
  have semanticArity : semanticArgs.size = info.size := by
    by_contra mismatch
    simp [allocCtor, mismatch, Bind.bind, Except.bind] at semanticStep
  have tagFits' : info.cidx < UInt32.size := by
    simpa [Fir.Wasm.constructorTagFitsI32] using tagFits
  have constructorFits :
      (ConstructorLayout.ofInfo info).allocationBytes ≤ remainingBytes := by
    simpa [directLetAllocationCost, valueEq] using allocationFits
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok (argumentCode ++
          [.call (.runtime (.allocCtor info fieldKinds resultKind))]) :=
    compileLetValue_constructor valueEq tagFits valueKind argumentsCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨targetArguments, callIndex, argumentsAdapted, callFound,
      targetValueEq⟩ :=
    instructions_append_call_eq valueAdapted
  subst targetValue
  obtain ⟨physicalArgs, argumentsReady, physicalArity, argumentsRelated⟩ :=
    constructorArgsReady_of_compileArgs spec.localsAligned argumentsCompiled
      argumentsAdapted evaluated related.stateRelated
  obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
    spec.localsAligned resultCompiled
  rw [resultFound] at alignedResultFound
  injection alignedResultFound with resultIndexEq
  subst alignedResultIndex
  obtain ⟨nextStore, word, nextWitness, operation, externalsPreserved,
      hostDispatchPreserved, hostDescriptorsPreserved,
      witnessDispatchPreserved, witnessDescriptorsPreserved, wasmGlobals,
      hostStaticLayout, extension, closureAllocationsPersistent,
      nextRuntimeRelated, failureClear, valueRelated, capacityValue,
      capacityTransport, remainingBudget, witnessEq⟩ :=
    constructorNonemptyStep_of_budget related.stateRelated.1 physicalArity
      argumentsRelated semanticStep semanticArity operationFacts.1.1.symm
      operationFacts.1.2 nonempty tagFits' objectFieldsFit usizeFieldsFit
      scalarBytesFit operationFacts.2 budget constructorFits
  obtain ⟨updated, targetSet⟩ :=
    FirTalos.Correctness.locals_set?_exists
      (locals := targetLocals)
      (frameAligned.validIndex resultFound)
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    spec.allocCtorCall callFound
  have physicalParams : imp.params.length = physicalArgs.length :=
    params.trans physicalArity.symm
  have step :=
    letStepSimulates_constructorArgs (context := context) valueEq evaluated
      semanticStep related.stateRelated resultFound resultKindAt argumentsReady
      imported spec.hostsSatisfy inBounds contracted physicalParams results
      operation extension nextRuntimeRelated failureClear valueRelated targetSet
  have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
  have nextFrame :
      ConcreteLocalFrameAligned sourceFunction nextRuntime
        (bind sourceEnv decl.fvarId sourceValue) nextStore updated nextWitness :=
    ⟨lengths.1.trans frameAligned.1, lengths.2.trans frameAligned.2⟩
  have nextRelated :
      ReuseCapacityStateRelated
        (insertReuseCapacityFact facts decl.fvarId
          (constructorReuseCapacityEvidence info))
        sourceFunction nextRuntime (bind sourceEnv decl.fvarId sourceValue)
        nextStore updated nextWitness :=
    related.ofConstructorLetStep step resultFound resultKindAt targetSet
      (WitnessTransport.ofExtension extension) capacityTransport capacityValue
  have nextOrdinary :
      ReuseTokenOrdinaryRel
        (insertReuseCapacityFact facts decl.fvarId
          (constructorReuseCapacityEvidence info))
        nextRuntime (bind sourceEnv decl.fvarId sourceValue) :=
    ordinaryTokens.bindObject
      (allocCtor_ordinaryPersistenceTransport semanticStep)
      (allocCtor_result_is_object semanticStep)
  have transfer :
      reuseCapacityLetFacts? facts decl =
        some
          (insertReuseCapacityFact facts decl.fvarId
            (constructorReuseCapacityEvidence info)) := by
    simp [reuseCapacityLetFacts?, valueEq]
  exact ⟨nextStore, updated, nextWitness,
    insertReuseCapacityFact facts decl.fvarId
      (constructorReuseCapacityEvidence info),
    schema.bind sourceRuntime.nextLocation info fieldKinds,
    step, externalsPreserved, hostDescriptorsPreserved,
    witnessDescriptorsPreserved, {
      toClosureTablesTransport := {
        hostDispatchPreserved := hostDispatchPreserved
        witnessDispatchPreserved := witnessDispatchPreserved
        hostDescriptorsPreserved := hostDescriptorsPreserved
        witnessDescriptorsPreserved := witnessDescriptorsPreserved }
      witnessTransport := WitnessTransport.ofExtension extension
      closureAllocationsPersistent := closureAllocationsPersistent
      capacity := capacityTransport
      ordinary := allocCtor_ordinaryPersistenceTransport semanticStep
      sourceGlobals := allocCtor_preserves_globals semanticStep
      wasmGlobals
      hostStaticLayout },
    transfer, ⟨nextRelated, nextOrdinary,
      nextFrame, by
        simpa [directLetAllocationCost, valueEq] using remainingBudget⟩,
    {
      shape := .constructor info args argumentCode fieldKinds valueEq
        argumentsCompiled nonempty
      witness := .allocated sourceRuntime.nextLocation word info fieldKinds
        extension (by rw [witnessEq]; simp) (by rw [witnessEq]; simp) }⟩

/-- Forgetting the constructor-schema ghost successor recovers the ordinary
nonempty-constructor resource law. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_nonemptyConstructor
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun _ decl => NonemptyConstructorSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction) := by
  exact ReuseCapacityDirectLetRuntimeRefinesWithSchema.toRuntimeRefines
    (context := context) (sourceModule := sourceModule)
    (sourceFunction := sourceFunction) (labels := labels)
    (module := target.wasmModule) (hostEnv := hosts.env)
    (Supported := fun _ decl => NonemptyConstructorSupported context decl)
    (letCost := directLetAllocationCost)
    (Invariant := ConcreteReuseCapacityFrame sourceFunction)
    spec.reuseCapacityDirectLetRuntimeRefinesWithSchema_nonemptyConstructor

/-- Direct declarations whose successful execution can change constructor
schema: retained/fresh reuse and nonempty constructor allocation. -/
def SchemaChangingDirectSupported (context : Fir.Wasm.Context)
    (facts : ReuseCapacityFacts) (decl : LCNF.LetDecl .impure) : Prop :=
  ReuseSupported context facts decl ∨ NonemptyConstructorSupported context decl

/-- The production compiler/resource law for the complete schema-changing
direct family. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithSchema_schemaChanging
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (SchemaChangingDirectSupported context) directLetAllocationCost
      (ConcreteReuseCapacityFrame sourceFunction) := by
  change
    ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun facts decl =>
        ReuseSupported context facts decl ∨
          NonemptyConstructorSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction)
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    schema supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  cases supported with
  | inl reuse =>
      exact spec.reuseCapacityDirectLetRuntimeRefinesWithSchema_reuse schema
        reuse stepFits invariant sourceStep valueCompiled valueAdapted
        resultFound
  | inr constructor =>
      exact
        spec.reuseCapacityDirectLetRuntimeRefinesWithSchema_nonemptyConstructor
          schema constructor stepFits invariant sourceStep valueCompiled
          valueAdapted resultFound

/-- The schema-changing direct family preserves the pure external handler
contracts and ownership descriptor agreement used by structured execution. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithSchema_schemaChanging_pureExternalOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    (externals : ExternalImpl)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (SchemaChangingDirectSupported context) directLetAllocationCost
      (ConcreteReuseCapacityPureExternalOwnershipFrame sourceFunction
        externals) := by
  have pure :
      ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
        sourceFunction labels target.wasmModule hosts.env
        (SchemaChangingDirectSupported context) directLetAllocationCost
        (ConcreteReuseCapacityPureExternalFrame sourceFunction externals) := by
    change
      ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
        sourceFunction labels target.wasmModule hosts.env
        (SchemaChangingDirectSupported context) directLetAllocationCost
        (fun facts remainingBytes sourceRuntime sourceEnv targetStore
            targetLocals witness =>
          ConcreteReuseCapacityFrame sourceFunction facts remainingBytes
              sourceRuntime sourceEnv targetStore targetLocals witness ∧
            (targetStore.host.externals.IntegerResultRefines externals ∧
              FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
                  targetStore.host.externals externals ∧
                FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
                  targetStore.host.externals externals))
    exact
      ReuseCapacityDirectLetRuntimeRefinesWithSchema.preservingExternalInvariant
        (ExternalInvariant := fun concrete =>
          concrete.IntegerResultRefines externals ∧
            FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
                concrete externals ∧
              FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
                concrete externals)
        spec.reuseCapacityDirectLetRuntimeRefinesWithSchema_schemaChanging
  change
    ReuseCapacityDirectLetRuntimeRefinesWithSchema context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (SchemaChangingDirectSupported context) directLetAllocationCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        ConcreteReuseCapacityPureExternalFrame sourceFunction externals facts
            remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness ∧
          targetStore.host.closureDescriptors = witness.closureDescriptors)
  exact
    ReuseCapacityDirectLetRuntimeRefinesWithSchema.preservingClosureDescriptorAgreement
      pure

/-- The complete direct family that leaves constructor-schema contents
unchanged while its refinement witness stays equal or grows monotonically. -/
def SchemaPreservingDirectSupported (context : Fir.Wasm.Context)
    (_facts : ReuseCapacityFacts) (decl : LCNF.LetDecl .impure) : Prop :=
  LocalAliasSupported context decl ∨ ImmediateLiteralSupported context decl ∨
    NaturalLiteralSupported context decl ∨
      USizeProjectionSupported context decl ∨
        ObjectProjectionSupported context decl ∨
          ScalarProjectionSupported context decl ∨
            BoxSupported context decl ∨ UnboxSupported context decl ∨
              IsSharedSupported context decl ∨
                StringLiteralSupported context decl

/-- Production monotone-witness law for every schema-preserving direct
operation. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_schemaPreserving
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (SchemaPreservingDirectSupported context) directLetAllocationCost
      (ConcreteReuseCapacityFrame sourceFunction) := by
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  rcases supported with supported | supported
  · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_localAlias
      supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound
  · rcases supported with supported | supported
    · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_immediateLiteral
        supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound
    · rcases supported with supported | supported
      · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_naturalLiteral
          supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound
      · rcases supported with supported | supported
        · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_usizeProjection
            supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound
        · rcases supported with supported | supported
          · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_objectProjection
              supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound
          · rcases supported with supported | supported
            · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_scalarProjection
                supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound
            · rcases supported with supported | supported
              · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_box
                  supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound
              · rcases supported with supported | supported
                · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_unbox
                    supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound
                · rcases supported with supported | supported
                  · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_isShared
                      supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound
                  · exact spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_stringLiteral
                      supported stepFits invariant sourceStep valueCompiled valueAdapted resultFound

/-- The monotone direct family preserves the production external/ownership
resource frame. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithExtension_schemaPreserving_pureExternalOwnership
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction target hosts) (externals : ExternalImpl)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (SchemaPreservingDirectSupported context) directLetAllocationCost
      (ConcreteReuseCapacityPureExternalOwnershipFrame sourceFunction externals) := by
  have pure :
      ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
        sourceFunction labels target.wasmModule hosts.env
        (SchemaPreservingDirectSupported context) directLetAllocationCost
        (ConcreteReuseCapacityPureExternalFrame sourceFunction externals) := by
    change ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (SchemaPreservingDirectSupported context) directLetAllocationCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals witness =>
        ConcreteReuseCapacityFrame sourceFunction facts remainingBytes
            sourceRuntime sourceEnv targetStore targetLocals witness ∧
          (targetStore.host.externals.IntegerResultRefines externals ∧
            FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
                targetStore.host.externals externals ∧
              FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
                targetStore.host.externals externals))
    exact ReuseCapacityDirectLetRuntimeRefinesWithExtension.preservingExternalInvariant
        (ExternalInvariant := fun concrete =>
          concrete.IntegerResultRefines externals ∧
            FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines concrete externals ∧
              FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines concrete externals)
        spec.reuseCapacityDirectLetRuntimeRefinesWithExtension_schemaPreserving
  change ReuseCapacityDirectLetRuntimeRefinesWithExtension context sourceModule
    sourceFunction labels target.wasmModule hosts.env
    (SchemaPreservingDirectSupported context) directLetAllocationCost
    (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals witness =>
      ConcreteReuseCapacityPureExternalFrame sourceFunction externals facts
          remainingBytes sourceRuntime sourceEnv targetStore targetLocals witness ∧
        targetStore.host.closureDescriptors = witness.closureDescriptors)
  exact
    ReuseCapacityDirectLetRuntimeRefinesWithExtension.preservingClosureDescriptorAgreement
      pure

/-- Source admission predicate used when a facts-indexed fragment contains no
lazy zero-argument result bindings. -/
def NoReuseCapacityLazySupported
    (_path : LazyCachePath)
    (_sourceRuntime : RuntimeState) (_sourceEnv : Env)
    (_decl : LCNF.LetDecl .impure) (_continuation : LCNF.Code .impure)
    (_nextRuntime : RuntimeState) (_sourceValue : Value)
    (_stepCost : Nat) : Prop :=
  False

/--
Facts-indexed finite source evaluation for mixed direct declarations, external
call and lazy-cache result bindings, selected case branches, and successful
no-result effects.

All result-producing forms carry the authoritative validator transfer.
Cases and effects retain the current fact map. The relation contains only
source admission and executable source steps; production target code is
recovered by the structural compiler theorem.
-/
inductive ReuseCapacityBudgetedCodeEvaluates
    (context : Fir.Wasm.Context)
    (externals : ExternalImpl)
    (DirectSupported :
      ReuseCapacityFacts → LCNF.LetDecl .impure → Prop)
    (ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop)
    (CallSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop)
    (LazySupported :
      LazyCachePath → RuntimeState → Env → LCNF.LetDecl .impure →
        LCNF.Code .impure → RuntimeState → Value → Nat → Prop)
    (CaseSupported :
      RuntimeState → Env → LCNF.Cases .impure → LCNF.Code .impure → Prop)
    (EffectSupported : EffectSupportedPredicate)
    (letCost : LCNF.LetDecl .impure → Nat) :
    ReuseCapacityFacts → RuntimeState → Env → LCNF.Code .impure →
      ReuseCapacityFacts → RuntimeState → Env → Value → Nat → Prop where
  | ret
      (sourceLookup : lookup sourceEnv result = some sourceValue) :
      ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CallSupported LazySupported CaseSupported
        EffectSupported letCost facts sourceRuntime sourceEnv (.return result)
        facts sourceRuntime sourceEnv sourceValue 0
  | letValue
      (supported : DirectSupported facts decl)
      (sourceStep :
        SourceLetResult context sourceRuntime sourceEnv decl nextRuntime
          sourceValue)
      (transfer :
        reuseCapacityLetFacts? facts decl = some nextFacts)
      (continued :
        ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CallSupported LazySupported CaseSupported
          EffectSupported letCost nextFacts nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation resultFacts
          resultRuntime resultEnv resultValue continuationCost) :
      ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CallSupported LazySupported CaseSupported
        EffectSupported letCost facts sourceRuntime sourceEnv
        (.let decl continuation) resultFacts resultRuntime resultEnv resultValue
        (letCost decl + continuationCost)
  | externalLet
      (supported :
        ExternalSupported sourceRuntime sourceEnv decl continuation nextRuntime
          sourceValue stepCost)
      (sourceStep :
        SourceExternalLetResult context externals sourceRuntime sourceEnv decl
          continuation nextRuntime sourceValue)
      (transfer :
        reuseCapacityLetFacts? facts decl = some nextFacts)
      (continued :
        ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CallSupported LazySupported CaseSupported
          EffectSupported letCost nextFacts nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation resultFacts
          resultRuntime resultEnv resultValue continuationCost) :
      ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CallSupported LazySupported CaseSupported
        EffectSupported letCost facts sourceRuntime sourceEnv
        (.let decl continuation) resultFacts resultRuntime resultEnv resultValue
        (stepCost + continuationCost)
  | callLet
      (supported :
        CallSupported sourceRuntime sourceEnv decl continuation nextRuntime
          sourceValue stepCost)
      (sourceStep :
        SourceCallLetResult context externals sourceRuntime sourceEnv decl
          continuation nextRuntime sourceValue)
      (transfer :
        reuseCapacityLetFacts? facts decl = some nextFacts)
      (continued :
        ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CallSupported LazySupported CaseSupported
          EffectSupported letCost nextFacts nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation resultFacts
          resultRuntime resultEnv resultValue continuationCost) :
      ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CallSupported LazySupported CaseSupported
        EffectSupported letCost facts sourceRuntime sourceEnv
        (.let decl continuation) resultFacts resultRuntime resultEnv resultValue
        (stepCost + continuationCost)
  | lazyLet
      (path : LazyCachePath)
      (supported :
        LazySupported path sourceRuntime sourceEnv decl continuation nextRuntime
          sourceValue stepCost)
      (sourceStep :
        SourceLazyLetResult path context externals sourceRuntime sourceEnv decl
          continuation nextRuntime sourceValue)
      (transfer :
        reuseCapacityLetFacts? facts decl = some nextFacts)
      (continued :
        ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CallSupported LazySupported CaseSupported
          EffectSupported letCost nextFacts nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation resultFacts
          resultRuntime resultEnv resultValue continuationCost) :
      ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CallSupported LazySupported CaseSupported
        EffectSupported letCost facts sourceRuntime sourceEnv
        (.let decl continuation) resultFacts resultRuntime resultEnv resultValue
        (stepCost + continuationCost)
  | caseOf
      (supported : CaseSupported sourceRuntime sourceEnv cases selected)
      (sourceStep :
        SourceCaseResult sourceRuntime sourceEnv cases selected)
      (continued :
        ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CallSupported LazySupported CaseSupported
          EffectSupported letCost facts sourceRuntime sourceEnv selected
          resultFacts resultRuntime resultEnv resultValue requiredBytes) :
      ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CallSupported LazySupported CaseSupported
        EffectSupported letCost facts sourceRuntime sourceEnv (.cases cases)
        resultFacts resultRuntime resultEnv resultValue requiredBytes
  | effect
      {code : LCNF.Code .impure}
      (supported :
        EffectSupported sourceRuntime sourceEnv code continuation nextRuntime)
      (sourceStep :
        SourceEffectResult context sourceRuntime nextRuntime sourceEnv code
          continuation)
      (continued :
        ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
          ExternalSupported CallSupported LazySupported CaseSupported
          EffectSupported letCost facts nextRuntime sourceEnv continuation
          resultFacts resultRuntime resultEnv resultValue requiredBytes) :
      ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CallSupported LazySupported CaseSupported
        EffectSupported letCost facts sourceRuntime sourceEnv code resultFacts
        resultRuntime resultEnv resultValue requiredBytes

/--
The mixed facts-indexed relation retains the exact terminal source runtime.

This is stronger than the observation-facing interpreter theorem: globals,
the allocation frontier, and the rest of the runtime state remain available
to hereditary declaration and cache-publication proofs.
-/
theorem ReuseCapacityBudgetedCodeEvaluates.sourceResult
    {context : Fir.Wasm.Context}
    {externals : ExternalImpl}
    {DirectSupported :
      ReuseCapacityFacts → LCNF.LetDecl .impure → Prop}
    {ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {CallSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {LazySupported :
      LazyCachePath → RuntimeState → Env → LCNF.LetDecl .impure →
        LCNF.Code .impure → RuntimeState → Value → Nat → Prop}
    {CaseSupported :
      RuntimeState → Env → LCNF.Cases .impure → LCNF.Code .impure → Prop}
    {EffectSupported : EffectSupportedPredicate}
    {letCost : LCNF.LetDecl .impure → Nat}
    {facts resultFacts : ReuseCapacityFacts}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv resultEnv : Env}
    {sourceCode : LCNF.Code .impure}
    {resultValue : Value} {requiredBytes : Nat}
    (evaluation :
      ReuseCapacityBudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CallSupported LazySupported CaseSupported
        EffectSupported letCost facts sourceRuntime sourceEnv sourceCode
        resultFacts resultRuntime resultEnv resultValue requiredBytes) :
    SourceCodeResult context externals sourceRuntime sourceEnv sourceCode
      resultRuntime resultValue := by
  induction evaluation with
  | ret sourceLookup =>
      exact (CodeEvaluates.ret sourceLookup).sourceResult externals
  | @letValue facts decl letRuntime letEnv nextRuntime sourceValue nextFacts
      continuation resultFacts resultRuntime resultEnv resultValue cost
      supported sourceStep transfer continued ih =>
      apply SourceCodeResult.ofSteps
        (.step (by
          have evaluated :
              evalLetValue
                  (sourceCodeState context letRuntime letEnv
                    (.let decl continuation)) decl =
                .ok (nextRuntime, .value sourceValue) := by
            unfold SourceLetResult at sourceStep
            cases decl.value <;> exact sourceStep
          unfold sourceCodeState at evaluated
          simp [executeStep, coreStep, sourceCodeState, evaluated])
          (.refl _))
        ih
  | externalLet _ sourceStep _ _ ih =>
      apply SourceCodeResult.ofSteps (prefixCount := 3) ?_ ih
      simpa [SourceExternalLetResult, sourceCodeState] using sourceStep
  | callLet _ sourceStep _ _ ih =>
      obtain ⟨count, callSteps⟩ := sourceStep
      apply SourceCodeResult.ofSteps (prefixCount := count) ?_ ih
      simpa [sourceCodeState] using callSteps
  | lazyLet _ _ sourceStep _ _ ih =>
      obtain ⟨count, lazySteps⟩ := sourceStep.execSteps
      apply SourceCodeResult.ofSteps (prefixCount := count) ?_ ih
      simpa [sourceCodeState] using lazySteps
  | caseOf _ sourceStep _ ih =>
      apply SourceCodeResult.ofSteps
        (.step (by
          rcases sourceStep with ⟨discrValue, tag, found, tagged, chosen⟩
          simp [executeStep, coreStep, sourceCodeState, found, tagged, chosen])
          (.refl _))
        ih
  | effect _ sourceStep _ ih =>
      apply SourceCodeResult.ofSteps
        (.step (by simpa [sourceCodeState] using sourceStep externals)
          (.refl _))
        ih

/--
Entry-to-current transports needed to turn a structural code proof into a
hereditary declaration theorem.

The fields are consequences of generated execution, not target-execution
certificates. Keeping them together makes the exact induction invariant
explicit: old values remain represented, old owned headers keep their
capacity, ordinary source cells remain ordinary, and immutable implementation
tables do not change. It also records that every closure allocation descriptor
still visible at the current point was already present at declaration entry.
-/
structure ReuseCapacityCodeEntryTransports
    (entryRuntime currentRuntime : RuntimeState)
    (entryStore currentStore : Wasm.Store Host)
    (entryWitness currentWitness : RefinementWitness) : Prop
    extends ClosureTablesTransport entryStore currentStore entryWitness
      currentWitness where
  witness : WitnessTransport entryWitness currentWitness
  closureAllocationsPersistent :
    ClosureAllocationsPersistent entryWitness currentWitness
  capacity :
    HeaderCapacityTransport entryStore.host.runtime.heap
      currentStore.host.runtime.heap entryWitness
  ordinary : OrdinaryPersistenceTransport entryRuntime currentRuntime
  externals :
    currentStore.host.externals = entryStore.host.externals

/-- Every execution entry satisfies its transport invariant reflexively. -/
theorem ReuseCapacityCodeEntryTransports.refl
    (runtime : RuntimeState)
    (store : Wasm.Store Host)
    (witness : RefinementWitness) :
    ReuseCapacityCodeEntryTransports runtime runtime store store witness
      witness := {
  toClosureTablesTransport := ClosureTablesTransport.refl store witness
  witness := WitnessTransport.refl witness
  closureAllocationsPersistent := ClosureAllocationsPersistent.refl witness
  capacity := HeaderCapacityTransport.refl store.host.runtime.heap witness
  ordinary := OrdinaryPersistenceTransport.refl runtime
  externals := rfl }

/--
Extend entry-relative transports across one proved runtime step.

Operation-family theorems already construct the six current-to-successor
facts separately. This lemma is their common composition rule and is the only
transport algebra required by the structural induction.
-/
theorem ReuseCapacityCodeEntryTransports.step
    {entryRuntime currentRuntime nextRuntime : RuntimeState}
    {entryStore currentStore nextStore : Wasm.Store Host}
    {entryWitness currentWitness nextWitness : RefinementWitness}
    (entry :
      ReuseCapacityCodeEntryTransports entryRuntime currentRuntime entryStore
        currentStore entryWitness currentWitness)
    (witness : WitnessTransport currentWitness nextWitness)
    (closureAllocationsPersistent :
      ClosureAllocationsPersistent currentWitness nextWitness)
    (capacity :
      HeaderCapacityTransport currentStore.host.runtime.heap
        nextStore.host.runtime.heap currentWitness)
    (ordinary : OrdinaryPersistenceTransport currentRuntime nextRuntime)
    (externals :
      nextStore.host.externals = currentStore.host.externals)
    (closureTables :
      ClosureTablesTransport currentStore nextStore currentWitness
        nextWitness) :
    ReuseCapacityCodeEntryTransports entryRuntime nextRuntime entryStore
      nextStore entryWitness nextWitness := {
  toClosureTablesTransport := {
    hostDispatchPreserved :=
      closureTables.hostDispatchPreserved.trans
        entry.hostDispatchPreserved
    witnessDispatchPreserved :=
      closureTables.witnessDispatchPreserved.trans
        entry.witnessDispatchPreserved
    hostDescriptorsPreserved :=
      closureTables.hostDescriptorsPreserved.trans
        entry.hostDescriptorsPreserved
    witnessDescriptorsPreserved :=
      closureTables.witnessDescriptorsPreserved.trans
        entry.witnessDescriptorsPreserved }
  witness := WitnessTransport.trans entry.witness witness
  closureAllocationsPersistent :=
    ClosureAllocationsPersistent.trans entry.closureAllocationsPersistent
      closureAllocationsPersistent
  capacity :=
    HeaderCapacityTransport.transAcross entry.capacity entry.witness capacity
  ordinary := OrdinaryPersistenceTransport.trans entry.ordinary ordinary
  externals := externals.trans entry.externals }

/--
Any facts-indexed structural frame can be strengthened with transports from
one fixed execution entry. Runtime laws over this frame must prove their
current-to-successor facts once; `ReuseCapacityCodeEntryTransports.step`
threads the accumulated result.
-/
def ReuseCapacityEntryRelativeFrame
    (Frame :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop)
    (entryRuntime : RuntimeState)
    (entryStore : Wasm.Store Host)
    (entryWitness : RefinementWitness)
    (facts : ReuseCapacityFacts)
    (remainingBytes : Nat)
    (currentRuntime : RuntimeState)
    (currentEnv : Env)
    (currentStore : Wasm.Store Host)
    (currentLocals : Wasm.Locals)
    (currentWitness : RefinementWitness) : Prop :=
  Frame facts remainingBytes currentRuntime currentEnv currentStore
      currentLocals currentWitness ∧
    ReuseCapacityCodeEntryTransports entryRuntime currentRuntime entryStore
      currentStore entryWitness currentWitness

/--
Uniform facts-indexed external-result runtime law.

The source admission determines the response-dependent step cost. The
production compiler/adapter outputs and destination local are universally
quantified, while the implementation proves the validator-selected successor
fact map and re-establishes the complete indexed frame after binding the
response.
-/
def ReuseCapacityExternalLetRuntimeRefinesWithCost
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (externals : ExternalImpl)
    (ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop)
    (Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop) : Prop :=
  ∀ {facts : ReuseCapacityFacts}
      {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {continuation : LCNF.Code .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex remainingBytes stepCost : Nat}
      {witness : RefinementWitness},
    ExternalSupported sourceRuntime sourceEnv decl continuation nextRuntime
        sourceValue stepCost →
      stepCost ≤ remainingBytes →
      Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
        targetLocals witness →
      SourceExternalLetResult context externals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness nextFacts,
        ExternalLetStepSimulates context sourceFunction module hostEnv externals
          decl continuation targetValue sourceRuntime nextRuntime sourceEnv
          sourceValue targetStore nextStore targetLocals nextLocals resultIndex
          witness nextWitness ∧
        nextStore.host.externals = targetStore.host.externals ∧
          nextStore.host.closureDescriptors =
              targetStore.host.closureDescriptors ∧
            nextWitness.closureDescriptors = witness.closureDescriptors ∧
              reuseCapacityLetFacts? facts decl = some nextFacts ∧
                Invariant nextFacts (remainingBytes - stepCost) nextRuntime
                  (bind sourceEnv decl.fvarId sourceValue) nextStore nextLocals
                  nextWitness

/--
Uniform facts-indexed interprocedural-call runtime law.

The source-facing admission chooses a successful call and its allocation
cost. The implementation law must recover the actual production call or
closure-dispatch prefix, execute it, establish the validator-selected
successor fact map, preserve immutable host tables, and re-establish the
threaded resource invariant at the residual budget. This is a callee-family
contract, not a per-call execution certificate.
-/
def ReuseCapacityCallLetRuntimeRefinesWithCost
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (externals : ExternalImpl)
    (CallSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop)
    (Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop) : Prop :=
  ∀ {facts : ReuseCapacityFacts}
      {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {continuation : LCNF.Code .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex remainingBytes stepCost : Nat}
      {witness : RefinementWitness},
    CallSupported sourceRuntime sourceEnv decl continuation nextRuntime
        sourceValue stepCost →
      stepCost ≤ remainingBytes →
      Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
        targetLocals witness →
      SourceCallLetResult context externals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness nextFacts,
        CallLetStepSimulates context sourceFunction module hostEnv externals
          decl continuation targetValue sourceRuntime nextRuntime sourceEnv
          sourceValue targetStore nextStore targetLocals nextLocals resultIndex
          witness nextWitness ∧
        nextStore.host.externals = targetStore.host.externals ∧
          nextStore.host.closureDescriptors =
              targetStore.host.closureDescriptors ∧
            nextWitness.closureDescriptors = witness.closureDescriptors ∧
              reuseCapacityLetFacts? facts decl = some nextFacts ∧
                Invariant nextFacts (remainingBytes - stepCost) nextRuntime
                  (bind sourceEnv decl.fvarId sourceValue) nextStore nextLocals
                  nextWitness

/--
Uniform facts-indexed lazy-cache runtime law.

The source-facing admission records the cache path and its path-dependent
allocation cost. The implementation must recover the production
globals/conditional prefix, execute either the hit or miss path, preserve the
immutable runtime tables, establish the validator-selected successor fact
map, and rebuild the resource invariant at the residual budget. The law is
uniform over a lazy-declaration family; it does not expose a target execution
certificate in source evaluation.
-/
def ReuseCapacityLazyLetRuntimeRefinesWithCost
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (labels : LabelContext)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (externals : ExternalImpl)
    (LazySupported :
      LazyCachePath → RuntimeState → Env → LCNF.LetDecl .impure →
        LCNF.Code .impure → RuntimeState → Value → Nat → Prop)
    (Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop) : Prop :=
  ∀ {path : LazyCachePath}
      {facts : ReuseCapacityFacts}
      {sourceRuntime nextRuntime : RuntimeState}
      {sourceEnv : Env}
      {decl : LCNF.LetDecl .impure}
      {continuation : LCNF.Code .impure}
      {sourceValue : Value}
      {valueCode : List Fir.Wasm.Instruction}
      {targetValue : Wasm.Program}
      {targetStore : Wasm.Store Host}
      {targetLocals : Wasm.Locals}
      {resultIndex remainingBytes stepCost : Nat}
      {witness : RefinementWitness},
    LazySupported path sourceRuntime sourceEnv decl continuation nextRuntime
        sourceValue stepCost →
      stepCost ≤ remainingBytes →
      Invariant facts remainingBytes sourceRuntime sourceEnv targetStore
        targetLocals witness →
      SourceLazyLetResult path context externals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue →
      Fir.Wasm.compileLetValue context decl = .ok valueCode →
      instructions sourceModule sourceFunction labels valueCode =
        .ok targetValue →
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex →
      ∃ nextStore nextLocals nextWitness nextFacts,
        LazyLetStepSimulates path context sourceFunction module hostEnv
            externals decl continuation targetValue sourceRuntime nextRuntime
            sourceEnv sourceValue targetStore nextStore targetLocals nextLocals
            resultIndex witness nextWitness ∧
          nextStore.host.externals = targetStore.host.externals ∧
            nextStore.host.closureDescriptors =
                targetStore.host.closureDescriptors ∧
              nextWitness.closureDescriptors = witness.closureDescriptors ∧
                reuseCapacityLetFacts? facts decl = some nextFacts ∧
                  Invariant nextFacts (remainingBytes - stepCost) nextRuntime
                    (bind sourceEnv decl.fvarId sourceValue) nextStore
                    nextLocals nextWitness

/-- The empty lazy-declaration family satisfies the cache law vacuously. -/
theorem reuseCapacityLazyLetRuntimeRefinesWithCost_noLazy
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {externals : ExternalImpl}
    {Invariant :
      ReuseCapacityFacts → Nat → RuntimeState → Env → Wasm.Store Host →
        Wasm.Locals → RefinementWitness → Prop} :
    ReuseCapacityLazyLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels module hostEnv externals
      NoReuseCapacityLazySupported Invariant := by
  intro path facts sourceRuntime nextRuntime sourceEnv decl continuation
    sourceValue valueCode targetValue targetStore targetLocals resultIndex
    remainingBytes stepCost witness supported
  exact False.elim supported

/--
First mixed facts-indexed source fragment: successful validated reuse may
interleave with cost-zero local aliases.
-/
def ReuseAliasSupported (context : Fir.Wasm.Context)
    (facts : ReuseCapacityFacts) (decl : LCNF.LetDecl .impure) : Prop :=
  ReuseSupported context facts decl ∨ LocalAliasSupported context decl

/-- Reuse and local aliases share one facts-indexed production runtime law. -/
theorem ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseAlias
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseAliasSupported context) directLetAllocationCost
      (ConcreteReuseCapacityFrame sourceFunction) := by
  change
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun facts decl =>
        ReuseSupported context facts decl ∨ LocalAliasSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction)
  exact ReuseCapacityDirectLetRuntimeRefinesWithCost.or
    (Left := ReuseSupported context)
    (Right := fun _ decl => LocalAliasSupported context decl)
    spec.reuseCapacityDirectLetRuntimeRefinesWithCost
    spec.reuseCapacityDirectLetRuntimeRefinesWithCost_localAlias

/--
Facts-indexed reuse plus the complete currently proved heap-preserving direct
family.
-/
def ReuseReadOnlySupported (context : Fir.Wasm.Context)
    (facts : ReuseCapacityFacts) (decl : LCNF.LetDecl .impure) : Prop :=
  (ReuseAliasSupported context facts decl ∨
    (ImmediateLiteralSupported context decl ∨
      (USizeProjectionSupported context decl ∨
        (ObjectProjectionSupported context decl ∨
          ScalarProjectionSupported context decl)))) ∨
    (UnboxSupported context decl ∨ IsSharedSupported context decl)

/--
Reuse, aliases, immediate literals, all three successful projection families,
typed unboxing, and sharing observations share one facts-indexed production
runtime law.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseReadOnly
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseReadOnlySupported context) directLetAllocationCost
      (ConcreteReuseCapacityFrame sourceFunction) := by
  change
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
    (fun facts decl =>
      (ReuseAliasSupported context facts decl ∨
        (ImmediateLiteralSupported context decl ∨
          (USizeProjectionSupported context decl ∨
            (ObjectProjectionSupported context decl ∨
              ScalarProjectionSupported context decl)))) ∨
        (UnboxSupported context decl ∨ IsSharedSupported context decl))
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction)
  have objectScalar :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels target.wasmModule hosts.env
        (fun _ decl =>
          ObjectProjectionSupported context decl ∨
            ScalarProjectionSupported context decl)
        directLetAllocationCost
        (ConcreteReuseCapacityFrame sourceFunction) :=
    ReuseCapacityDirectLetRuntimeRefinesWithCost.or
      (Left := fun _ decl => ObjectProjectionSupported context decl)
      (Right := fun _ decl => ScalarProjectionSupported context decl)
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_objectProjection
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_scalarProjection
  have projections :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels target.wasmModule hosts.env
        (fun _ decl =>
          USizeProjectionSupported context decl ∨
            (ObjectProjectionSupported context decl ∨
              ScalarProjectionSupported context decl))
        directLetAllocationCost
        (ConcreteReuseCapacityFrame sourceFunction) :=
    ReuseCapacityDirectLetRuntimeRefinesWithCost.or
      (Left := fun _ decl => USizeProjectionSupported context decl)
      (Right := fun _ decl =>
        ObjectProjectionSupported context decl ∨
          ScalarProjectionSupported context decl)
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_usizeProjection
      objectScalar
  have immediateAndProjections :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels target.wasmModule hosts.env
        (fun _ decl =>
          ImmediateLiteralSupported context decl ∨
            (USizeProjectionSupported context decl ∨
              (ObjectProjectionSupported context decl ∨
                ScalarProjectionSupported context decl)))
        directLetAllocationCost
        (ConcreteReuseCapacityFrame sourceFunction) :=
    ReuseCapacityDirectLetRuntimeRefinesWithCost.or
      (Left := fun _ decl => ImmediateLiteralSupported context decl)
      (Right := fun _ decl =>
        USizeProjectionSupported context decl ∨
          (ObjectProjectionSupported context decl ∨
            ScalarProjectionSupported context decl))
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_immediateLiteral
      projections
  have reuseAndReaders :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels target.wasmModule hosts.env
        (fun facts decl =>
          ReuseAliasSupported context facts decl ∨
            (ImmediateLiteralSupported context decl ∨
              (USizeProjectionSupported context decl ∨
                (ObjectProjectionSupported context decl ∨
                  ScalarProjectionSupported context decl))))
        directLetAllocationCost
        (ConcreteReuseCapacityFrame sourceFunction) :=
    ReuseCapacityDirectLetRuntimeRefinesWithCost.or
      (Left := ReuseAliasSupported context)
      (Right := fun _ decl =>
        ImmediateLiteralSupported context decl ∨
          (USizeProjectionSupported context decl ∨
            (ObjectProjectionSupported context decl ∨
              ScalarProjectionSupported context decl)))
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseAlias
      immediateAndProjections
  have unboxAndShared :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels target.wasmModule hosts.env
        (fun _ decl =>
          UnboxSupported context decl ∨ IsSharedSupported context decl)
        directLetAllocationCost
        (ConcreteReuseCapacityFrame sourceFunction) :=
    ReuseCapacityDirectLetRuntimeRefinesWithCost.or
      (Left := fun _ decl => UnboxSupported context decl)
      (Right := fun _ decl => IsSharedSupported context decl)
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_unbox
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_isShared
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  cases supported with
  | inl reuseOrReader =>
      exact reuseAndReaders reuseOrReader stepFits invariant sourceStep
        valueCompiled valueAdapted resultFound
  | inr unboxOrShared =>
      exact unboxAndShared unboxOrShared stepFits invariant sourceStep
        valueCompiled valueAdapted resultFound

/--
Facts-indexed reuse plus heap-preserving direct operations and nonempty
constructor allocation.
-/
def ReuseReadOnlyConstructorSupported (context : Fir.Wasm.Context)
    (facts : ReuseCapacityFacts) (decl : LCNF.LetDecl .impure) : Prop :=
  ReuseReadOnlySupported context facts decl ∨
    NonemptyConstructorSupported context decl

/-- The first allocating mixed facts-indexed production runtime law. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseReadOnlyConstructor
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseReadOnlyConstructorSupported context) directLetAllocationCost
      (ConcreteReuseCapacityFrame sourceFunction) := by
  change
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun facts decl =>
        ReuseReadOnlySupported context facts decl ∨
          NonemptyConstructorSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction)
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  cases supported with
  | inl readOnlyOrReuse =>
      exact spec.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseReadOnly
        readOnlyOrReuse stepFits invariant sourceStep valueCompiled valueAdapted
        resultFound
  | inr constructor =>
      exact
        spec.reuseCapacityDirectLetRuntimeRefinesWithCost_nonemptyConstructor
          constructor stepFits invariant sourceStep valueCompiled valueAdapted
          resultFound

/--
Facts-indexed reuse plus the complete heap-preserving direct family, nonempty
constructors, and integer boxing.
-/
def ReuseConstructorBoxSupported (context : Fir.Wasm.Context)
    (facts : ReuseCapacityFacts) (decl : LCNF.LetDecl .impure) : Prop :=
  ReuseReadOnlyConstructorSupported context facts decl ∨
    BoxSupported context decl

/-- Compose integer boxing with the current allocating facts-indexed family. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseConstructorBox
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseConstructorBoxSupported context) directLetAllocationCost
      (ConcreteReuseCapacityFrame sourceFunction) := by
  change
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun facts decl =>
        ReuseReadOnlyConstructorSupported context facts decl ∨
          BoxSupported context decl)
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction)
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  cases supported with
  | inl reuseReadOnlyConstructor =>
      exact
        spec.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseReadOnlyConstructor
          reuseReadOnlyConstructor stepFits invariant sourceStep valueCompiled
          valueAdapted resultFound
  | inr box =>
      exact spec.reuseCapacityDirectLetRuntimeRefinesWithCost_box box stepFits
        invariant sourceStep valueCompiled valueAdapted resultFound

/--
The complete current budgeted direct fragment, strengthened with
facts-indexed successful reuse.
-/
def ReuseBudgetedDirectSupported (context : Fir.Wasm.Context)
    (facts : ReuseCapacityFacts) (decl : LCNF.LetDecl .impure) : Prop :=
  ReuseConstructorBoxSupported context facts decl ∨
    (NaturalLiteralSupported context decl ∨
      StringLiteralSupported context decl)

/-- Every schema-changing direct declaration is admitted by the complete
production direct family. -/
theorem SchemaChangingDirectSupported.toReuseBudgetedDirectSupported
    {context : Fir.Wasm.Context} {facts : ReuseCapacityFacts}
    {decl : LCNF.LetDecl .impure}
    (supported : SchemaChangingDirectSupported context facts decl) :
    ReuseBudgetedDirectSupported context facts decl := by
  cases supported with
  | inl reuse =>
      exact .inl (.inl (.inl (.inl (.inl (.inl reuse)))))
  | inr constructor =>
      exact .inl (.inl (.inr constructor))

theorem SchemaPreservingDirectSupported.toReuseBudgetedDirectSupported
    {context : Fir.Wasm.Context} {facts : ReuseCapacityFacts}
    {decl : LCNF.LetDecl .impure}
    (supported : SchemaPreservingDirectSupported context facts decl) :
    ReuseBudgetedDirectSupported context facts decl := by
  simp [SchemaPreservingDirectSupported, ReuseBudgetedDirectSupported,
    ReuseConstructorBoxSupported, ReuseReadOnlyConstructorSupported,
    ReuseReadOnlySupported, ReuseAliasSupported] at supported ⊢
  aesop

/-- Every admitted production direct operation is either one of the two
schema-changing constructor/reuse operations or belongs to the monotone
witness, schema-preserving family. -/
theorem ReuseBudgetedDirectSupported.schema_cases
    {context : Fir.Wasm.Context} {facts : ReuseCapacityFacts}
    {decl : LCNF.LetDecl .impure}
    (supported : ReuseBudgetedDirectSupported context facts decl) :
    SchemaChangingDirectSupported context facts decl ∨
      SchemaPreservingDirectSupported context facts decl := by
  simp [ReuseBudgetedDirectSupported, ReuseConstructorBoxSupported,
    ReuseReadOnlyConstructorSupported, ReuseReadOnlySupported,
    ReuseAliasSupported, SchemaChangingDirectSupported,
    SchemaPreservingDirectSupported] at supported ⊢
  aesop

/-- A member of the monotone direct family cannot carry a constructor/reuse
schema shape, independently of the surrounding runtime, environment, or
compiler context. -/
theorem SchemaPreservingDirectSupported.noDirectLetShape
    {context : Fir.Wasm.Context} {facts : ReuseCapacityFacts}
    {decl : LCNF.LetDecl .impure}
    (supported : SchemaPreservingDirectSupported context facts decl)
    {otherContext : Fir.Wasm.Context} {sourceRuntime : RuntimeState}
    {sourceEnv : Env} {schema nextSchema : ConstructorSchema} :
    ¬ ConstructorSchema.DirectLetShape otherContext sourceRuntime sourceEnv
      decl schema nextSchema := by
  intro shape
  rcases supported with supported | supported
  · cases supported
    cases shape <;> simp_all
  · rcases supported with supported | supported
    · cases supported
      cases shape <;> simp_all
    · rcases supported with supported | supported
      · cases supported
        cases shape <;> simp_all
      · rcases supported with supported | supported
        · cases supported
          cases shape <;> simp_all
        · rcases supported with supported | supported
          · cases supported
            cases shape <;> simp_all
          · rcases supported with supported | supported
            · cases supported
              cases shape <;> simp_all
            · rcases supported with supported | supported
              · cases supported
                cases shape <;> simp_all
              · rcases supported with supported | supported
                · cases supported
                  cases shape <;> simp_all
                · rcases supported with supported | supported
                  · cases supported
                    cases shape <;> simp_all
                  · cases supported
                    cases shape <;> simp_all

/--
All current direct compiler operations share the facts-indexed reuse frame.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseBudgetedDirect
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseBudgetedDirectSupported context) directLetAllocationCost
      (ConcreteReuseCapacityFrame sourceFunction) := by
  change
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (fun facts decl =>
        ReuseConstructorBoxSupported context facts decl ∨
          (NaturalLiteralSupported context decl ∨
            StringLiteralSupported context decl))
      directLetAllocationCost (ConcreteReuseCapacityFrame sourceFunction)
  have literals :
      ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
        sourceFunction labels target.wasmModule hosts.env
        (fun _ decl =>
          NaturalLiteralSupported context decl ∨
            StringLiteralSupported context decl)
        directLetAllocationCost
        (ConcreteReuseCapacityFrame sourceFunction) :=
    ReuseCapacityDirectLetRuntimeRefinesWithCost.or
      (Left := fun _ decl => NaturalLiteralSupported context decl)
      (Right := fun _ decl => StringLiteralSupported context decl)
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_naturalLiteral
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_stringLiteral
  intro facts sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported stepFits invariant sourceStep valueCompiled valueAdapted
    resultFound
  cases supported with
  | inl prior =>
      exact
        spec.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseConstructorBox
          prior stepFits invariant sourceStep valueCompiled valueAdapted
          resultFound
  | inr literal =>
      exact literals literal stepFits invariant sourceStep valueCompiled
        valueAdapted resultFound

/-- The complete facts-indexed direct family preserves all installed pure
external implementation laws alongside the authoritative reuse frame. -/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseBudgetedDirect_pureExternal
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    (externals : ExternalImpl)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseBudgetedDirectSupported context) directLetAllocationCost
      (ConcreteReuseCapacityPureExternalFrame sourceFunction externals) := by
  change
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseBudgetedDirectSupported context) directLetAllocationCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        ConcreteReuseCapacityFrame sourceFunction facts remainingBytes
            sourceRuntime sourceEnv targetStore targetLocals witness ∧
          (targetStore.host.externals.IntegerResultRefines externals ∧
            FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
                targetStore.host.externals externals ∧
              FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
                targetStore.host.externals externals))
  exact
    ReuseCapacityDirectLetRuntimeRefinesWithCost.preservingExternalInvariant
      (ExternalInvariant := fun concrete =>
        concrete.IntegerResultRefines externals ∧
          FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
              concrete externals ∧
            FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
              concrete externals)
      spec.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseBudgetedDirect

/--
The complete facts-indexed direct family preserves the pure external handler
laws and closure-descriptor agreement simultaneously.
-/
theorem
    ConcreteSupportedFunction.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseBudgetedDirect_pureExternalOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    (externals : ExternalImpl)
    {labels : LabelContext} :
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseBudgetedDirectSupported context) directLetAllocationCost
      (ConcreteReuseCapacityPureExternalOwnershipFrame sourceFunction
        externals) := by
  change
    ReuseCapacityDirectLetRuntimeRefinesWithCost context sourceModule
      sourceFunction labels target.wasmModule hosts.env
      (ReuseBudgetedDirectSupported context) directLetAllocationCost
      (fun facts remainingBytes sourceRuntime sourceEnv targetStore targetLocals
          witness =>
        ConcreteReuseCapacityPureExternalFrame sourceFunction externals facts
            remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness ∧
          targetStore.host.closureDescriptors =
            witness.closureDescriptors)
  exact
    ReuseCapacityDirectLetRuntimeRefinesWithCost.preservingClosureDescriptorAgreement
      (spec.reuseCapacityDirectLetRuntimeRefinesWithCost_reuseBudgetedDirect_pureExternal
        externals)

/--
Ordinary increment also preserves the ownership-strengthened reuse frame.
The concrete step changes only heap memory and retains the same witness, so
closure-descriptor agreement is unchanged.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_ordinaryIncrement_reuseCapacityOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (OrdinaryIncrementEffectSupported context)
      (ConcreteReuseCapacityOwnershipFrame sourceFunction facts) := by
  intro sourceRuntime nextRuntime sourceEnv code continuation targetCode
    targetStore targetLocals remainingBytes witness supported _sourceStep
    stateRelated invariant adapted
  cases supported with
  | inc sourceRuntime nextRuntime sourceEnv objectId amount check continuation
      objectKind sourceObject objectCompiled objectRefines objectLookup updated
      fits =>
      obtain ⟨objectIndex, callIndex, targetRest, objectFound, kindAt,
          callFound, continuationAdapted, targetEq⟩ :=
        CodeAdapted.inc_eq supportedExport.localsAligned objectCompiled adapted
      subst targetCode
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        supportedExport.incrementCall callFound
      obtain ⟨heap, step, cursor, capacity⟩ :=
        effectStepSimulates_inc_with_capacity objectLookup updated stateRelated
          objectCompiled objectFound kindAt objectRefines callFound
          continuationAdapted imported supportedExport.hostsSatisfy inBounds
          contracted params results fits
      rcases invariant.1 with
        ⟨capacityRelated, ordinaryTokens, frameAligned, budget⟩
      have nextCapacity :
          ReuseCapacityStateRelated facts sourceFunction nextRuntime sourceEnv
            (replaceHeap targetStore heap) targetLocals witness :=
        capacityRelated.ofReplaceHeapEffectStep step capacity
      have ordinaryTransport :
          OrdinaryPersistenceTransport sourceRuntime nextRuntime :=
        incValue_ordinaryPersistenceTransport updated
      have nextOrdinary :
          ReuseTokenOrdinaryRel facts nextRuntime sourceEnv :=
        ordinaryTokens.transport ordinaryTransport
      have sourceGlobals :
          nextRuntime.globals = sourceRuntime.globals := by
        rcases incValue_heapOnly updated with ⟨semanticHeap, runtimeEq⟩
        subst nextRuntime
        rfl
      have nextBudget : heap.AddressSpaceBudget remainingBytes := by
        constructor
        · simpa [cursor] using budget.cursorPositive
        · simpa [cursor] using budget.endWithinAddressSpace
      have nextAgreement :
          (replaceHeap targetStore heap).host.closureDescriptors =
            witness.closureDescriptors := by
        simpa [replaceHeap, clearFailure] using invariant.2
      exact ⟨targetRest, replaceHeap targetStore heap, witness,
        continuationAdapted, step, by simp [replaceHeap, clearFailure],
        EffectStepTransports.replaceHeap capacity ordinaryTransport
          sourceGlobals,
        ⟨⟨nextCapacity, nextOrdinary, frameAligned, by
          change heap.AddressSpaceBudget remainingBytes
          exact nextBudget⟩, nextAgreement⟩⟩

/--
Recursive ordinary decrement preserves the ownership-strengthened reuse
frame. The existing executable theorem owns descriptor-guided release and
mapped-header transport; the source fuel induction owns ordinary persistence.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_ordinaryDecrement_reuseCapacityOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (OrdinaryDecrementEffectSupported context)
      (ConcreteReuseCapacityOwnershipFrame sourceFunction facts) := by
  intro sourceRuntime nextRuntime sourceEnv code continuation targetCode
    targetStore targetLocals remainingBytes witness supported _sourceStep
    stateRelated invariant adapted
  cases supported with
  | dec sourceRuntime nextRuntime sourceEnv objectId amount check objectFields?
      continuation objectKind sourceObject objectCompiled objectRefines
      objectLookup updated =>
      obtain ⟨objectIndex, callIndex, targetRest, objectFound, kindAt,
          callFound, continuationAdapted, targetEq⟩ :=
        CodeAdapted.dec_eq supportedExport.localsAligned objectCompiled adapted
      subst targetCode
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        supportedExport.decrementCall callFound
      obtain ⟨heap, step, cursor, capacity⟩ :=
        effectStepSimulates_dec_with_capacity objectLookup updated stateRelated
          objectCompiled objectFound kindAt objectRefines invariant.2 callFound
          continuationAdapted imported supportedExport.hostsSatisfy inBounds
          contracted params results
      rcases invariant.1 with
        ⟨capacityRelated, ordinaryTokens, frameAligned, budget⟩
      have nextCapacity :
          ReuseCapacityStateRelated facts sourceFunction nextRuntime sourceEnv
            (replaceHeap targetStore heap) targetLocals witness :=
        capacityRelated.ofReplaceHeapEffectStep step capacity
      have ordinaryTransport :
          OrdinaryPersistenceTransport sourceRuntime nextRuntime :=
        decValue_ordinaryPersistenceTransport updated
      have nextOrdinary :
          ReuseTokenOrdinaryRel facts nextRuntime sourceEnv :=
        ordinaryTokens.transport ordinaryTransport
      have sourceGlobals :
          nextRuntime.globals = sourceRuntime.globals :=
        (decValue_runtimeAux updated).globals
      have nextBudget : heap.AddressSpaceBudget remainingBytes := by
        constructor
        · simpa [cursor] using budget.cursorPositive
        · simpa [cursor] using budget.endWithinAddressSpace
      have nextAgreement :
          (replaceHeap targetStore heap).host.closureDescriptors =
            witness.closureDescriptors := by
        simpa [replaceHeap, clearFailure] using invariant.2
      exact ⟨targetRest, replaceHeap targetStore heap, witness,
        continuationAdapted, step, by simp [replaceHeap, clearFailure],
        EffectStepTransports.replaceHeap capacity ordinaryTransport
          sourceGlobals,
        ⟨⟨nextCapacity, nextOrdinary, frameAligned, by
          change heap.AddressSpaceBudget remainingBytes
          exact nextBudget⟩, nextAgreement⟩⟩

/--
Successful explicit deletion preserves the ownership-strengthened reuse
frame. The erased sentinel is an identity; ordinary deletion changes only one
cell's reference count/liveness and preserves mapped capacity.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_ordinaryDelete_reuseCapacityOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (OrdinaryDeleteEffectSupported context)
      (ConcreteReuseCapacityOwnershipFrame sourceFunction facts) := by
  intro sourceRuntime nextRuntime sourceEnv code continuation targetCode
    targetStore targetLocals remainingBytes witness supported _sourceStep
    stateRelated invariant adapted
  cases supported with
  | del sourceRuntime nextRuntime sourceEnv objectId continuation objectKind
      sourceObject objectCompiled objectLookup updated =>
      obtain ⟨objectIndex, callIndex, targetRest, objectFound, kindAt,
          callFound, continuationAdapted, targetEq⟩ :=
        CodeAdapted.del_eq supportedExport.localsAligned objectCompiled adapted
      subst targetCode
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        supportedExport.deleteCall callFound
      obtain ⟨heap, step, capacity, cursor⟩ :=
        effectStepSimulates_delete_with_capacity objectLookup updated
          stateRelated objectCompiled objectFound kindAt callFound
          continuationAdapted imported supportedExport.hostsSatisfy inBounds
          contracted params results
      rcases invariant.1 with
        ⟨capacityRelated, ordinaryTokens, frameAligned, budget⟩
      have nextCapacity :
          ReuseCapacityStateRelated facts sourceFunction nextRuntime sourceEnv
            (replaceHeap targetStore heap) targetLocals witness :=
        capacityRelated.ofReplaceHeapEffectStep step capacity
      have ordinaryTransport :
          OrdinaryPersistenceTransport sourceRuntime nextRuntime :=
        deleteValue_ordinaryPersistenceTransport updated
      have nextOrdinary :
          ReuseTokenOrdinaryRel facts nextRuntime sourceEnv :=
        ordinaryTokens.transport ordinaryTransport
      have sourceGlobals :
          nextRuntime.globals = sourceRuntime.globals :=
        (deleteValue_runtimeAux updated).globals
      have nextBudget : heap.AddressSpaceBudget remainingBytes := by
        constructor
        · simpa [cursor] using budget.cursorPositive
        · simpa [cursor] using budget.endWithinAddressSpace
      have nextAgreement :
          (replaceHeap targetStore heap).host.closureDescriptors =
            witness.closureDescriptors := by
        simpa [replaceHeap, clearFailure] using invariant.2
      exact ⟨targetRest, replaceHeap targetStore heap, witness,
        continuationAdapted, step, by simp [replaceHeap, clearFailure],
        EffectStepTransports.replaceHeap capacity ordinaryTransport
          sourceGlobals,
        ⟨⟨nextCapacity, nextOrdinary, frameAligned, by
          change heap.AddressSpaceBudget remainingBytes
          exact nextBudget⟩, nextAgreement⟩⟩

/--
Constructor-tag mutation preserves the ownership-strengthened reuse frame.

The concrete header write transports mapped allocation capacity without
moving the heap frontier. The source constructor rewrite retains the target
cell's persistence bit, so every tracked ordinary reuse token remains valid.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_constructorTag_reuseCapacityOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (ConstructorTagEffectSupported context)
      (ConcreteReuseCapacityOwnershipFrame sourceFunction facts) := by
  intro sourceRuntime nextRuntime sourceEnv code continuation targetCode
    targetStore targetLocals remainingBytes witness supported _sourceStep
    stateRelated invariant adapted
  cases supported with
  | setTag sourceRuntime nextRuntime sourceEnv objectId tag continuation
      location cell semantic objectCompiled objectLookup updated found live
      objectEq tagFits =>
      obtain ⟨objectIndex, callIndex, targetRest, objectFound, kindAt,
          callFound, continuationAdapted, targetEq⟩ :=
        CodeAdapted.setTag_eq supportedExport.localsAligned objectCompiled
          adapted
      subst targetCode
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        supportedExport.setTagCall callFound
      obtain ⟨heap, step, capacity, cursor⟩ :=
        effectStepSimulates_setTag_with_capacity objectLookup updated
          stateRelated objectCompiled objectFound kindAt callFound
          continuationAdapted imported supportedExport.hostsSatisfy inBounds
          contracted params results found live objectEq tagFits
      have ordinaryTransport :
          OrdinaryPersistenceTransport sourceRuntime nextRuntime :=
        setTag_ordinaryPersistenceTransport updated
      have sourceGlobals :
          nextRuntime.globals = sourceRuntime.globals :=
        (setTag_runtimeAux updated).globals
      have nextInvariant :
          ConcreteReuseCapacityOwnershipFrame sourceFunction facts
            remainingBytes nextRuntime sourceEnv
            (replaceHeap targetStore heap) targetLocals witness :=
        invariant.ofReplaceHeapEffectStep step capacity
          ordinaryTransport cursor
      exact ⟨targetRest, replaceHeap targetStore heap, witness,
        continuationAdapted, step, by simp [replaceHeap, clearFailure],
        EffectStepTransports.replaceHeap capacity ordinaryTransport
          sourceGlobals,
        nextInvariant⟩

/--
FVar object-field mutation preserves the ownership-strengthened reuse frame.
The production proof derives the object and field locals, descriptor slot, and
concrete binary call; the generic constructor rewrite and effect-frame
transports retain every facts-indexed reuse obligation.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_objectFieldFVar_reuseCapacityOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (ObjectFieldFVarEffectSupported context)
      (ConcreteReuseCapacityOwnershipFrame sourceFunction facts) := by
  intro sourceRuntime nextRuntime sourceEnv code continuation targetCode
    targetStore targetLocals remainingBytes witness supported _sourceStep
    stateRelated invariant adapted
  cases supported with
  | oset sourceRuntime nextRuntime sourceEnv objectId fieldId index continuation
      location cell semantic field fieldKind objectCompiled fieldCompiled
      fieldObjectKind objectLookup fieldLookup updated found live objectEq
      indexValid fieldKindAligned =>
      obtain ⟨objectIndex, fieldIndex, callIndex, targetRest, objectFound,
          objectKindAt, fieldFound, fieldKindAt, callFound,
          continuationAdapted, targetEq⟩ :=
        CodeAdapted.objectSetFVar_eq supportedExport.localsAligned objectCompiled
          fieldCompiled adapted
      subst targetCode
      have objectSourceLookup :
          lookup sourceEnv objectId = some (.object (.heap location)) := by
        unfold lookupValue at objectLookup
        split at objectLookup
        · rename_i value foundLookup
          injection objectLookup with valueEq
          subst value
          exact foundLookup
        · contradiction
      obtain ⟨physicalObject, hObject, physicalObjectRelated⟩ :=
        stateRelated.resolve objectSourceLookup objectFound objectKindAt
      cases physicalObjectRelated with
      | word32 objectRelated =>
          have decoded :
              getConstructor sourceRuntime (.object (.heap location)) =
                .ok (location, cell, semantic) := by
            unfold getConstructor
            simp only [getLiveCell, found, live, if_true, Bind.bind,
              Except.bind]
            rw [objectEq]
            rfl
          have tobjectRelated := objectRelated.object_to_tobject
          obtain ⟨info, fieldKinds, descriptorFound⟩ :=
            ConcreteRuntimeRel.constructorDescriptor_of_getConstructor
              stateRelated.1 tobjectRelated decoded
          have fieldDescriptorKindAt :=
            fieldKindAligned tobjectRelated descriptorFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            supportedExport.objectSetCall callFound
          have fieldArgCompiled :=
            compileArg_fvar_of_getLocal fieldCompiled
          obtain ⟨heap, step, capacity, cursor⟩ :=
            effectStepSimulates_objectSet_with_capacity objectLookup fieldLookup
              updated stateRelated hObject objectRelated objectCompiled
              fieldArgCompiled objectFound fieldFound fieldKindAt fieldObjectKind
              callFound continuationAdapted imported
              supportedExport.hostsSatisfy inBounds contracted params results
              found live objectEq descriptorFound indexValid
              fieldDescriptorKindAt
          have ordinaryTransport :
              OrdinaryPersistenceTransport sourceRuntime nextRuntime :=
            modifyConstructor_ordinaryPersistenceTransport updated
          have sourceGlobals :
              nextRuntime.globals = sourceRuntime.globals :=
            (setObjectField_runtimeAux updated).globals
          have nextInvariant :
              ConcreteReuseCapacityOwnershipFrame sourceFunction facts
                remainingBytes nextRuntime sourceEnv
                (replaceHeap targetStore heap) targetLocals witness :=
            invariant.ofReplaceHeapEffectStep step capacity
              ordinaryTransport cursor
          exact ⟨targetRest, replaceHeap targetStore heap, witness,
            continuationAdapted, step, by simp [replaceHeap, clearFailure],
            EffectStepTransports.replaceHeap capacity ordinaryTransport
              sourceGlobals,
            nextInvariant⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/--
Compiler-erased object-field mutation preserves the same facts-indexed frame.
Production inversion recovers the canonical zero payload, while the source
operation remains the same constructor-payload rewrite.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_objectFieldErased_reuseCapacityOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (ObjectFieldErasedEffectSupported context)
      (ConcreteReuseCapacityOwnershipFrame sourceFunction facts) := by
  intro sourceRuntime nextRuntime sourceEnv code continuation targetCode
    targetStore targetLocals remainingBytes witness supported _sourceStep
    stateRelated invariant adapted
  cases supported with
  | oset sourceRuntime nextRuntime sourceEnv objectId index continuation
      location cell semantic objectCompiled objectLookup updated found live
      objectEq indexValid fieldKindAligned =>
      obtain ⟨objectIndex, callIndex, targetRest, objectFound, objectKindAt,
          callFound, continuationAdapted, targetEq⟩ :=
        CodeAdapted.objectSetErased_eq supportedExport.localsAligned
          objectCompiled adapted
      subst targetCode
      have objectSourceLookup :
          lookup sourceEnv objectId = some (.object (.heap location)) := by
        unfold lookupValue at objectLookup
        split at objectLookup
        · rename_i value foundLookup
          injection objectLookup with valueEq
          subst value
          exact foundLookup
        · contradiction
      obtain ⟨physicalObject, hObject, physicalObjectRelated⟩ :=
        stateRelated.resolve objectSourceLookup objectFound objectKindAt
      cases physicalObjectRelated with
      | word32 objectRelated =>
          have decoded :
              getConstructor sourceRuntime (.object (.heap location)) =
                .ok (location, cell, semantic) := by
            unfold getConstructor
            simp only [getLiveCell, found, live, if_true, Bind.bind,
              Except.bind]
            rw [objectEq]
            rfl
          have tobjectRelated := objectRelated.object_to_tobject
          obtain ⟨info, fieldKinds, descriptorFound⟩ :=
            ConcreteRuntimeRel.constructorDescriptor_of_getConstructor
              stateRelated.1 tobjectRelated decoded
          have fieldDescriptorKindAt :=
            fieldKindAligned tobjectRelated descriptorFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            supportedExport.objectSetCall callFound
          obtain ⟨heap, step, capacity, cursor⟩ :=
            effectStepSimulates_objectSet_erased_with_capacity objectLookup
              updated stateRelated hObject objectRelated objectCompiled
              objectFound callFound continuationAdapted imported
              supportedExport.hostsSatisfy inBounds contracted params results
              found live objectEq descriptorFound indexValid
              fieldDescriptorKindAt
          have ordinaryTransport :
              OrdinaryPersistenceTransport sourceRuntime nextRuntime :=
            modifyConstructor_ordinaryPersistenceTransport updated
          have sourceGlobals :
              nextRuntime.globals = sourceRuntime.globals :=
            (setObjectField_runtimeAux updated).globals
          have nextInvariant :
              ConcreteReuseCapacityOwnershipFrame sourceFunction facts
                remainingBytes nextRuntime sourceEnv
                (replaceHeap targetStore heap) targetLocals witness :=
            invariant.ofReplaceHeapEffectStep step capacity
              ordinaryTransport cursor
          exact ⟨targetRest, replaceHeap targetStore heap, witness,
            continuationAdapted, step, by simp [replaceHeap, clearFailure],
            EffectStepTransports.replaceHeap capacity ordinaryTransport
              sourceGlobals,
            nextInvariant⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated

/--
`USize` field mutation preserves the ownership-strengthened reuse frame.
Production inversion recovers both typed locals and the installed binary
setter; the checked constructor rewrite retains ordinary-token provenance and
the exact heap frontier.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_usizeField_reuseCapacityOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (USizeFieldEffectSupported context)
      (ConcreteReuseCapacityOwnershipFrame sourceFunction facts) := by
  intro sourceRuntime nextRuntime sourceEnv code continuation targetCode
    targetStore targetLocals remainingBytes witness supported _sourceStep
    stateRelated invariant adapted
  cases supported with
  | uset sourceRuntime nextRuntime sourceEnv objectId fieldId index continuation
      location cell semantic field objectCompiled fieldCompiled objectLookup
      fieldLookup updated found live objectEq slotStart slotEnd =>
      obtain ⟨objectIndex, fieldIndex, callIndex, targetRest, objectFound,
          objectKindAt, fieldFound, fieldKindAt, callFound,
          continuationAdapted, targetEq⟩ :=
        CodeAdapted.usizeSet_eq supportedExport.localsAligned objectCompiled
          fieldCompiled adapted
      subst targetCode
      obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
        supportedExport.usizeSetCall callFound
      obtain ⟨heap, step, capacity, cursor⟩ :=
        effectStepSimulates_usizeSet_with_capacity objectLookup fieldLookup
          updated stateRelated objectCompiled fieldCompiled objectFound
          fieldFound objectKindAt fieldKindAt callFound continuationAdapted
          imported supportedExport.hostsSatisfy inBounds contracted params
          results found live objectEq slotStart slotEnd
      have ordinaryTransport :
          OrdinaryPersistenceTransport sourceRuntime nextRuntime :=
        setUSizeSlot_ordinaryPersistenceTransport updated
      have sourceGlobals :
          nextRuntime.globals = sourceRuntime.globals :=
        (setUSizeSlot_runtimeAux updated).globals
      have nextInvariant :
          ConcreteReuseCapacityOwnershipFrame sourceFunction facts
            remainingBytes nextRuntime sourceEnv
            (replaceHeap targetStore heap) targetLocals witness :=
        invariant.ofReplaceHeapEffectStep step capacity
          ordinaryTransport cursor
      exact ⟨targetRest, replaceHeap targetStore heap, witness,
        continuationAdapted, step, by simp [replaceHeap, clearFailure],
        EffectStepTransports.replaceHeap capacity ordinaryTransport
          sourceGlobals,
        nextInvariant⟩

/--
Supported packed-integer field mutation preserves the
ownership-strengthened reuse frame. Descriptor/layout reasoning selects the
installed width-specific setter; the generic source and target transports
retain every reuse fact across its checked payload write.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_scalarField_reuseCapacityOwnership
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (supportedExport :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (ScalarFieldEffectSupported context)
      (ConcreteReuseCapacityOwnershipFrame sourceFunction facts) := by
  intro sourceRuntime nextRuntime sourceEnv code continuation targetCode
    targetStore targetLocals remainingBytes witness supported _sourceStep
    stateRelated invariant adapted
  cases supported with
  | sset sourceRuntime nextRuntime sourceEnv objectId fieldId slotIndex
      byteOffset type continuation location cell semantic field fieldKind
      objectCompiled fieldCompiled objectLookup fieldLookup updated found live
      objectEq layoutSafe =>
      obtain ⟨objectIndex, fieldIndex, callIndex, targetRest, objectFound,
          objectKindAt, fieldFound, fieldKindAt, callFound,
          continuationAdapted, targetEq⟩ :=
        CodeAdapted.scalarSet_eq supportedExport.localsAligned objectCompiled
          fieldCompiled adapted
      subst targetCode
      have objectSourceLookup :
          lookup sourceEnv objectId = some (.object (.heap location)) := by
        unfold lookupValue at objectLookup
        split at objectLookup
        · rename_i value foundLookup
          injection objectLookup with valueEq
          subst value
          exact foundLookup
        · contradiction
      obtain ⟨physicalObject, hObject, physicalObjectRelated⟩ :=
        stateRelated.resolve objectSourceLookup objectFound objectKindAt
      cases physicalObjectRelated with
      | word32 objectRelated =>
          have decoded :
              getConstructor sourceRuntime (.object (.heap location)) =
                .ok (location, cell, semantic) := by
            unfold getConstructor
            simp only [getLiveCell, found, live, if_true, Bind.bind,
              Except.bind]
            rw [objectEq]
            rfl
          have tobjectRelated := objectRelated.object_to_tobject
          obtain ⟨info, fieldKinds, descriptorFound⟩ :=
            ConcreteRuntimeRel.constructorDescriptor_of_getConstructor
              stateRelated.1 tobjectRelated decoded
          obtain ⟨historySafe, slotIndexEq, fieldFits⟩ :=
            layoutSafe tobjectRelated descriptorFound
          have fieldSupported : PackedScalarAbiKind fieldKind := by
            cases fieldKind <;>
              simp [PackedScalarAbiKind] at fieldFits ⊢
          cases fieldKind <;>
            simp [PackedScalarAbiKind] at fieldSupported
          all_goals
            obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
              supportedExport.scalarSetCall callFound (by trivial)
            obtain ⟨heap, step, capacity, cursor⟩ :=
              effectStepSimulates_scalarSet_with_capacity objectLookup
                fieldLookup updated stateRelated hObject objectRelated
                objectCompiled fieldCompiled objectFound fieldFound fieldKindAt
                callFound continuationAdapted imported
                supportedExport.hostsSatisfy inBounds contracted params results
                found live objectEq descriptorFound historySafe slotIndexEq
                fieldFits
            have ordinaryTransport :
                OrdinaryPersistenceTransport sourceRuntime nextRuntime :=
              setScalarField_ordinaryPersistenceTransport updated
            have sourceGlobals :
                nextRuntime.globals = sourceRuntime.globals :=
              (setScalarField_runtimeAux updated).globals
            have nextInvariant :
                ConcreteReuseCapacityOwnershipFrame sourceFunction facts
                  remainingBytes nextRuntime sourceEnv
                  (replaceHeap targetStore heap) targetLocals witness :=
              invariant.ofReplaceHeapEffectStep step capacity
                ordinaryTransport cursor
            exact ⟨targetRest, replaceHeap targetStore heap, witness,
              continuationAdapted, step, by
                simp [replaceHeap, clearFailure],
              EffectStepTransports.replaceHeap capacity ordinaryTransport
                sourceGlobals,
              nextInvariant⟩
      | word64 objectRelated => cases objectRelated
      | float32Bits objectRelated => cases objectRelated
      | float64Bits objectRelated => cases objectRelated

/--
The complete production effect family exposes one uniform representation
transport package.

This is the transport-strengthened counterpart of
`effectRuntimeRefines_reuseOwnershipTagAndAllFieldMutation`. Its proof is
pure operation-family composition: no target execution, cache slot, or
per-program certificate is supplied by a caller.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_reuseOwnershipTagAndAllFieldMutation
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (OwnershipTagAndAllFieldMutationEffectSupported context)
      (ConcreteReuseCapacityOwnershipFrame sourceFunction facts) := by
  apply EffectRuntimeRefinesWithTransports.or
  · apply EffectRuntimeRefinesWithTransports.or
    · apply EffectRuntimeRefinesWithTransports.or
      · exact effectRuntimeRefinesWithTransports_persistentOwnership
      · apply EffectRuntimeRefinesWithTransports.or
        · exact
            spec.effectRuntimeRefinesWithTransports_ordinaryIncrement_reuseCapacityOwnership
        · apply EffectRuntimeRefinesWithTransports.or
          · exact
              spec.effectRuntimeRefinesWithTransports_ordinaryDecrement_reuseCapacityOwnership
          · exact
              spec.effectRuntimeRefinesWithTransports_ordinaryDelete_reuseCapacityOwnership
    · exact
        spec.effectRuntimeRefinesWithTransports_constructorTag_reuseCapacityOwnership
  · apply EffectRuntimeRefinesWithTransports.or
    · apply EffectRuntimeRefinesWithTransports.or
      · apply EffectRuntimeRefinesWithTransports.or
        · exact
            spec.effectRuntimeRefinesWithTransports_objectFieldFVar_reuseCapacityOwnership
        · exact
            spec.effectRuntimeRefinesWithTransports_objectFieldErased_reuseCapacityOwnership
      · exact
          spec.effectRuntimeRefinesWithTransports_usizeField_reuseCapacityOwnership
    · exact
        spec.effectRuntimeRefinesWithTransports_scalarField_reuseCapacityOwnership

/--
The transport-strengthened production effect family retains all installed
pure-external handler laws in the canonical ownership frame.
-/
theorem
    ConcreteSupportedFunction.effectRuntimeRefinesWithTransports_reuseOwnershipTagAndAllFieldMutation_pureExternal
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    (externals : ExternalImpl)
    {labels : LabelContext} {facts : ReuseCapacityFacts} :
    EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
      labels target.wasmModule hosts.env
      (OwnershipTagAndAllFieldMutationEffectSupported context)
      (ConcreteReuseCapacityPureExternalOwnershipFrame sourceFunction
        externals facts) := by
  let ExternalInvariant : ConcreteExternalImpl → Prop :=
    fun concrete =>
      concrete.IntegerResultRefines externals ∧
        FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
            concrete externals ∧
          FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
            concrete externals
  have preserved :
      EffectRuntimeRefinesWithTransports context sourceModule sourceFunction
        labels target.wasmModule hosts.env
        (OwnershipTagAndAllFieldMutationEffectSupported context)
        (fun remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness =>
          ConcreteReuseCapacityOwnershipFrame sourceFunction facts
                remainingBytes sourceRuntime sourceEnv targetStore targetLocals
                witness ∧
            ExternalInvariant targetStore.host.externals) :=
    EffectRuntimeRefinesWithTransports.preservingExternalInvariant
      (Invariant := ConcreteReuseCapacityOwnershipFrame sourceFunction facts)
      (ExternalInvariant := ExternalInvariant)
      (spec.effectRuntimeRefinesWithTransports_reuseOwnershipTagAndAllFieldMutation
        (labels := labels) (facts := facts))
  apply
    EffectRuntimeRefinesWithTransports.mapInvariant
      (Old := fun remainingBytes sourceRuntime sourceEnv targetStore
          targetLocals witness =>
        ConcreteReuseCapacityOwnershipFrame sourceFunction facts remainingBytes
              sourceRuntime sourceEnv targetStore targetLocals witness ∧
          ExternalInvariant targetStore.host.externals)
      (New := ConcreteReuseCapacityPureExternalOwnershipFrame sourceFunction
        externals facts)
      preserved
  · intro remainingBytes sourceRuntime sourceEnv targetStore targetLocals
      witness invariant
    change
      (ConcreteReuseCapacityFrame sourceFunction facts remainingBytes
            sourceRuntime sourceEnv targetStore targetLocals witness ∧
          targetStore.host.closureDescriptors =
            witness.closureDescriptors) ∧
        ExternalInvariant targetStore.host.externals
    exact ⟨⟨invariant.1.1, invariant.2⟩, invariant.1.2⟩
  · intro remainingBytes sourceRuntime sourceEnv targetStore targetLocals
      witness invariant
    change
      (ConcreteReuseCapacityFrame sourceFunction facts remainingBytes
            sourceRuntime sourceEnv targetStore targetLocals witness ∧
          ExternalInvariant targetStore.host.externals) ∧
        targetStore.host.closureDescriptors = witness.closureDescriptors
    exact ⟨⟨invariant.1.1, invariant.2⟩, invariant.1.2⟩

/--
Current mixed allocating structural fragment: local aliases, immediate
integer/`USize` literals, representation-polymorphic natural literals,
successful object/`USize`/packed-scalar projections, integer boxing, typed
unboxing and sharing observations, UTF-8 String literals, and nonempty
constructors.
-/
def BudgetedDirectSupported (context : Fir.Wasm.Context)
    (decl : LCNF.LetDecl .impure) : Prop :=
  LocalAliasSupported context decl ∨
    ImmediateLiteralSupported context decl ∨
      NaturalLiteralSupported context decl ∨
        USizeProjectionSupported context decl ∨
          ObjectProjectionSupported context decl ∨
            ScalarProjectionSupported context decl ∨
              BoxSupported context decl ∨
                UnboxSupported context decl ∨
                  IsSharedSupported context decl ∨
                    StringLiteralSupported context decl ∨
                      NonemptyConstructorSupported context decl

/--
The cost-indexed runtime law composes natural/String/constructor allocation
with cost-zero aliases, fixed-width immediates, and successful projections.
One source-path budget is preserved across nonallocating nodes and consumed
exactly at allocating nodes.
-/
theorem ConcreteSupportedExport.directLetRuntimeRefines_budgetedDirect
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (BudgetedDirectSupported context)
      directLetAllocationCost
      (ConcreteBudgetedLocalFrame sourceFunction) := by
  change
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env
        (fun decl =>
          LocalAliasSupported context decl ∨
            (ImmediateLiteralSupported context decl ∨
              (NaturalLiteralSupported context decl ∨
                (USizeProjectionSupported context decl ∨
                  (ObjectProjectionSupported context decl ∨
                    (ScalarProjectionSupported context decl ∨
                      (BoxSupported context decl ∨
                        (UnboxSupported context decl ∨
                          (IsSharedSupported context decl ∨
                            (StringLiteralSupported context decl ∨
                              NonemptyConstructorSupported context decl))))))))))
      directLetAllocationCost (ConcreteBudgetedLocalFrame sourceFunction)
  apply DirectLetRuntimeRefinesWithCost.or
  · exact directLetRuntimeRefinesWithCost_localAlias spec.localsAligned
  · apply DirectLetRuntimeRefinesWithCost.or
    · exact spec.directLetRuntimeRefinesWithCost_immediateLiteral
    · apply DirectLetRuntimeRefinesWithCost.or
      · exact spec.directLetRuntimeRefines_naturalLiteral
      · apply DirectLetRuntimeRefinesWithCost.or
        · exact spec.directLetRuntimeRefinesWithCost_usizeProjection
        · apply DirectLetRuntimeRefinesWithCost.or
          · exact spec.directLetRuntimeRefinesWithCost_objectProjection
          · apply DirectLetRuntimeRefinesWithCost.or
            · exact spec.directLetRuntimeRefinesWithCost_scalarProjection
            · apply DirectLetRuntimeRefinesWithCost.or
              · exact spec.directLetRuntimeRefinesWithCost_box
              · apply DirectLetRuntimeRefinesWithCost.or
                · exact spec.directLetRuntimeRefinesWithCost_unbox
                · apply DirectLetRuntimeRefinesWithCost.or
                  · exact spec.directLetRuntimeRefinesWithCost_isShared
                  · apply DirectLetRuntimeRefinesWithCost.or
                    · exact spec.directLetRuntimeRefines_stringLiteral
                    · exact spec.directLetRuntimeRefines_nonemptyConstructor

/--
Integer-, natural-, and scalar-result external calls share one invariant and
compose by source admission disjunction.
-/
theorem
    ConcreteSupportedFunction.externalLetRuntimeRefinesWithCostAndTransports_pureExternal
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    (externals : ExternalImpl)
    {labels : LabelContext} :
    ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
      sourceFunction labels target.wasmModule hosts.env externals
      (PureExternalSupported context externals)
      (ConcreteBudgetedPureExternalFrame sourceFunction externals) := by
  have integerLaw :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels target.wasmModule hosts.env externals
        (PureIntegerExternalSupported context externals)
        (fun remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness =>
          ConcreteBudgetedIntegerExternalFrame sourceFunction externals
              remainingBytes sourceRuntime sourceEnv targetStore targetLocals
              witness ∧
            (FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
                targetStore.host.externals externals ∧
              FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
                targetStore.host.externals externals)) :=
    ExternalLetRuntimeRefinesWithCostAndTransports.preservingExternalInvariant
      (ExternalInvariant := fun concrete =>
        FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
            concrete externals ∧
          FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
            concrete externals)
      (spec.externalLetRuntimeRefinesWithCostAndTransports_pureInteger externals
        (labels := labels))
  have naturalLaw :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels target.wasmModule hosts.env externals
        (PureNaturalExternalSupported context externals)
        (fun remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness =>
          ConcreteBudgetedNaturalExternalFrame sourceFunction externals
              remainingBytes sourceRuntime sourceEnv targetStore targetLocals
              witness ∧
            (targetStore.host.externals.IntegerResultRefines externals ∧
              FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
                targetStore.host.externals externals)) :=
    ExternalLetRuntimeRefinesWithCostAndTransports.preservingExternalInvariant
      (ExternalInvariant := fun concrete =>
        concrete.IntegerResultRefines externals ∧
          FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines
            concrete externals)
      (spec.externalLetRuntimeRefinesWithCostAndTransports_pureNatural externals
        (labels := labels))
  have scalarLaw :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels target.wasmModule hosts.env externals
        (PureScalarExternalSupported context externals)
        (fun remainingBytes sourceRuntime sourceEnv targetStore targetLocals
            witness =>
          ConcreteBudgetedScalarExternalFrame sourceFunction externals
              remainingBytes sourceRuntime sourceEnv targetStore targetLocals
              witness ∧
            (targetStore.host.externals.IntegerResultRefines externals ∧
              FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
                targetStore.host.externals externals)) :=
    ExternalLetRuntimeRefinesWithCostAndTransports.preservingExternalInvariant
      (ExternalInvariant := fun concrete =>
        concrete.IntegerResultRefines externals ∧
          FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
            concrete externals)
      (spec.externalLetRuntimeRefinesWithCostAndTransports_pureScalar externals
        (labels := labels))
  have integerLaw' :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels target.wasmModule hosts.env externals
        (PureIntegerExternalSupported context externals)
        (ConcreteBudgetedPureExternalFrame sourceFunction externals) := by
    apply
      ExternalLetRuntimeRefinesWithCostAndTransports.mapInvariant integerLaw
    · intro _ _ _ _ _ _ invariant
      exact ⟨⟨invariant.1, invariant.2.1⟩,
        invariant.2.2.1, invariant.2.2.2⟩
    · intro _ _ _ _ _ _ invariant
      exact ⟨invariant.1.1, invariant.1.2,
        invariant.2.1, invariant.2.2⟩
  have naturalLaw' :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels target.wasmModule hosts.env externals
        (PureNaturalExternalSupported context externals)
        (ConcreteBudgetedPureExternalFrame sourceFunction externals) := by
    apply
      ExternalLetRuntimeRefinesWithCostAndTransports.mapInvariant naturalLaw
    · intro _ _ _ _ _ _ invariant
      exact ⟨⟨invariant.1, invariant.2.2.1⟩,
        invariant.2.1, invariant.2.2.2⟩
    · intro _ _ _ _ _ _ invariant
      exact ⟨invariant.1.1, invariant.2.1,
        invariant.1.2, invariant.2.2⟩
  have scalarLaw' :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels target.wasmModule hosts.env externals
        (PureScalarExternalSupported context externals)
        (ConcreteBudgetedPureExternalFrame sourceFunction externals) := by
    apply
      ExternalLetRuntimeRefinesWithCostAndTransports.mapInvariant scalarLaw
    · intro _ _ _ _ _ _ invariant
      exact ⟨⟨invariant.1, invariant.2.2.2⟩,
        invariant.2.1, invariant.2.2.1⟩
    · intro _ _ _ _ _ _ invariant
      exact ⟨invariant.1.1, invariant.2.1,
        invariant.2.2, invariant.1.2⟩
  have naturalScalarLaw :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels target.wasmModule hosts.env externals
        (fun sourceRuntime sourceEnv decl continuation nextRuntime sourceValue
            stepCost =>
          PureNaturalExternalSupported context externals sourceRuntime sourceEnv
              decl continuation nextRuntime sourceValue stepCost ∨
            PureScalarExternalSupported context externals sourceRuntime sourceEnv
              decl continuation nextRuntime sourceValue stepCost)
        (ConcreteBudgetedPureExternalFrame sourceFunction externals) :=
    ExternalLetRuntimeRefinesWithCostAndTransports.or naturalLaw' scalarLaw'
  have combinedLaw :
      ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
        sourceFunction labels target.wasmModule hosts.env externals
        (fun sourceRuntime sourceEnv decl continuation nextRuntime sourceValue
            stepCost =>
          PureIntegerExternalSupported context externals sourceRuntime sourceEnv
              decl continuation nextRuntime sourceValue stepCost ∨
            (PureNaturalExternalSupported context externals sourceRuntime
                sourceEnv decl continuation nextRuntime sourceValue stepCost ∨
              PureScalarExternalSupported context externals sourceRuntime
                sourceEnv decl continuation nextRuntime sourceValue stepCost))
        (ConcreteBudgetedPureExternalFrame sourceFunction externals) :=
    ExternalLetRuntimeRefinesWithCostAndTransports.or
      (Left := PureIntegerExternalSupported context externals)
      (Right := fun sourceRuntime sourceEnv decl continuation nextRuntime
          sourceValue stepCost =>
        PureNaturalExternalSupported context externals sourceRuntime sourceEnv
            decl continuation nextRuntime sourceValue stepCost ∨
          PureScalarExternalSupported context externals sourceRuntime sourceEnv
            decl continuation nextRuntime sourceValue stepCost)
      integerLaw' naturalScalarLaw
  change
    ExternalLetRuntimeRefinesWithCostAndTransports context sourceModule
      sourceFunction labels target.wasmModule hosts.env externals
      (fun sourceRuntime sourceEnv decl continuation nextRuntime sourceValue
          stepCost =>
        PureIntegerExternalSupported context externals sourceRuntime sourceEnv
            decl continuation nextRuntime sourceValue stepCost ∨
          (PureNaturalExternalSupported context externals sourceRuntime
              sourceEnv decl continuation nextRuntime sourceValue stepCost ∨
            PureScalarExternalSupported context externals sourceRuntime
              sourceEnv decl continuation nextRuntime sourceValue stepCost))
      (ConcreteBudgetedPureExternalFrame sourceFunction externals)
  exact combinedLaw

/--
Cost-indexed structural partial correctness for the direct-value code spine.

The initial invariant is required at the source-computed
`DirectValuePathCost`. At every `let`, the runtime law consumes the head
declaration's cost and the induction hypothesis receives exactly the
continuation cost. This supports finite wasm32 allocation without adding a
translation certificate or a target-derived resource witness.
-/
theorem codeWP_of_directValueEvaluates_withCost_exactReturn
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : LCNF.Code .impure}
    {target : Wasm.Program}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    {resultValue : Value}
    {Supported : LCNF.LetDecl .impure → Prop}
    {letCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (evaluation :
      DirectValueEvaluates context Supported sourceRuntime sourceEnv sourceCode
        resultRuntime resultValue)
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels sourceCode target)
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals witness)
    (invariant :
      Invariant (DirectValuePathCost letCost sourceCode) sourceRuntime sourceEnv
        initial locals witness)
    (runtimeRefines :
      DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
        module hostEnv Supported letCost Invariant) :
    ∃ resultStore resultWitness resultKind physical,
      CodeWP context sourceModule sourceFunction labels module hostEnv
          sourceRuntime sourceEnv sourceCode target initial locals witness []
          (ExactReturnControlPost resultStore physical) ∧
        ConcreteRuntimeRel resultStore.host.runtime resultWitness
          resultRuntime ∧
        resultStore.host.failure? = none ∧
        PhysicalValueRel resultWitness resultKind physical resultValue := by
  induction evaluation generalizing target initial locals witness with
  | ret sourceLookup =>
      obtain ⟨kind, resultIndex, localCompiled, resultFound, kindAt,
          targetEq⟩ :=
        CodeAdapted.return_eq localsAligned adapted
      obtain ⟨physical, targetLookup, valueRelated⟩ :=
        stateRelated.resolve sourceLookup resultFound kindAt
      subst target
      exact ⟨initial, witness, kind, physical,
        codeWP_return_to_exactControlPost localCompiled resultFound kindAt
          sourceLookup stateRelated targetLookup,
        stateRelated.1, stateRelated.2.1, valueRelated⟩
  | @letValue decl letSourceRuntime letSourceEnv letNextRuntime letSourceValue
      continuation _ _ supported sourceStep continued ih =>
      obtain ⟨valueCode, restCode, targetValue, targetRest, resultIndex,
          valueCompiled, restCompiled, valueAdapted, restAdapted,
          resultFound, targetEq⟩ :=
        CodeAdapted.let_eq adapted
      have continuationAdapted :
          CodeAdapted context sourceModule sourceFunction labels
            _ targetRest :=
        ⟨restCode, restCompiled, restAdapted⟩
      have stepFits :
          letCost decl ≤
            DirectValuePathCost letCost (.let decl continuation) := by
        simp [DirectValuePathCost]
      obtain ⟨nextStore, nextLocals, nextWitness, step, _externalsPreserved,
          _hostDescriptorsPreserved, _witnessDescriptorsPreserved,
          nextInvariant⟩ :=
        runtimeRefines supported stepFits invariant sourceStep stateRelated
          valueCompiled valueAdapted resultFound
      have continuationInvariant :
          Invariant (DirectValuePathCost letCost continuation)
            letNextRuntime (bind letSourceEnv decl.fvarId letSourceValue)
            nextStore nextLocals nextWitness := by
        simpa [DirectValuePathCost] using nextInvariant
      obtain ⟨resultStore, resultWitness, resultKind, physical,
          continuationWP, resultRuntimeRelated, failureClear,
          valueRelated⟩ :=
        ih continuationAdapted step.2.2.1 continuationInvariant
      subst target
      exact ⟨resultStore, resultWitness, resultKind, physical,
        codeWP_letValue valueCompiled valueAdapted resultFound step
          continuationWP,
        resultRuntimeRelated, failureClear, valueRelated⟩

/--
Cost-indexed structural partial correctness for mixed direct and external
`let` spines.

The source evaluation supplies the exact external-call protocol and a
source-facing allocation-cost index for each foreign result. The two uniform
runtime laws discharge whole operation families. Compiler code, adapted
instructions, local/import indices, concrete responses, and continuation
splits are all reconstructed inside this induction.
-/
theorem codeWP_of_budgetedSpineEvaluates_exactReturn
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {externals : ExternalImpl}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : LCNF.Code .impure}
    {target : Wasm.Program}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    {resultValue : Value}
    {requiredBytes : Nat}
    {DirectSupported : LCNF.LetDecl .impure → Prop}
    {ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {directCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (evaluation :
      BudgetedSpineEvaluates context externals DirectSupported
        ExternalSupported directCost sourceRuntime sourceEnv sourceCode
        resultRuntime resultValue requiredBytes)
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels sourceCode target)
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals witness)
    (invariant :
      Invariant requiredBytes sourceRuntime sourceEnv initial locals witness)
    (directRuntimeRefines :
      DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
        module hostEnv DirectSupported directCost Invariant)
    (externalRuntimeRefines :
      ExternalLetRuntimeRefinesWithCost context sourceModule sourceFunction
        labels module hostEnv externals ExternalSupported Invariant) :
    ∃ resultStore resultWitness resultKind physical,
      CodeWP context sourceModule sourceFunction labels module hostEnv
          sourceRuntime sourceEnv sourceCode target initial locals witness []
          (ExactReturnControlPost resultStore physical) ∧
        ConcreteRuntimeRel resultStore.host.runtime resultWitness
          resultRuntime ∧
        resultStore.host.failure? = none ∧
        PhysicalValueRel resultWitness resultKind physical resultValue := by
  induction evaluation generalizing target initial locals witness with
  | ret sourceLookup =>
      obtain ⟨kind, resultIndex, localCompiled, resultFound, kindAt,
          targetEq⟩ :=
        CodeAdapted.return_eq localsAligned adapted
      obtain ⟨physical, targetLookup, valueRelated⟩ :=
        stateRelated.resolve sourceLookup resultFound kindAt
      subst target
      exact ⟨initial, witness, kind, physical,
        codeWP_return_to_exactControlPost localCompiled resultFound kindAt
          sourceLookup stateRelated targetLookup,
        stateRelated.1, stateRelated.2.1, valueRelated⟩
  | @letValue decl letSourceRuntime letSourceEnv letNextRuntime letSourceValue
      continuation _ _ continuationCost supported sourceStep continued ih =>
      obtain ⟨valueCode, restCode, targetValue, targetRest, resultIndex,
          valueCompiled, restCompiled, valueAdapted, restAdapted,
          resultFound, targetEq⟩ :=
        CodeAdapted.let_eq adapted
      have continuationAdapted :
          CodeAdapted context sourceModule sourceFunction labels
            _ targetRest :=
        ⟨restCode, restCompiled, restAdapted⟩
      have stepFits :
          directCost decl ≤ directCost decl + continuationCost :=
        Nat.le_add_right _ _
      obtain ⟨nextStore, nextLocals, nextWitness, step, _externalsPreserved,
          _hostDescriptorsPreserved, _witnessDescriptorsPreserved,
          nextInvariant⟩ :=
        directRuntimeRefines supported stepFits invariant sourceStep stateRelated
          valueCompiled valueAdapted resultFound
      have continuationInvariant :
          Invariant continuationCost letNextRuntime
            (bind letSourceEnv decl.fvarId letSourceValue)
            nextStore nextLocals nextWitness := by
        simpa using nextInvariant
      obtain ⟨resultStore, resultWitness, resultKind, physical,
          continuationWP, resultRuntimeRelated, failureClear,
          valueRelated⟩ :=
        ih continuationAdapted step.2.2.1 continuationInvariant
      subst target
      exact ⟨resultStore, resultWitness, resultKind, physical,
        codeWP_letValue valueCompiled valueAdapted resultFound step
          continuationWP,
        resultRuntimeRelated, failureClear, valueRelated⟩
  | @externalLet externalSourceRuntime externalSourceEnv decl continuation
      externalNextRuntime externalSourceValue stepCost _ _ continuationCost
      supported sourceStep continued ih =>
      obtain ⟨valueCode, restCode, targetValue, targetRest, resultIndex,
          valueCompiled, restCompiled, valueAdapted, restAdapted,
          resultFound, targetEq⟩ :=
        CodeAdapted.let_eq adapted
      have continuationAdapted :
          CodeAdapted context sourceModule sourceFunction labels
            _ targetRest :=
        ⟨restCode, restCompiled, restAdapted⟩
      have stepFits : stepCost ≤ stepCost + continuationCost :=
        Nat.le_add_right _ _
      obtain ⟨nextStore, nextLocals, nextWitness, step, _externalsPreserved,
          _hostDescriptorsPreserved, _witnessDescriptorsPreserved,
          nextInvariant⟩ :=
        externalRuntimeRefines supported stepFits invariant sourceStep
          stateRelated valueCompiled valueAdapted resultFound
      have continuationInvariant :
          Invariant continuationCost externalNextRuntime
            (bind externalSourceEnv decl.fvarId externalSourceValue)
            nextStore nextLocals nextWitness := by
        simpa using nextInvariant
      obtain ⟨resultStore, resultWitness, resultKind, physical,
          continuationWP, resultRuntimeRelated, failureClear,
          valueRelated⟩ :=
        ih continuationAdapted step.2.2.1 continuationInvariant
      subst target
      exact ⟨resultStore, resultWitness, resultKind, physical,
        codeWP_externalLet valueCompiled valueAdapted resultFound step
          continuationWP,
        resultRuntimeRelated, failureClear, valueRelated⟩

/--
Cost-indexed structural partial correctness for mixed direct/external code
with selected case branches and no-result effects, retaining the exact
explicit Wasm return.

The return-only postcondition is the natural compositional boundary for
generated case arms: it is unchanged by the arm-resumption wrapper. The public
body theorem below weakens this exact control result to
`ConcreteFunctionBodyPost` only after the syntax induction is complete.
-/
theorem codeWP_of_budgetedCodeEvaluates_exactReturn
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {externals : ExternalImpl}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : LCNF.Code .impure}
    {target : Wasm.Program}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    {resultValue : Value}
    {requiredBytes : Nat}
    {DirectSupported : LCNF.LetDecl .impure → Prop}
    {ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {CaseSupported :
      RuntimeState → Env → LCNF.Cases .impure → LCNF.Code .impure → Prop}
    {EffectSupported : EffectSupportedPredicate}
    {directCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (evaluation :
      BudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CaseSupported EffectSupported directCost
        sourceRuntime sourceEnv sourceCode resultRuntime resultValue
        requiredBytes)
    (adapted :
      CodeAdapted context sourceModule sourceFunction labels sourceCode target)
    (localsAligned : LocalLayoutAligned context sourceFunction)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial locals witness)
    (invariant :
      Invariant requiredBytes sourceRuntime sourceEnv initial locals witness)
    (directRuntimeRefines :
      ∀ innerLabels,
        DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction
          innerLabels module hostEnv DirectSupported directCost Invariant)
    (externalRuntimeRefines :
      ∀ innerLabels,
        ExternalLetRuntimeRefinesWithCost context sourceModule sourceFunction
          innerLabels module hostEnv externals ExternalSupported Invariant)
    (caseRuntimeRefines :
      ∀ innerLabels,
        CaseRuntimeRefines context sourceModule sourceFunction innerLabels module
          hostEnv CaseSupported)
    (effectRuntimeRefines :
      ∀ innerLabels,
        EffectRuntimeRefines context sourceModule sourceFunction innerLabels
          module hostEnv EffectSupported Invariant) :
    ∃ resultStore resultWitness resultKind physical,
      CodeWP context sourceModule sourceFunction labels module hostEnv
          sourceRuntime sourceEnv sourceCode target initial locals witness []
          (ExactReturnControlPost resultStore physical) ∧
        ConcreteRuntimeRel resultStore.host.runtime resultWitness
          resultRuntime ∧
        resultStore.host.failure? = none ∧
        PhysicalValueRel resultWitness resultKind physical resultValue := by
  induction evaluation generalizing labels target initial locals witness with
  | ret sourceLookup =>
      obtain ⟨kind, resultIndex, localCompiled, resultFound, kindAt,
          targetEq⟩ :=
        CodeAdapted.return_eq localsAligned adapted
      obtain ⟨physical, targetLookup, valueRelated⟩ :=
        stateRelated.resolve sourceLookup resultFound kindAt
      subst target
      exact ⟨initial, witness, kind, physical,
        codeWP_return_to_exactControlPost localCompiled resultFound kindAt
          sourceLookup stateRelated targetLookup,
        stateRelated.1, stateRelated.2.1, valueRelated⟩
  | @letValue decl letSourceRuntime letSourceEnv letNextRuntime letSourceValue
      continuation _ _ continuationCost supported sourceStep continued ih =>
      obtain ⟨valueCode, restCode, targetValue, targetRest, resultIndex,
          valueCompiled, restCompiled, valueAdapted, restAdapted,
          resultFound, targetEq⟩ :=
        CodeAdapted.let_eq adapted
      have continuationAdapted :
          CodeAdapted context sourceModule sourceFunction labels
            _ targetRest :=
        ⟨restCode, restCompiled, restAdapted⟩
      have stepFits :
          directCost decl ≤ directCost decl + continuationCost :=
        Nat.le_add_right _ _
      obtain ⟨nextStore, nextLocals, nextWitness, step, _externalsPreserved,
          _hostDescriptorsPreserved, _witnessDescriptorsPreserved,
          nextInvariant⟩ :=
        directRuntimeRefines labels supported stepFits invariant sourceStep stateRelated
          valueCompiled valueAdapted resultFound
      have continuationInvariant :
          Invariant continuationCost letNextRuntime
            (bind letSourceEnv decl.fvarId letSourceValue)
            nextStore nextLocals nextWitness := by
        simpa using nextInvariant
      obtain ⟨resultStore, resultWitness, resultKind, physical,
          continuationWP, resultRuntimeRelated, failureClear,
          valueRelated⟩ :=
        ih continuationAdapted step.2.2.1 continuationInvariant
      subst target
      exact ⟨resultStore, resultWitness, resultKind, physical,
        codeWP_letValue valueCompiled valueAdapted resultFound step
          continuationWP,
        resultRuntimeRelated, failureClear, valueRelated⟩
  | @externalLet externalSourceRuntime externalSourceEnv decl continuation
      externalNextRuntime externalSourceValue stepCost _ _ continuationCost
      supported sourceStep continued ih =>
      obtain ⟨valueCode, restCode, targetValue, targetRest, resultIndex,
          valueCompiled, restCompiled, valueAdapted, restAdapted,
          resultFound, targetEq⟩ :=
        CodeAdapted.let_eq adapted
      have continuationAdapted :
          CodeAdapted context sourceModule sourceFunction labels
            _ targetRest :=
        ⟨restCode, restCompiled, restAdapted⟩
      have stepFits : stepCost ≤ stepCost + continuationCost :=
        Nat.le_add_right _ _
      obtain ⟨nextStore, nextLocals, nextWitness, step, _externalsPreserved,
          _hostDescriptorsPreserved, _witnessDescriptorsPreserved,
          nextInvariant⟩ :=
        externalRuntimeRefines labels supported stepFits invariant sourceStep
          stateRelated valueCompiled valueAdapted resultFound
      have continuationInvariant :
          Invariant continuationCost externalNextRuntime
            (bind externalSourceEnv decl.fvarId externalSourceValue)
            nextStore nextLocals nextWitness := by
        simpa using nextInvariant
      obtain ⟨resultStore, resultWitness, resultKind, physical,
          continuationWP, resultRuntimeRelated, failureClear,
          valueRelated⟩ :=
        ih continuationAdapted step.2.2.1 continuationInvariant
      subst target
      exact ⟨resultStore, resultWitness, resultKind, physical,
        codeWP_externalLet valueCompiled valueAdapted resultFound step
          continuationWP,
        resultRuntimeRelated, failureClear, valueRelated⟩
  | caseOf supported sourceStep continued ih =>
      obtain ⟨selectedLabels, selectedTarget, selectedAdapted, _selected, lift⟩ :=
        caseRuntimeRefines labels supported sourceStep stateRelated adapted
      obtain ⟨resultStore, resultWitness, resultKind, physical,
          continuationWP, resultRuntimeRelated, failureClear,
          valueRelated⟩ :=
        ih selectedAdapted stateRelated invariant
      exact ⟨resultStore, resultWitness, resultKind, physical,
        lift [] (ExactReturnControlPost resultStore physical)
          (by
            intro continuation returned
            subst continuation
            rfl)
          continuationWP,
        resultRuntimeRelated, failureClear, valueRelated⟩
  | effect supported sourceStep continued ih =>
      obtain ⟨targetRest, nextStore, nextWitness, continuationAdapted, step,
          _externalsPreserved, nextInvariant⟩ :=
        effectRuntimeRefines labels supported sourceStep stateRelated invariant adapted
      obtain ⟨resultStore, resultWitness, resultKind, physical,
          continuationWP, resultRuntimeRelated, failureClear,
          valueRelated⟩ :=
        ih continuationAdapted step.2.2.2.1 nextInvariant
      exact ⟨resultStore, resultWitness, resultKind, physical,
        codeWP_effect step continuationWP,
        resultRuntimeRelated, failureClear, valueRelated⟩

/--
Whole-export partial correctness for a mixed budgeted direct/external spine.

The operation-family runtime laws are reusable semantic implementation
theorems, not per-program certificates. The source evaluation and its cost
index determine the path; the production compiler and adapter determine the
target body.
-/
theorem ConcreteSupportedExport.correctBudgetedSpine
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {externals : ExternalImpl}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {initial : Wasm.Store Host}
    {initialWitness : RefinementWitness}
    {parameters callerTail : List Wasm.Value}
    {resultValue : Value}
    {requiredBytes : Nat}
    {DirectSupported : LCNF.LetDecl .impure → Prop}
    {ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {directCost : LCNF.LetDecl .impure → Nat}
    (evaluation :
      BudgetedSpineEvaluates context externals DirectSupported
        ExternalSupported directCost sourceRuntime sourceEnv sourceCode
        resultRuntime resultValue requiredBytes)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial
        (spec.targetFunction.toLocals parameters.reverse) initialWitness)
    (frameAligned :
      ConcreteLocalFrameAligned sourceFunction sourceRuntime sourceEnv initial
        (spec.targetFunction.toLocals parameters.reverse) initialWitness)
    (budget :
      initial.host.runtime.heap.AddressSpaceBudget requiredBytes)
    (directRuntimeRefines :
      DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction []
        target.wasmModule hosts.env DirectSupported directCost
        (ConcreteBudgetedLocalFrame sourceFunction))
    (externalRuntimeRefines :
      ExternalLetRuntimeRefinesWithCost context sourceModule sourceFunction []
        target.wasmModule hosts.env externals ExternalSupported
        (ConcreteBudgetedLocalFrame sourceFunction))
    (parameterCount :
      parameters.length = spec.targetFunction.numParams) :
    ExecEvaluates externals
        (sourceCodeState context sourceRuntime sourceEnv sourceCode)
        (ReturnedObservation resultRuntime resultValue) ∧
      ∃ resultKind,
        ConcreteExportTerminatesWith hosts.env target.wasmModule exportName
          initial (parameters ++ callerTail)
          (RefinedReturnPost resultRuntime resultValue resultKind
            callerTail) := by
  obtain ⟨resultStore, resultWitness, resultKind, physical, exactWP,
      resultRuntimeRelated, failureClear, valueRelated⟩ :=
    codeWP_of_budgetedSpineEvaluates_exactReturn
      evaluation spec.bodyAdapted spec.localsAligned stateRelated
      ⟨frameAligned, budget⟩ directRuntimeRefines externalRuntimeRefines
  have targetTerminates :
      Wasm.TerminatesWith hosts.env target.wasmModule
        spec.targetFunctionIndex initial (parameters ++ callerTail)
        (ExactReturnPost resultStore physical callerTail) :=
    spec.terminatesWithExactCore parameterCount exactWP
  refine
    ⟨evaluation.execEvaluates, resultKind,
      spec.targetFunctionIndex, spec.exported, ?_⟩
  obtain ⟨fuelBound, terminates⟩ := targetTerminates
  refine ⟨fuelBound, fun fuel enoughFuel => ?_⟩
  obtain ⟨results, final, executed, finalEq, resultsEq⟩ :=
    terminates fuel enoughFuel
  subst final
  subst results
  exact ⟨physical :: callerTail, resultStore, executed, resultWitness, physical,
    resultRuntimeRelated, failureClear, valueRelated, rfl⟩

/--
Whole-export partial correctness for mixed direct/external code with selected
case branches and no-result effects.

The four runtime laws are operation-family implementation theorems,
universally quantified over production compiler outputs. The only
program-specific premise is a successful source evaluation and its selected
branches; no translation certificate is accepted.
-/
theorem ConcreteSupportedExport.correctBudgetedCode
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {externals : ExternalImpl}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {initial : Wasm.Store Host}
    {initialWitness : RefinementWitness}
    {parameters callerTail : List Wasm.Value}
    {resultValue : Value}
    {requiredBytes : Nat}
    {DirectSupported : LCNF.LetDecl .impure → Prop}
    {ExternalSupported :
      RuntimeState → Env → LCNF.LetDecl .impure → LCNF.Code .impure →
        RuntimeState → Value → Nat → Prop}
    {CaseSupported :
      RuntimeState → Env → LCNF.Cases .impure → LCNF.Code .impure → Prop}
    {EffectSupported : EffectSupportedPredicate}
    {directCost : LCNF.LetDecl .impure → Nat}
    {Invariant :
      Nat → RuntimeState → Env → Wasm.Store Host → Wasm.Locals →
        RefinementWitness → Prop}
    (evaluation :
      BudgetedCodeEvaluates context externals DirectSupported
        ExternalSupported CaseSupported EffectSupported directCost
        sourceRuntime sourceEnv sourceCode resultRuntime resultValue
        requiredBytes)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial
        (spec.targetFunction.toLocals parameters.reverse) initialWitness)
    (invariant :
      Invariant requiredBytes sourceRuntime sourceEnv initial
        (spec.targetFunction.toLocals parameters.reverse) initialWitness)
    (directRuntimeRefines :
      ∀ innerLabels,
        DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction
          innerLabels target.wasmModule hosts.env DirectSupported directCost
          Invariant)
    (externalRuntimeRefines :
      ∀ innerLabels,
        ExternalLetRuntimeRefinesWithCost context sourceModule sourceFunction
          innerLabels target.wasmModule hosts.env externals ExternalSupported
          Invariant)
    (caseRuntimeRefines :
      ∀ innerLabels,
        CaseRuntimeRefines context sourceModule sourceFunction innerLabels
          target.wasmModule hosts.env CaseSupported)
    (effectRuntimeRefines :
      ∀ innerLabels,
        EffectRuntimeRefines context sourceModule sourceFunction innerLabels
          target.wasmModule hosts.env EffectSupported Invariant)
    (parameterCount :
      parameters.length = spec.targetFunction.numParams) :
    ExecEvaluates externals
        (sourceCodeState context sourceRuntime sourceEnv sourceCode)
        (ReturnedObservation resultRuntime resultValue) ∧
      ∃ resultKind,
        ConcreteExportTerminatesWith hosts.env target.wasmModule exportName
          initial (parameters ++ callerTail)
          (RefinedReturnPost resultRuntime resultValue resultKind
            callerTail) := by
  obtain ⟨resultStore, resultWitness, resultKind, physical, exactWP,
      resultRuntimeRelated, failureClear, valueRelated⟩ :=
    codeWP_of_budgetedCodeEvaluates_exactReturn
      evaluation spec.bodyAdapted spec.localsAligned stateRelated invariant
      directRuntimeRefines externalRuntimeRefines caseRuntimeRefines
      effectRuntimeRefines
  have targetTerminates :
      Wasm.TerminatesWith hosts.env target.wasmModule
        spec.targetFunctionIndex initial (parameters ++ callerTail)
        (ExactReturnPost resultStore physical callerTail) :=
    spec.terminatesWithExactCore parameterCount exactWP
  refine
    ⟨evaluation.execEvaluates, resultKind,
      spec.targetFunctionIndex, spec.exported, ?_⟩
  obtain ⟨fuelBound, terminates⟩ := targetTerminates
  refine ⟨fuelBound, fun fuel enoughFuel => ?_⟩
  obtain ⟨results, final, executed, finalEq, resultsEq⟩ :=
    terminates fuel enoughFuel
  subst final
  subst results
  exact ⟨physical :: callerTail, resultStore, executed, resultWitness, physical,
    resultRuntimeRelated, failureClear, valueRelated, rfl⟩

/--
Whole-export partial correctness for the current budgeted direct-value
fragment.

The premise is only a successful finite source evaluation through admitted
direct operations, the initial concrete-state relation, exact generated-frame
shape, and one source-computed wasm32 allocation budget. The production
compiler and adapter determine the complete target body. The conclusion pairs
the executable source observation with fuel-free termination of the named
concrete export and hides the final physical representation behind
`RefinedReturnPost`.
-/
theorem ConcreteSupportedExport.correctBudgetedDirect
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context sourceCode sourceModule
        sourceFunction target hosts exportName)
    {sourceExternals : ExternalImpl}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {initial : Wasm.Store Host}
    {initialWitness : RefinementWitness}
    {parameters callerTail : List Wasm.Value}
    {resultValue : Value}
    (evaluation :
      DirectValueEvaluates context (BudgetedDirectSupported context)
        sourceRuntime sourceEnv sourceCode resultRuntime resultValue)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial
        (spec.targetFunction.toLocals parameters.reverse) initialWitness)
    (frameAligned :
      ConcreteLocalFrameAligned sourceFunction sourceRuntime sourceEnv initial
        (spec.targetFunction.toLocals parameters.reverse) initialWitness)
    (budget :
      initial.host.runtime.heap.AddressSpaceBudget
        (DirectValuePathCost directLetAllocationCost sourceCode))
    (parameterCount :
      parameters.length = spec.targetFunction.numParams) :
    ExecEvaluates sourceExternals
        (sourceCodeState context sourceRuntime sourceEnv sourceCode)
        (ReturnedObservation resultRuntime resultValue) ∧
      ∃ resultKind,
        ConcreteExportTerminatesWith hosts.env target.wasmModule exportName
          initial (parameters ++ callerTail)
          (RefinedReturnPost resultRuntime resultValue resultKind
            callerTail) := by
  obtain ⟨resultStore, resultWitness, resultKind, physical, exactWP,
      resultRuntimeRelated, failureClear, valueRelated⟩ :=
    codeWP_of_directValueEvaluates_withCost_exactReturn
      evaluation spec.bodyAdapted spec.localsAligned stateRelated
      ⟨frameAligned, budget⟩ spec.directLetRuntimeRefines_budgetedDirect
  have targetTerminates :
      Wasm.TerminatesWith hosts.env target.wasmModule
        spec.targetFunctionIndex initial (parameters ++ callerTail)
        (ExactReturnPost resultStore physical callerTail) :=
    spec.terminatesWithExactCore parameterCount exactWP
  refine
    ⟨evaluation.execEvaluates sourceExternals, resultKind,
      spec.targetFunctionIndex, spec.exported, ?_⟩
  obtain ⟨fuelBound, terminates⟩ := targetTerminates
  refine ⟨fuelBound, fun fuel enoughFuel => ?_⟩
  obtain ⟨results, final, executed, finalEq, resultsEq⟩ :=
    terminates fuel enoughFuel
  subst final
  subst results
  exact ⟨physical :: callerTail, resultStore, executed, resultWitness, physical,
    resultRuntimeRelated, failureClear, valueRelated, rfl⟩

/--
Certificate-free partial compiler correctness for the base return case.

The only dynamic premise is a source evaluation. The target proof is derived
from the actual compiler/adaptor equation retained by
`ConcreteSupportedExport`, plus the initial source/concrete state relation.
No `ConcreteCodeSimulation` or `ReuseCapacityCodeSimulation` premise appears.
-/
theorem ConcreteSupportedExport.correctReturn
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {result : FVarId}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context (.return result) sourceModule
        sourceFunction target hosts exportName)
    {sourceExternals : ExternalImpl}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {initial : Wasm.Store Host}
    {initialWitness : RefinementWitness}
    {parameters callerTail : List Wasm.Value}
    {resultValue : Value}
    (sourceEvaluation :
      CodeEvaluates context sourceRuntime sourceEnv (.return result)
        resultRuntime resultValue)
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial
        (spec.targetFunction.toLocals parameters.reverse) initialWitness)
    (parameterCount :
      parameters.length = spec.targetFunction.numParams) :
    ExecEvaluates sourceExternals
        (sourceCodeState context sourceRuntime sourceEnv (.return result))
        (ReturnedObservation resultRuntime resultValue) ∧
      ∃ resultKind,
        ConcreteExportTerminatesWith hosts.env target.wasmModule exportName
          initial (parameters ++ callerTail)
          (RefinedReturnPost resultRuntime resultValue resultKind callerTail) := by
  cases sourceEvaluation with
  | ret sourceLookup =>
      obtain ⟨kind, resultIndex, localCompiled, resultFound, kindAt, bodyEq⟩ :=
        CodeAdapted.return_eq spec.localsAligned spec.bodyAdapted
      obtain ⟨physical, targetLookup, valueRelated⟩ :=
        stateRelated.resolve sourceLookup resultFound kindAt
      have body :
          DeclarationBodyWP context sourceModule sourceFunction
            target.wasmModule hosts.env sourceRuntime sourceEnv
            (.return result) spec.targetFunction initial initial
            initialWitness parameters physical := by
        refine ⟨parameterCount, spec.singleResult, spec.targetBody,
          spec.targetBodyEq, ?_⟩
        rw [bodyEq]
        exact codeWP_return_to_exactControlPost localCompiled resultFound kindAt
          sourceLookup stateRelated targetLookup
      have declaration :
          SuccessfulDeclaration context sourceModule sourceFunction
            target.wasmModule hosts.env sourceExternals sourceRuntime
            sourceRuntime sourceEnv (.return result) spec.targetFunction
            spec.targetFunctionIndex initial initial initialWitness
            initialWitness parameters kind resultValue physical := {
        sourceResult :=
          (CodeEvaluates.ret sourceLookup).sourceResult sourceExternals
        notImport := spec.notImport
        functionFound := spec.targetFunctionFound
        body
        runtimeRelated := stateRelated.1
        failureClear := stateRelated.2.1
        valueRelated }
      exact ⟨declaration.sourceEvaluates, kind, spec.targetFunctionIndex,
        spec.exported, declaration.terminatesWith callerTail⟩
  | effect sourceStep _ =>
      unfold SourceEffectResult at sourceStep
      have impossible := sourceStep sourceExternals
      cases sourceLookup : lookup sourceEnv result with
      | none =>
          simp [executeStep, coreStep, lookupValue, sourceLookup, fail, observe]
            at impossible
      | some value =>
          simp [executeStep, coreStep, lookupValue, sourceLookup] at impossible

/--
Certificate-free partial compiler correctness for one allocating natural
literal followed by its return.

Unlike the return base case, this theorem composes a real source/target step:
the concrete host allocates the literal, the generated `local.set` records its
physical word, and the compiled return reads that word back. Allocation and
checked-local-write success remain explicit runtime preconditions. All
instruction selection, call numbering, local numbering, host-contract
selection, and continuation composition are derived from the static pipeline
package and the operation-level refinement theorems.
-/
theorem ConcreteSupportedExport.correctNaturalLiteralReturn
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {value : Nat}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    {exportName : String}
    (spec :
      ConcreteSupportedExport program context
        (.let decl (.return decl.fvarId)) sourceModule sourceFunction target
        hosts exportName)
    (valueEq : decl.value = .lit (.nat value))
    (valueKind : Fir.Wasm.letValueKind decl = .ok .tobject)
    (localCompiled :
      Fir.Wasm.getLocal context decl.fvarId =
        .ok (.localGet decl.fvarId, .tobject))
    {sourceExternals : ExternalImpl}
    {sourceRuntime : RuntimeState}
    {sourceEnv : Env}
    {initial : Wasm.Store Host}
    {initialWitness : RefinementWitness}
    {parameters callerTail : List Wasm.Value}
    {heap : MemoryState}
    {word : Word32}
    (stateRelated :
      StateRelated sourceFunction sourceRuntime sourceEnv initial
        (spec.targetFunction.toLocals parameters.reverse) initialWitness)
    (parameterCount :
      parameters.length = spec.targetFunction.numParams)
    (allocated :
      allocateNatural initial.host.runtime.heap value = .ok (heap, word))
    (localSetReady :
      ∀ {resultIndex},
        findFVar? (functionBindings sourceFunction) decl.fvarId =
            some resultIndex →
          ∃ updated,
            (spec.targetFunction.toLocals parameters.reverse).set? resultIndex
                (.i32 (UInt32.ofNat word.value)) =
              some updated) :
    ExecEvaluates sourceExternals
        (sourceCodeState context sourceRuntime sourceEnv
          (.let decl (.return decl.fvarId)))
        (ReturnedObservation
          (literal sourceRuntime (.nat value)).1
          (literal sourceRuntime (.nat value)).2) ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule exportName
        initial (parameters ++ callerTail)
        (RefinedReturnPost
          (literal sourceRuntime (.nat value)).1
          (literal sourceRuntime (.nat value)).2 .tobject callerTail) := by
  obtain ⟨callIndex, resultIndex, valueCompiled, callFound, resultFound,
      resultKindAt, bodyEq⟩ :=
    CodeAdapted.naturalLiteralReturn_eq spec.localsAligned valueEq valueKind
      localCompiled spec.bodyAdapted
  obtain ⟨updated, targetSet⟩ := localSetReady resultFound
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    spec.naturalLiteralCall callFound
  obtain ⟨nextWitness, extension, _closureAllocationsPersistent,
      nextRuntimeRelated, valueRelated, step⟩ :=
    letStepSimulates_naturalLiteral (context := context) valueEq stateRelated
      resultFound resultKindAt allocated imported spec.hostsSatisfy inBounds
      contracted params results targetSet
  have sourceEvaluation :
      CodeEvaluates context sourceRuntime sourceEnv
        (.let decl (.return decl.fvarId))
        (literal sourceRuntime (.nat value)).1
        (literal sourceRuntime (.nat value)).2 :=
    .letValue step.1
      (.ret (lookup_bind_self sourceEnv decl.fvarId
        (literal sourceRuntime (.nat value)).2))
  have valueAdapted :
      instructions sourceModule sourceFunction []
          [.call (.runtime (.literal (.nat value) .tobject))] =
        .ok [.call callIndex] := by
    simp [instructions, instruction, callFound]
    rfl
  have resultLookup :
      updated.get resultIndex =
        some (.i32 (UInt32.ofNat word.value)) :=
    (localUpdate_of_set? targetSet).1
  have body :
      DeclarationBodyWP context sourceModule sourceFunction target.wasmModule
        hosts.env sourceRuntime sourceEnv
        (.let decl (.return decl.fvarId)) spec.targetFunction initial
        (replaceHeap initial heap) initialWitness parameters
        (.i32 (UInt32.ofNat word.value)) := by
    refine ⟨parameterCount, spec.singleResult, spec.targetBody,
      spec.targetBodyEq, ?_⟩
    rw [bodyEq]
    have continued :=
      codeWP_return_to_exactControlPost
        (context := context) (sourceModule := sourceModule)
        (sourceFunction := sourceFunction) (labels := [])
        (module := target.wasmModule) (hostEnv := hosts.env)
        localCompiled resultFound resultKindAt
        (lookup_bind_self sourceEnv decl.fvarId
          (literal sourceRuntime (.nat value)).2)
        step.2.2.1 resultLookup
    simpa using
      codeWP_letValue valueCompiled valueAdapted resultFound step continued
  have failureClear :
      (replaceHeap initial heap).host.failure? = none := by
    simp [replaceHeap, clearFailure]
  have declaration :
      SuccessfulDeclaration context sourceModule sourceFunction
        target.wasmModule hosts.env sourceExternals sourceRuntime
        (literal sourceRuntime (.nat value)).1 sourceEnv
        (.let decl (.return decl.fvarId)) spec.targetFunction
        spec.targetFunctionIndex initial (replaceHeap initial heap)
        initialWitness nextWitness parameters .tobject
        (literal sourceRuntime (.nat value)).2
        (.i32 (UInt32.ofNat word.value)) := {
    sourceResult := sourceEvaluation.sourceResult sourceExternals
    notImport := spec.notImport
    functionFound := spec.targetFunctionFound
    body
    runtimeRelated := nextRuntimeRelated
    failureClear
    valueRelated }
  exact ⟨declaration.sourceEvaluates, spec.targetFunctionIndex, spec.exported,
    declaration.terminatesWith callerTail⟩

end FirTalos.Concrete

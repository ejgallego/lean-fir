import FirBlueprint.Targets.UnifiedIncrement

/-! A freshly boxed UInt64 followed by an arbitrary static sequence of
reference-count increments. One bound on the total increment proves every
per-step target guard; outside the bound the exact refined-return postcondition
is impossible. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private straightLineResultKind? declaredParameterKinds? from Fir.Wasm.Lower
open FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples (rcBound)
open LCNF.ImpureType (tobject uint64)

namespace FirBlueprint.Targets.UnifiedFragment.IncrementSequence

open FirBlueprint.Targets.UnifiedFragment.Increment

def entry : Name := `incrementBoxedUInt64Sequence

private def param : LCNF.Param .impure :=
  { fvarId := ⟨`input⟩, binderName := `input, type := uint64, borrow := false }

def total : List Nat → Nat
  | [] => 0
  | amount :: rest => amount + total rest

def incrementChain : List Nat → LCNF.Code .impure → LCNF.Code .impure
  | [], continuation => continuation
  | amount :: rest, continuation =>
      .inc ⟨`boxed⟩ amount true false (incrementChain rest continuation)

def body (amounts : List Nat) : LCNF.Code .impure :=
  .let boxDecl <| incrementChain amounts (.return ⟨`boxed⟩)

def declaration (amounts : List Nat) : LCNF.Decl .impure :=
  { name := entry, type := tobject, inlineAttr? := none, levelParams := [],
    params := #[param], value := .code (body amounts) }

def program (amounts : List Nat) : ImpureProgram := ⟨#[declaration amounts]⟩

private def inputLocals : LocalKinds := [(⟨`input⟩, .uint64)]

private def boxedLocals : LocalKinds := [(⟨`boxed⟩, .tobject), (⟨`input⟩, .uint64)]

private theorem unifiedChainAccepted (p : ImpureProgram) (amounts : List Nat) :
    checkUnifiedCode p boxedLocals [] .tobject
      (incrementChain amounts (.return ⟨`boxed⟩)) = true := by
  induction amounts with
  | nil => simp [checkUnifiedCode, incrementChain, boxedLocals, findLocalKind?,
      AbiKind.refines]
  | cons amount rest ih =>
      have object : (findLocalKind? boxedLocals ⟨`boxed⟩).any AbiKind.isObjectLike = true := by
        simp [boxedLocals, findLocalKind?, AbiKind.isObjectLike]
      simp only [incrementChain, checkUnifiedCode, Bool.not_false, Bool.true_and]
      rw [object, ih]
      rfl

private theorem backendChainAccepted (p : ImpureProgram) (amounts : List Nat) :
    supportedCodeWithJoins p [] boxedLocals (some .tobject) [] []
      (incrementChain amounts (.return ⟨`boxed⟩)) = true := by
  induction amounts with
  | nil => simp [supportedCodeWithJoins, incrementChain, boxedLocals,
      findLocalKind?, AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike]
  | cons amount rest ih =>
      have object : (findLocalKind? boxedLocals ⟨`boxed⟩).any AbiKind.isObjectLike = true := by
        simp [boxedLocals, findLocalKind?, AbiKind.isObjectLike]
      simp only [incrementChain, supportedCodeWithJoins]
      rw [object, ih]
      rfl

private theorem closureChainAccepted (p : ImpureProgram) (amounts : List Nat) :
    closureFlowSafeCode p [] (incrementChain amounts (.return ⟨`boxed⟩)) = true := by
  induction amounts with
  | nil => simp [incrementChain]
  | cons amount rest ih => simp [closureFlowSafeCode, incrementChain, ih]

private theorem reuseChainAccepted (amounts : List Nat) :
    reuseCapacitySafeCode [] (incrementChain amounts (.return ⟨`boxed⟩)) = true := by
  induction amounts with
  | nil => simp [reuseCapacitySafeCode, incrementChain]
  | cons amount rest ih => simp [reuseCapacitySafeCode, incrementChain, ih]

private theorem supportedBoxKind (p : ImpureProgram) :
    supportedLetDeclKind? p inputLocals boxDecl = some .tobject := by
  have upstream : upstreamBoxResultKind? uint64 = some .object := by rfl
  simp only [supportedLetDeclKind?, boxDecl, abiValueKind?,
    Fir.Wasm.abiKind?_tobject, Fir.Wasm.abiKind?_uint64]
  rw [upstream]
  simp [Fir.Wasm.boxResultKind_uint64_tobject,
    supportedBoxScalarKind, supportedScalarProjectionKind, findLocalKind?, inputLocals]

private theorem unifiedBoxAccepted (p : ImpureProgram) :
    checkLet p inputLocals .tobject (.box uint64 ⟨`input⟩) = true := by
  simp [checkLet, unifiedAbi?, AbiKind.isScalar, uint64]

private theorem unifiedBodyAccepted (amounts : List Nat) :
    checkUnifiedCode (program amounts) inputLocals [] .tobject (body amounts) = true := by
  unfold body checkUnifiedCode
  change (unifiedAbi? tobject).any (fun declared =>
    checkLet (program amounts) inputLocals declared (.box uint64 ⟨`input⟩) &&
      (supportedLetDeclKind? (program amounts) inputLocals boxDecl).any (fun kind =>
        checkUnifiedCode (program amounts)
          (insertLocal inputLocals boxDecl.fvarId kind) [] .tobject
          (incrementChain amounts (.return ⟨`boxed⟩)))) = true
  rw [show unifiedAbi? tobject = some .tobject from rfl]
  simp only [Option.any_some]
  rw [unifiedBoxAccepted (program amounts), supportedBoxKind (program amounts)]
  simp only [Option.any_some, Bool.true_and]
  have localEq : insertLocal inputLocals boxDecl.fvarId .tobject = boxedLocals := rfl
  rw [localEq]
  exact unifiedChainAccepted (program amounts) amounts

private theorem backendBodyAccepted (amounts : List Nat) :
    supportedCodeWithJoins (program amounts) [] inputLocals (some .tobject) [] []
      (body amounts) = true := by
  unfold body
  unfold supportedCodeWithJoins
  change (match supportedLetDeclKind? (program amounts) inputLocals boxDecl with
    | some kind =>
        let sharing := eraseSupportedSharingFact [] boxDecl.fvarId
        supportedCodeWithJoins (program amounts) []
          (insertLocal inputLocals boxDecl.fvarId kind) (some .tobject) [] sharing
          (incrementChain amounts (.return ⟨`boxed⟩))
    | none => false) = true
  have localEq : insertLocal inputLocals boxDecl.fvarId .tobject = boxedLocals := rfl
  simp only [supportedBoxKind, localEq, eraseSupportedSharingFact]
  exact backendChainAccepted (program amounts) amounts

private theorem closureChainScoped (amounts : List Nat) :
    Fir.LeanIR.ImpureHygiene.codeScoped
      { vars := [⟨`boxed⟩, ⟨`input⟩], joins := [] }
      (incrementChain amounts (.return ⟨`boxed⟩)) = true := by
  induction amounts with
  | nil => simp [Fir.LeanIR.ImpureHygiene.codeScoped, incrementChain]
  | cons amount rest ih =>
      simp [Fir.LeanIR.ImpureHygiene.codeScoped, incrementChain, ih]

private theorem chainBinders (amounts : List Nat) :
    Fir.LeanIR.ImpureHygiene.codeBinders
      (incrementChain amounts (.return ⟨`boxed⟩)) = [] := by
  induction amounts with
  | nil => simp [Fir.LeanIR.ImpureHygiene.codeBinders, incrementChain]
  | cons amount rest ih =>
      simp [Fir.LeanIR.ImpureHygiene.codeBinders, incrementChain, ih]

private theorem bodyBinders (amounts : List Nat) :
    Fir.LeanIR.ImpureHygiene.codeBinders (body amounts) = [⟨`boxed⟩] := by
  simp [Fir.LeanIR.ImpureHygiene.codeBinders, body, boxDecl, chainBinders]

private theorem bodyHygienic (amounts : List Nat) :
    Fir.LeanIR.ImpureHygiene.declHygienic (declaration amounts) = true := by
  have namesDistinct : (⟨`input⟩ : FVarId).name ≠ (⟨`boxed⟩ : FVarId).name := by decide
  have unique : Fir.LeanIR.ImpureHygiene.bindersUnique
      [⟨`input⟩, ⟨`boxed⟩] = true := by
    simp [Fir.LeanIR.ImpureHygiene.bindersUnique,
      Fir.LeanIR.ImpureHygiene.bindersUnique.go, namesDistinct]
  have bodyScope : Fir.LeanIR.ImpureHygiene.codeScoped
      { vars := [⟨`input⟩], joins := [] } (body amounts) = true := by
    simp only [Fir.LeanIR.ImpureHygiene.codeScoped, body, boxDecl]
    simp [Fir.LeanIR.ImpureHygiene.exprScoped_const,
      Fir.LeanIR.ImpureHygiene.letValueScoped, closureChainScoped, uint64, tobject]
  unfold Fir.LeanIR.ImpureHygiene.declHygienic
  simp only [declaration, param, Fir.LeanIR.ImpureHygiene.paramIds]
  rw [bodyBinders]
  simp [unique, bodyScope, uint64, tobject, Fir.LeanIR.ImpureHygiene.exprScoped_const]

private theorem chainResultKind (amounts : List Nat) :
    straightLineResultKind? boxedLocals
      (incrementChain amounts (.return ⟨`boxed⟩)) = some .tobject := by
  induction amounts with
  | nil => simp [straightLineResultKind?, incrementChain, boxedLocals, findLocalKind?]
  | cons amount rest ih =>
      simp only [incrementChain, straightLineResultKind?]
      exact ih

private theorem bodyResultKind (amounts : List Nat) :
    straightLineResultKind? inputLocals (body amounts) = some .tobject := by
  have localEq : insertLocal inputLocals boxDecl.fvarId .tobject = boxedLocals := rfl
  have boxKind : letValueKind boxDecl = .ok .tobject := by rfl
  simp only [body, straightLineResultKind?, boxKind]
  rw [localEq]
  exact chainResultKind amounts

private theorem declaredParams (amounts : List Nat) :
    declaredParameterKinds? (declaration amounts) = some inputLocals := by
  simp [declaredParameterKinds?, declaration, param, inputLocals,
    Fir.Wasm.abiKind?_uint64, insertLocal]

private theorem resultKind (amounts : List Nat) :
    effectiveDeclarationResultKind? (declaration amounts) = some .tobject := by
  have typed : abiKind? (declaration amounts).type = .ok (some .tobject) := by
    simp [declaration, Fir.Wasm.abiKind?_tobject]
  simp [Fir.Wasm.effectiveDeclarationResultKind?, typed,
    show (declaration amounts).value = .code (body amounts) from rfl,
    declaredParams amounts, bodyResultKind amounts, AbiKind.refines]

def initialArgs (payload : UInt64) : Array Value := #[.scalar (.uint64 payload)]

def initialEnv (payload : UInt64) : Env :=
  [(⟨`input⟩, .scalar (.uint64 payload))]

def boxedEnv (payload : UInt64) : Env := bind (initialEnv payload) ⟨`boxed⟩ pointer

def chainState (program : ImpureProgram) (amounts : List Nat)
    (payload : UInt64) (rc : Nat) : MachineState :=
  { program, control := .code (incrementChain amounts (.return ⟨`boxed⟩)),
    env := boxedEnv payload, runtime := boxedRuntime payload rc }

private theorem inputNotErased (amounts : List Nat) :
    erasedOnlyParameter (program amounts) (declaration amounts) param = false := by
  cases h : erasedOnlyParameter (program amounts) (declaration amounts) param with
  | false => rfl
  | true =>
      have impossible := (erasedOnlyParameter_code_eq_true_iff
        (program amounts) (declaration amounts) param (body amounts) rfl).mp h
      have carrier : erasedParameterCarrierType param.type = true := impossible.1
      change erasedParameterCarrierType uint64 = true at carrier
      rw [erasedParameterCarrierType_uint64] at carrier
      cases carrier

private theorem closureBodyAccepted (amounts : List Nat) :
    closureFlowSafeCode (program amounts) [] (body amounts) = true := by
  simp [closureFlowSafeCode, closureApplicationSafe, closureResultShape?,
    insertClosureShape, body, boxDecl, closureChainAccepted]

private theorem reuseBodyAccepted (amounts : List Nat) :
    reuseCapacitySafeCode [] (body amounts) = true := by
  simp [reuseCapacitySafeCode, reuseCapacityLetFacts?, eraseReuseCapacityFact,
    body, boxDecl, reuseChainAccepted]

private theorem supportedParams (amounts : List Nat) :
    addSupportedDeclarationParams? (program amounts) (declaration amounts) = some inputLocals := by
  have retained : declarationParamKind? (program amounts) (declaration amounts) param = some .uint64 := by
    have typed : abiKind? param.type = .ok (some .uint64) := by
      simpa [param] using Fir.Wasm.abiKind?_uint64
    simp [declarationParamKind?, typed, inputNotErased amounts]
  have typeKnown : abiTypeKnown param.type = true := by
    simp [param, abiTypeKnown, Fir.Wasm.abiKind?_uint64]
  unfold addSupportedDeclarationParams?
  rw [show (declaration amounts).params = #[param] from rfl]
  rw [← Array.foldlM_toList]
  simp only [List.foldlM_cons, List.foldlM_nil, typeKnown,
    Bind.bind, Option.bind]
  change Option.bind (declarationParamKind? (program amounts) (declaration amounts) param)
    (fun kind => some [({ name := `input }, kind)]) = some inputLocals
  rw [retained]
  rfl

private theorem backendDeclAccepted (amounts : List Nat) :
    supportedDecl (program amounts) (declaration amounts) = true := by
  have hygiene : Fir.LeanIR.ImpureHygiene.declHygienic (declaration amounts) = true :=
    bodyHygienic amounts
  have unique : declarationParameterIdsUnique (declaration amounts) = true := by
    simp [declarationParameterIdsUnique, declaration, param, sameFVar]
  have known : abiTypeKnown (declaration amounts).type = true := by
    simp [declaration, abiTypeKnown, Fir.Wasm.abiKind?_tobject]
  have valueEq : (declaration amounts).value = .code (body amounts) := rfl
  rw [Fir.Wasm.supportedDecl, hygiene, unique, known, supportedParams,
    resultKind, valueEq]
  simpa [Fir.Wasm.supportedCode] using backendBodyAccepted amounts

private theorem unifiedDeclAccepted (amounts : List Nat) :
    checkUnifiedDecl (program amounts) (declaration amounts) = true := by
  have paramsOk : (declaration amounts).params.all
      (fun p => (unifiedAbi? p.type).isSome) = true := by
    simp [declaration, param, unifiedAbi?, uint64]
  have typeOk : unifiedAbi? (declaration amounts).type = some .tobject := by rfl
  have valueEq : (declaration amounts).value = .code (body amounts) := rfl
  rw [checkUnifiedDecl, valueEq, paramsOk, typeOk]
  simp only [Bool.true_and, Option.any_some]
  rw [supportedParams amounts, resultKind amounts]
  simp only [Option.any_some]
  exact unifiedBodyAccepted amounts

theorem admitted (amounts : List Nat) : UnifiedProgram (program amounts) entry := by
  have backend : supportedDecl (program amounts) (declaration amounts) = true :=
    backendDeclAccepted amounts
  have closure : closureFlowSafeProgram (program amounts) = true := by
    simpa [closureFlowSafeProgram, program, declaration] using closureBodyAccepted amounts
  have reuse : reuseCapacitySafeProgram (program amounts) = true := by
    simpa [reuseCapacitySafeProgram, program, declaration] using reuseBodyAccepted amounts
  have allDecls : (program amounts).decls.all (supportedDecl (program amounts)) = true := by
    apply Array.all_eq_true'.mpr
    intro candidate member
    have same : candidate = declaration amounts := by simpa [program] using member
    subst candidate
    exact backend
  have supported : supportedProgram (program amounts) = true := by
    simp [supportedProgram, allDecls, closure, reuse]
  have decl : checkUnifiedDecl (program amounts) (declaration amounts) = true :=
    unifiedDeclAccepted amounts
  refine ⟨?_, ?_, ?_, supported, ?_⟩
  · simp [Fir.LeanIR.Program.NamesUnique, program, declaration, entry]
  · change ((#[declaration amounts].toList.filter FirBlueprint.Contracts.CoreFragment.isCodeDecl).map
      (fun decl => decl.name.toString)).Nodup
    have kept : List.filter FirBlueprint.Contracts.CoreFragment.isCodeDecl
        [declaration amounts] = [declaration amounts] := by
      simp [FirBlueprint.Contracts.CoreFragment.isCodeDecl, declaration]
    rw [kept]
    simp
  · simp [program, declaration, entry, Fir.LeanIR.Program.findDecl?,
      FirBlueprint.Contracts.CoreFragment.isCodeDecl]
  · intro candidate member
    have same : candidate = declaration amounts := by
      simpa [program] using member
    subst candidate
    exact decl

private theorem chainExecutes (p : ImpureProgram) (amounts : List Nat)
    (payload : UInt64) (rc : Nat) :
    ExecEvaluates validationExternals (chainState p amounts payload rc)
      (ReturnedObservation (boxedRuntime payload (rc + total amounts)) pointer) := by
  induction amounts generalizing rc with
  | nil =>
      refine ⟨1, { (chainState p [] payload rc) with
        control := .yielded pointer }, ExecSteps.step ?_ (ExecSteps.refl _), ?_⟩
      · simp [executeStep, coreStep, chainState, incrementChain, boxedEnv,
          initialEnv, Fir.LeanIR.Impure.bind, lookup, lookupValue, pointer]
      · simp [executeStep, coreStep, chainState, observe, ReturnedObservation, incrementChain,
          boxedEnv, initialEnv, Fir.LeanIR.Impure.bind,
          boxedRuntime, boxCell, pointer, total]
  | cons amount rest ih =>
      obtain ⟨count, final, steps, done⟩ := ih (rc := rc + amount)
      have updated : incValue (boxedRuntime payload rc) pointer amount true =
          .ok (boxedRuntime payload (rc + amount)) := by rfl
      have core : coreStep (chainState p (amount :: rest) payload rc) =
          .next (chainState p rest payload (rc + amount)) := by
        simp [coreStep, chainState, incrementChain, boxedEnv, initialEnv,
          Fir.LeanIR.Impure.bind, lookup, lookupValue, updated]
      have transition : executeStep validationExternals
          (chainState p (amount :: rest) payload rc) =
            .next (chainState p rest payload (rc + amount)) := by
        rw [executeStep, core]
      refine ⟨count + 1, final, ExecSteps.step transition steps, ?_⟩
      simpa [total, Nat.add_assoc] using done

theorem sourceRawReturns (amounts : List Nat) (payload : UInt64) :
    ∃ limit, ∀ fuel ≥ limit,
      runProgram fuel validationExternals (program amounts) entry (initialArgs payload) {} =
        .done (ReturnedObservation (finalRuntime payload (total amounts)) pointer) := by
  let afterCall : MachineState :=
    { program := program amounts, control := .code (body amounts),
      env := initialEnv payload, joins := [], frames := [], runtime := {} }
  have firstCore : coreStep
      (initialState (program amounts) entry (initialArgs payload) {}) = .next afterCall := by
    simp [afterCall, coreStep, initialState, invokeDecl, program, declaration,
      initialArgs, initialEnv, entry, param, bindParams,
      Fir.LeanIR.Program.findDecl?, Fir.LeanIR.Impure.bind]
  have first : executeStep validationExternals
      (initialState (program amounts) entry (initialArgs payload) {}) = .next afterCall := by
    rw [executeStep, firstCore]
  have boxed : Fir.LeanIR.Impure.box {} uint64 (.scalar (.uint64 payload)) =
      .ok (boxedRuntime payload 1, pointer) := by
    rw [Fir.LeanIR.Impure.box]
    simp [Fir.LeanIR.Impure.boxUsesTaggedRepresentation_uint64,
      Fir.LeanIR.Impure.alloc, boxedRuntime, boxCell, pointer]
  have evalBox : evalLetValue afterCall boxDecl =
      .ok (boxedRuntime payload 1, .value pointer) := by
    simp [evalLetValue, afterCall, boxDecl, initialEnv, lookupValue, lookup, boxed,
      Bind.bind, Except.bind, pure, Except.pure]
  have evalBoxRecord : evalLetValue
      { program := program amounts,
        control := .code (.let boxDecl (incrementChain amounts (.return ⟨`boxed⟩))),
        env := initialEnv payload }
      boxDecl = .ok (boxedRuntime payload 1, .value pointer) := by
    simpa [afterCall, body] using evalBox
  have secondCore : coreStep afterCall =
      .next (chainState (program amounts) amounts payload 1) := by
    simp only [coreStep, afterCall, body]
    rw [evalBoxRecord]
    simp [boxDecl, chainState, boxedEnv, initialEnv,
      Fir.LeanIR.Impure.bind]
  have second : executeStep validationExternals afterCall =
      .next (chainState (program amounts) amounts payload 1) := by
    rw [executeStep, secondCore]
  have chain := chainExecutes (program amounts) amounts payload 1
  have whole : ExecEvaluates validationExternals
      (initialState (program amounts) entry (initialArgs payload) {})
      (ReturnedObservation (finalRuntime payload (total amounts)) pointer) := by
    obtain ⟨count, final, steps, done⟩ := chain
    refine ⟨count + 2, final, .step first (.step second steps), ?_⟩
    simpa [finalRuntime, Nat.add_assoc] using done
  exact SourceFuel.evaluates_iff_eventually_done.mp whole

private theorem initialStateBudget :
    ExecutionState unifiedProvider {} Capacity.initial (initialWitness #[] #[])
      boxScalarAllocationBytes := by
  refine ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [], ?_, rfl, rfl, ⟨rfl, rfl⟩,
    ?_⟩
  · simp [FirBlueprint.Targets.CoreFragment.AllObjectFields]
  · constructor <;> decide +kernel

private theorem incrementBudget (p : ImpureProgram) (amounts : List Nat) (payload : UInt64)
    (rc : Nat) (headroom : rc + total amounts < UInt32.size) :
    UnifiedExecutionBudget p [] (boxedRuntime payload rc)
      (boxedEnv payload) (incrementChain amounts (.return ⟨`boxed⟩))
      (boxedRuntime payload (rc + total amounts)) (.returned pointer) 0 := by
  induction amounts generalizing rc with
  | nil =>
      simp only [incrementChain, total, Nat.add_zero]
      exact .ret (by simp [boxedEnv, initialEnv, pointer, Fir.LeanIR.Impure.bind, lookup])
  | cons amount rest ih =>
      have stepBound : rc + amount < UInt32.size := by
        simp only [total] at headroom
        omega
      have tailBound : (rc + amount) + total rest < UInt32.size := by
        simpa [total, Nat.add_assoc] using headroom
      have tail := ih (rc := rc + amount) tailBound
      refine UnifiedExecutionBudget.inc (id := ⟨`boxed⟩) (amount := amount)
        (object := pointer) (middle := boxedRuntime payload (rc + amount))
        ?_ ?_ ?_ ?_
      · simp [boxedEnv, initialEnv, pointer, Fir.LeanIR.Impure.bind, lookup]
      · rfl
      · intro location cell object found
        simp only [pointer, Value.object.injEq, ObjectRef.heap.injEq] at object
        subst location
        have cellEq : cell = boxCell payload rc := by
          simpa [boxedRuntime, findCell?] using found.symm
        subst cell
        simpa [boxCell] using stepBound
      · simpa [total, Nat.add_assoc] using tail

theorem execution (amounts : List Nat) (payload : UInt64)
    (headroom : 1 + total amounts < UInt32.size) :
    UnifiedExecutionBudget (program amounts) [] {} (initialEnv payload) (body amounts)
      (finalRuntime payload (total amounts)) (.returned pointer) boxScalarAllocationBytes := by
  have boxed : Fir.LeanIR.Impure.box {} uint64 (.scalar (.uint64 payload)) =
      .ok (boxedRuntime payload 1, pointer) := by
    rw [Fir.LeanIR.Impure.box]
    simp [Fir.LeanIR.Impure.boxUsesTaggedRepresentation_uint64,
      Fir.LeanIR.Impure.alloc, boxedRuntime, boxCell, pointer]
  refine .letBind (headBytes := boxScalarAllocationBytes) (tailBytes := 0)
    (.box rfl rfl boxed) ?_
  simpa [body, boxDecl, initialEnv, boxedEnv, finalRuntime] using
    incrementBudget (program amounts) amounts payload 1 headroom

private theorem impossiblePost (amounts : List Nat) (payload : UInt64)
    (overflow : ¬ 1 + total amounts < UInt32.size) {store : Wasm.Store Host}
    {results : List Wasm.Value}
    (post : RefinedReturnPost (finalRuntime payload (total amounts)) pointer .tobject []
      store results) : False := by
  rcases post with ⟨witness, physical, related, clear, repr, result⟩
  have refBound := rcBound (l := 0)
    (c := boxCell payload (1 + total amounts)) related.heap
    (by simp [finalRuntime, boxedRuntime, boxCell, findCell?]) (by simp [boxCell])
  have actualBound : 1 + total amounts < UInt32.size := by
    simpa [boxCell] using refBound
  exact False.elim (overflow actualBound)

private theorem namedAgreement (amounts : List Nat) :
    ∃ symbolic target hosts,
      lowerSupported (program amounts) = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ((∀ payload, ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString
        Capacity.initial [.i64 payload]
        (RefinedReturnPost (finalRuntime payload (total amounts)) pointer .tobject [])) ↔
          1 + total amounts < UInt32.size) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution (decl := declaration amounts) (body := body amounts)
      (paramKinds := #[.uint64]) (resultKind := .tobject)
      (admitted amounts) rfl rfl (by simp [declaration])
      (by
        unfold declarationParameterKinds?
        rw [show (declaration amounts).params = #[param] from rfl,
          Array.mapM_eq_mapM_toList]
        have retained : declarationParamKind? (program amounts)
            (declaration amounts) param = some .uint64 := by
          have typed : abiKind? param.type = .ok (some .uint64) := by
            simpa [param] using Fir.Wasm.abiKind?_uint64
          simp [declarationParamKind?, typed, inputNotErased amounts]
        simp [retained]) (resultKind amounts)
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  constructor
  · intro allPayloads
    by_contra overflow
    obtain ⟨index, exported, threshold, runs⟩ := allPayloads 0
    obtain ⟨values, store, ran, post⟩ := runs threshold (Nat.le_refl threshold)
    exact impossiblePost amounts 0 overflow post
  · intro headroom payload
    have bound : bindParams (declaration amounts).params (initialArgs payload) =
        .ok (initialEnv payload) := by rfl
    have result := agree (runtime := {}) (initial := Capacity.initial)
      (w := initialWitness #[] #[]) (bytes := boxScalarAllocationBytes)
      (args := initialArgs payload) (env := initialEnv payload)
      (final := finalRuntime payload (total amounts)) (value := pointer)
      (physical := [physicalOfLane (.word64 payload)])
      initialStateBudget bound (.cons (.word64 .uint64) .nil)
      (execution amounts payload headroom)
    simpa [physicalOfLane] using result.2

theorem compiledBoundary (amounts : List Nat) :
    ∃ symbolic target hosts,
      lowerSupported (program amounts) = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ((∀ payload, ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString
        Capacity.initial [.i64 payload]
        (RefinedReturnPost (finalRuntime payload (total amounts)) pointer .tobject [])) ↔
          1 + total amounts < UInt32.size) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, boundary⟩ :=
    namedAgreement amounts
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  exact boundary

end FirBlueprint.Targets.UnifiedFragment.IncrementSequence

import FirBlueprint.Targets.UnifiedCapacity
import FirBlueprint.Targets.UnifiedArrayExtension

/-! A compile-time generated straight-line chain that pushes an arbitrary
number of values into one preallocated Array and returns its size. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Contracts.ArrayFragment
open FirBlueprint.Targets.ArrayFragment
open private arrayDecl emptyDecl pushDecl sizeDecl param letValue
  from FirBlueprint.Targets.ArrayFragmentPreservation
open private obj from FirBlueprint.Targets.ArrayFragmentPreservation
open private arrayOperation from FirBlueprint.Targets.ArrayFragmentPreservation
open private arrayRequest from FirBlueprint.Targets.ArrayFragmentPreservation
open private ofArrayExecution from FirBlueprint.Targets.UnifiedArrayExtension
open private validationExternals from Fir.Validation.LCNF
open private FirBlueprint.Targets.CoreFragment.parameterRows
  from FirBlueprint.Targets.CoreFragmentLowering

namespace FirBlueprint.Targets.UnifiedFragment.ArrayMany.ArraySourcePrivate
open private checkCallErasure isObjectArgument from FirBlueprint.Contracts.ArrayFragment
theorem sizeErasure (current : FVarId) :
    checkCallErasure ``Array.size [.erased, .fvar current] = true := by rfl
theorem pushErasure (current : FVarId) :
    checkCallErasure ``Array.push [.erased, .fvar current, .fvar ⟨`capacity⟩] = true := by rfl
theorem emptyErasure :
    checkCallErasure ``Array.emptyWithCapacity [.erased, .fvar ⟨`capacity⟩] = true := by rfl
theorem fvarObject (id : FVarId) : isObjectArgument (.fvar id) = true := by rfl
end FirBlueprint.Targets.UnifiedFragment.ArrayMany.ArraySourcePrivate

namespace FirBlueprint.Targets.UnifiedFragment.ArrayMany.UnifiedPrivate
open private operandKind? checkCallErasure checkCallOperands from FirBlueprint.Contracts.UnifiedFragment
theorem sizeErasure (current : FVarId) :
    checkCallErasure sizeDecl #[.erased, .fvar current] = true := by rfl
theorem pushErasure (current : FVarId) :
    checkCallErasure pushDecl #[.erased, .fvar current, .fvar ⟨`capacity⟩] = true := by rfl
theorem emptyErasure :
    checkCallErasure emptyDecl #[.erased, .fvar ⟨`capacity⟩] = true := by rfl
theorem sizeOperands (locals : LocalKinds) (current : FVarId)
    (currentObject : findLocalKind? locals current = some .tobject) :
    checkCallOperands locals #[.erased, .tobject] #[.erased, .fvar current] = true := by
  simp [checkCallOperands, supportedArgKind?, currentObject, AbiKind.refines]
theorem pushOperands (locals : LocalKinds) (current : FVarId)
    (currentObject : findLocalKind? locals current = some .tobject)
    (capacityObject : findLocalKind? locals ⟨`capacity⟩ = some .tobject) :
    checkCallOperands locals #[.erased, .tobject, .tobject]
      #[.erased, .fvar current, .fvar ⟨`capacity⟩] = true := by
  simp [checkCallOperands, supportedArgKind?, currentObject, capacityObject, AbiKind.refines]
theorem emptyOperands (locals : LocalKinds)
    (capacityObject : findLocalKind? locals ⟨`capacity⟩ = some .tobject) :
    checkCallOperands locals #[.erased, .tobject]
      #[.erased, .fvar ⟨`capacity⟩] = true := by
  simp [checkCallOperands, supportedArgKind?, capacityObject, AbiKind.refines]
end FirBlueprint.Targets.UnifiedFragment.ArrayMany.UnifiedPrivate

namespace FirBlueprint.Targets.UnifiedFragment.ArrayMany

def entry : Name := `pushMany

private def pushId (i : Nat) : Name := .num entry (i + 1)

private def letDecl (name : Name) (value : LCNF.LetValue .impure) : LCNF.LetDecl .impure :=
  { fvarId := ⟨name⟩, binderName := name, type := LCNF.ImpureType.tobject, value }

private def pushChain : Nat → FVarId → LCNF.Code .impure
  | 0, current =>
      letValue `length (.fap ``Array.size #[.erased, .fvar current])
        (.return ⟨`length⟩)
  | n + 1, current =>
      let next := pushId n
      letValue next (.fap ``Array.push #[.erased, .fvar current, .fvar ⟨`capacity⟩])
        (pushChain n ⟨next⟩)

def body (n : Nat) : LCNF.Code .impure :=
  letValue `empty (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`capacity⟩])
    (pushChain n ⟨`empty⟩)

def decl (n : Nat) : LCNF.Decl .impure :=
  { name := entry, type := LCNF.ImpureType.tobject, inlineAttr? := none,
    levelParams := [], params := #[param `capacity], value := .code (body n) }

def program (n : Nat) : ImpureProgram := ⟨#[decl n, emptyDecl, pushDecl, sizeDecl]⟩

def programTwo : ImpureProgram := program 2

private theorem unifiedTObject : unifiedAbi? LCNF.ImpureType.tobject = some .tobject := rfl

def args (capacity : UInt64) : Array Value := #[.object (.tagged capacity)]

theorem admittedTwo : UnifiedProgram programTwo entry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

private theorem sizeCallSupported (total : Nat) (locals : LocalKinds) (current : FVarId)
    (currentObject : findLocalKind? locals current = some .tobject) :
    supportedNamedCall (program total) locals .tobject ``Array.size
      #[.erased, .fvar current] = true := by
  have found : (program total).findDecl? ``Array.size = some sizeDecl := by rfl
  simp [supportedNamedCall, found, sizeDecl, arrayDecl, param, obj,
    supportedDeclarationArgumentKinds?, supportedArgKind?,
    declarationParameterKinds?, declarationParamKind?, abiValueKind?, abiKind?_erased, abiKind?_tobject,
    erasedOnlyParameter, effectiveDeclarationResultKind?, currentObject,
    AbiKind.leanCompatible, AbiKind.refines, Bind.bind, Option.bind, pure, Pure.pure]

private theorem pushCallSupported (total : Nat) (locals : LocalKinds) (current : FVarId)
    (currentObject : findLocalKind? locals current = some .tobject)
    (capacityObject : findLocalKind? locals ⟨`capacity⟩ = some .tobject) :
    supportedNamedCall (program total) locals .tobject ``Array.push
      #[.erased, .fvar current, .fvar ⟨`capacity⟩] = true := by
  have found : (program total).findDecl? ``Array.push = some pushDecl := by rfl
  simp [supportedNamedCall, found, pushDecl, arrayDecl, param, obj,
    supportedDeclarationArgumentKinds?, supportedArgKind?,
    declarationParameterKinds?, declarationParamKind?, abiValueKind?, abiKind?_erased, abiKind?_tobject,
    erasedOnlyParameter, effectiveDeclarationResultKind?, currentObject, capacityObject,
    AbiKind.leanCompatible, AbiKind.refines, Bind.bind, Option.bind, pure, Pure.pure]

private theorem sizeKinds (total : Nat) :
    declarationParameterKinds? (program total) sizeDecl = some #[.erased, .tobject] := by
  simp [declarationParameterKinds?, sizeDecl, arrayDecl, param, obj,
    declarationParamKind?, abiKind?_erased, abiKind?_tobject, erasedOnlyParameter]

private theorem emptyKinds (total : Nat) :
    declarationParameterKinds? (program total) emptyDecl = some #[.erased, .tobject] := by
  simp [declarationParameterKinds?, emptyDecl, arrayDecl, param, obj,
    declarationParamKind?, abiKind?_erased, abiKind?_tobject, erasedOnlyParameter]

private theorem pushKinds (total : Nat) :
    declarationParameterKinds? (program total) pushDecl = some #[.erased, .tobject, .tobject] := by
  simp [declarationParameterKinds?, pushDecl, arrayDecl, param, obj,
    declarationParamKind?, abiKind?_erased, abiKind?_tobject, erasedOnlyParameter]

private theorem sizeBindingChecked (total : Nat) (locals : LocalKinds) (current : FVarId)
    (currentObject : findLocalKind? locals current = some .tobject) :
    checkLet (program total) locals .tobject (.fap ``Array.size #[.erased, .fvar current]) = true ∧
    supportedLetDeclKind? (program total) locals (letDecl `length
      (.fap ``Array.size #[.erased, .fvar current])) = some .tobject := by
  have found : (program total).findDecl? ``Array.size = some sizeDecl := by rfl
  have result : effectiveDeclarationResultKind? sizeDecl = some .tobject := by
    simp [effectiveDeclarationResultKind?, sizeDecl, arrayDecl, param, obj, abiKind?_tobject,
      Bind.bind, Option.bind, pure, Pure.pure]
  have call := sizeCallSupported total locals current currentObject
  constructor
  · simp only [checkLet, found, Option.any_some]
    rw [sizeKinds]
    simp only [Option.any_some]
    rw [FirBlueprint.Targets.UnifiedFragment.ArrayMany.UnifiedPrivate.sizeErasure]
    rw [FirBlueprint.Targets.UnifiedFragment.ArrayMany.UnifiedPrivate.sizeOperands
      locals current currentObject]
    simp
  · simp [supportedLetDeclKind?, abiValueKind?, abiKind?_tobject,
      call, letDecl, found, result]

private theorem pushBindingChecked (total index : Nat) (locals : LocalKinds) (current : FVarId)
    (currentObject : findLocalKind? locals current = some .tobject)
    (capacityObject : findLocalKind? locals ⟨`capacity⟩ = some .tobject) :
    checkLet (program total) locals .tobject
      (.fap ``Array.push #[.erased, .fvar current, .fvar ⟨`capacity⟩]) = true ∧
    supportedLetDeclKind? (program total) locals
      (letDecl (pushId index)
        (.fap ``Array.push #[.erased, .fvar current, .fvar ⟨`capacity⟩])) = some .tobject := by
  have found : (program total).findDecl? ``Array.push = some pushDecl := by rfl
  have result : effectiveDeclarationResultKind? pushDecl = some .tobject := by
    simp [effectiveDeclarationResultKind?, pushDecl, arrayDecl, param, obj, abiKind?_tobject,
      Bind.bind, Option.bind, pure, Pure.pure]
  have call := pushCallSupported total locals current currentObject capacityObject
  constructor
  · simp only [checkLet, found, Option.any_some]
    rw [pushKinds]
    simp only [Option.any_some]
    rw [FirBlueprint.Targets.UnifiedFragment.ArrayMany.UnifiedPrivate.pushErasure]
    rw [FirBlueprint.Targets.UnifiedFragment.ArrayMany.UnifiedPrivate.pushOperands
      locals current currentObject capacityObject]
    simp
  · simp [supportedLetDeclKind?, abiValueKind?, abiKind?_tobject,
      call, letDecl, found, result, pushId, entry]

private theorem emptyBindingChecked (total : Nat) (locals : LocalKinds)
    (capacityObject : findLocalKind? locals ⟨`capacity⟩ = some .tobject) :
    checkLet (program total) locals .tobject
      (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`capacity⟩]) = true ∧
    supportedLetDeclKind? (program total) locals
      (letDecl `empty
        (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`capacity⟩])) = some .tobject := by
  have found : (program total).findDecl? ``Array.emptyWithCapacity = some emptyDecl := by rfl
  have result : effectiveDeclarationResultKind? emptyDecl = some .tobject := by
    simp [effectiveDeclarationResultKind?, emptyDecl, arrayDecl, param, obj, abiKind?_tobject,
      Bind.bind, Option.bind, pure, Pure.pure]
  have call : supportedNamedCall (program total) locals .tobject ``Array.emptyWithCapacity
      #[.erased, .fvar ⟨`capacity⟩] = true := by
    simp [supportedNamedCall, found, emptyDecl, arrayDecl, param, obj,
      supportedDeclarationArgumentKinds?, supportedArgKind?, declarationParameterKinds?,
      declarationParamKind?, abiValueKind?, abiKind?_erased, abiKind?_tobject,
      erasedOnlyParameter, effectiveDeclarationResultKind?, capacityObject,
      AbiKind.leanCompatible, AbiKind.refines, Bind.bind, Option.bind, pure, Pure.pure]
  constructor
  · simp only [checkLet, found, Option.any_some]
    rw [emptyKinds]
    simp only [Option.any_some]
    rw [FirBlueprint.Targets.UnifiedFragment.ArrayMany.UnifiedPrivate.emptyErasure]
    rw [FirBlueprint.Targets.UnifiedFragment.ArrayMany.UnifiedPrivate.emptyOperands
      locals capacityObject]
    simp
  · simp [supportedLetDeclKind?, abiValueKind?, abiKind?_tobject,
      call, letDecl, found, result]

private theorem pushChainChecker (total n : Nat) (locals : LocalKinds) (current : FVarId)
    (currentObject : findLocalKind? locals current = some .tobject)
    (capacityObject : findLocalKind? locals ⟨`capacity⟩ = some .tobject) :
    checkUnifiedCode (program total) locals [] .tobject (pushChain n current) = true := by
  induction n generalizing locals current with
  | zero =>
      obtain ⟨letChecked, letSupported⟩ := sizeBindingChecked total locals current currentObject
      have letSupportedRecord : supportedLetDeclKind? (program total) locals
          { fvarId := ⟨`length⟩, binderName := `length, type := LCNF.ImpureType.tobject,
            value := .fap ``Array.size #[.erased, .fvar current] } = some .tobject := by
        simpa [letDecl] using letSupported
      simp only [pushChain, letValue, checkUnifiedCode, obj, unifiedTObject, Option.any_some]
      rw [letChecked]
      rw [letSupportedRecord]
      simp [Fir.Wasm.findLocalKind?_insertLocal, AbiKind.refines]
  | succ n ih =>
      have fresh : pushId n ≠ `capacity := by simp [pushId, entry]
      have nextObject :
          findLocalKind? (insertLocal locals ⟨pushId n⟩ .tobject) ⟨pushId n⟩ = some .tobject := by
        rw [Fir.Wasm.findLocalKind?_insertLocal]
        simp
      have nextCapacity :
          findLocalKind? (insertLocal locals ⟨pushId n⟩ .tobject) ⟨`capacity⟩ = some .tobject := by
        rw [Fir.Wasm.findLocalKind?_insertLocal]
        have names : (⟨pushId n⟩ : FVarId).name ≠ (⟨`capacity⟩ : FVarId).name := by simpa using fresh
        simp [names, capacityObject]
      obtain ⟨letChecked, letSupported⟩ := pushBindingChecked total n locals current
        currentObject capacityObject
      have letSupportedRecord : supportedLetDeclKind? (program total) locals
          { fvarId := ⟨pushId n⟩, binderName := pushId n, type := LCNF.ImpureType.tobject,
            value := .fap ``Array.push #[.erased, .fvar current, .fvar ⟨`capacity⟩] } =
            some .tobject := by
        simpa [letDecl] using letSupported
      have tailChecked := ih (insertLocal locals ⟨pushId n⟩ .tobject) ⟨pushId n⟩
        nextObject nextCapacity
      simp only [pushChain, letValue, checkUnifiedCode, obj, unifiedTObject, Option.any_some]
      rw [letChecked]
      rw [letSupportedRecord]
      simp [tailChecked, Fir.Wasm.findLocalKind?_insertLocal, AbiKind.refines]

private theorem chainArrayCode (total n : Nat) (scope : FirBlueprint.Contracts.CoreFragment.Scope)
    (current : FVarId) (currentIn : current.name ∈ scope.vars)
    (capacityIn : `capacity ∈ scope.vars) :
    FirBlueprint.Contracts.ArrayFragment.ArrayCode (program total) scope (pushChain n current) := by
  induction n generalizing scope current with
  | zero =>
      have found : (program total).findDecl? ``Array.size = some sizeDecl := by rfl
      change FirBlueprint.Contracts.ArrayFragment.ArrayCode (program total) scope
        (.let (letDecl `length (.fap ``Array.size #[.erased, .fvar current]))
          (.return ⟨`length⟩))
      refine .letBind ?_ ?_
      · refine .call ?_ ?_
        · simp [FirBlueprint.Contracts.CoreFragment.CoreCall, found,
            sizeDecl, arrayDecl, param, obj]
        · simp [FirBlueprint.Contracts.ArrayFragment.CallOperands,
            FirBlueprint.Contracts.ArrayFragment.Operand,
            FirBlueprint.Contracts.ArrayFragment.arrayArity?,
            FirBlueprint.Targets.UnifiedFragment.ArrayMany.ArraySourcePrivate.fvarObject,
            found, sizeDecl, arrayDecl, param, obj, currentIn,
            FirBlueprint.Targets.UnifiedFragment.ArrayMany.ArraySourcePrivate.sizeErasure]
      · apply FirBlueprint.Contracts.ArrayFragment.ArrayCode.ret
        simpa [FirBlueprint.Contracts.CoreFragment.Scope.bind, letDecl, obj]
  | succ n ih =>
      have found : (program total).findDecl? ``Array.push = some pushDecl := by rfl
      have fresh : pushId n ≠ `capacity := by simp [pushId, entry]
      have nextCurrent : (⟨pushId n⟩ : FVarId).name ∈
          (FirBlueprint.Contracts.CoreFragment.Scope.bind scope (program total)
            (letDecl (pushId n) (.fap ``Array.push
              #[.erased, .fvar current, .fvar ⟨`capacity⟩]))).vars := by
        simp [FirBlueprint.Contracts.CoreFragment.Scope.bind, letDecl]
      have nextCapacity : `capacity ∈
          (FirBlueprint.Contracts.CoreFragment.Scope.bind scope (program total)
            (letDecl (pushId n) (.fap ``Array.push
              #[.erased, .fvar current, .fvar ⟨`capacity⟩]))).vars := by
        change `capacity ∈ pushId n :: scope.vars
        simp only [List.mem_cons]
        exact Or.inr capacityIn
      change FirBlueprint.Contracts.ArrayFragment.ArrayCode (program total) scope
        (.let (letDecl (pushId n) (.fap ``Array.push
          #[.erased, .fvar current, .fvar ⟨`capacity⟩]))
          (pushChain n ⟨pushId n⟩))
      refine .letBind ?_ ?_
      · refine .call ?_ ?_
        · simp [FirBlueprint.Contracts.CoreFragment.CoreCall, found,
            pushDecl, arrayDecl, param, obj]
        · simp [FirBlueprint.Contracts.ArrayFragment.CallOperands,
            FirBlueprint.Contracts.ArrayFragment.Operand,
            FirBlueprint.Contracts.ArrayFragment.arrayArity?,
            FirBlueprint.Targets.UnifiedFragment.ArrayMany.ArraySourcePrivate.fvarObject,
            found, pushDecl, arrayDecl, param, obj, currentIn, capacityIn,
            FirBlueprint.Targets.UnifiedFragment.ArrayMany.ArraySourcePrivate.pushErasure]
      · exact ih (FirBlueprint.Contracts.CoreFragment.Scope.bind scope (program total)
          (letDecl (pushId n) (.fap ``Array.push
            #[.erased, .fvar current, .fvar ⟨`capacity⟩]))) ⟨pushId n⟩ nextCurrent nextCapacity

private theorem bodyArrayCode (n : Nat) :
    FirBlueprint.Contracts.ArrayFragment.ArrayCode (program n)
      { vars := [`capacity] } (body n) := by
  change FirBlueprint.Contracts.ArrayFragment.ArrayCode (program n) { vars := [`capacity] }
    (.let (letDecl `empty (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`capacity⟩]))
      (pushChain n ⟨`empty⟩))
  have found : (program n).findDecl? ``Array.emptyWithCapacity = some emptyDecl := by rfl
  refine .letBind ?_ ?_
  · refine .call ?_ ?_
    · simp [FirBlueprint.Contracts.CoreFragment.CoreCall, found,
        emptyDecl, arrayDecl, param, obj]
    · simp [FirBlueprint.Contracts.ArrayFragment.CallOperands,
        FirBlueprint.Contracts.ArrayFragment.Operand,
        FirBlueprint.Contracts.ArrayFragment.arrayArity?,
        FirBlueprint.Targets.UnifiedFragment.ArrayMany.ArraySourcePrivate.fvarObject,
        found, emptyDecl, arrayDecl, param, obj,
        FirBlueprint.Targets.UnifiedFragment.ArrayMany.ArraySourcePrivate.emptyErasure]
  · apply chainArrayCode
    · simp [FirBlueprint.Contracts.CoreFragment.Scope.bind, letDecl]
    · simp [FirBlueprint.Contracts.CoreFragment.Scope.bind, letDecl]

private def chainBinderNames : Nat → List Name
  | 0 => [`length]
  | n + 1 => pushId n :: chainBinderNames n

private theorem pushId_injective {i j : Nat} (equal : pushId i = pushId j) : i = j := by
  simp [pushId] at equal
  omega

private theorem pushId_not_chainBinder (n : Nat) :
    ∀ i, n ≤ i → pushId i ∉ chainBinderNames n := by
  induction n with
  | zero =>
      intro i _ mem
      simp [chainBinderNames, pushId, entry] at mem
  | succ n ih =>
      intro i bound
      simp only [chainBinderNames, List.mem_cons, not_or]
      constructor
      · intro same
        have indices := pushId_injective same
        omega
      · exact ih i (by omega)

private theorem chainBinderNames_nodup (n : Nat) : (chainBinderNames n).Nodup := by
  induction n with
  | zero => simp [chainBinderNames]
  | succ n ih =>
      simp only [chainBinderNames, List.nodup_cons]
      exact ⟨pushId_not_chainBinder n n (by omega), ih⟩

private theorem specialNotChainBinders (special : Name)
    (notLength : special ≠ `length)
    (notPush : ∀ i, special ≠ pushId i) (n : Nat) :
    special ∉ chainBinderNames n := by
  induction n with
  | zero => simp [chainBinderNames, notLength]
  | succ n ih =>
      simp only [chainBinderNames, List.mem_cons, not_or]
      exact ⟨notPush n, ih⟩

private theorem pushChainBindersNames (n : Nat) (current : FVarId) :
    (Fir.LeanIR.ImpureHygiene.codeBinders (pushChain n current)).map (·.name) =
      chainBinderNames n := by
  induction n generalizing current with
  | zero => simp [pushChain, letValue, chainBinderNames, Fir.LeanIR.ImpureHygiene.codeBinders]
  | succ n ih =>
      simp [pushChain, letValue, chainBinderNames, Fir.LeanIR.ImpureHygiene.codeBinders, ih]

private theorem bodyBindersNames (n : Nat) :
    (Fir.LeanIR.ImpureHygiene.codeBinders (body n)).map (·.name) =
      `empty :: chainBinderNames n := by
  simp [body, letValue, Fir.LeanIR.ImpureHygiene.codeBinders,
    pushChainBindersNames, chainBinderNames]

private theorem entryBindersNodup (n : Nat) :
    ((Fir.LeanIR.ImpureHygiene.declBinders (decl n)).map (·.name)).Nodup := by
  have emptyNot := specialNotChainBinders `empty (by decide)
    (fun i => by simp [pushId, entry]) n
  have capacityNot := specialNotChainBinders `capacity (by decide)
    (fun i => by simp [pushId, entry]) n
  have inner : (`empty :: chainBinderNames n).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨emptyNot, chainBinderNames_nodup n⟩
  have complete : (Fir.LeanIR.ImpureHygiene.declBinders (decl n)).map (·.name) =
      `capacity :: `empty :: chainBinderNames n := by
    simp [Fir.LeanIR.ImpureHygiene.declBinders, decl,
      Fir.LeanIR.ImpureHygiene.paramIds, bodyBindersNames] <;> rfl
  rw [complete]
  apply List.nodup_cons.mpr
  constructor
  · intro member
    simp only [List.mem_cons] at member
    rcases member with equal | member
    · exact (by decide : (`capacity : Name) ≠ `empty) equal
    · exact capacityNot member
  · exact inner

private theorem pushChainAnnotations (n : Nat) (current : FVarId) :
    FirBlueprint.Contracts.CoreFragment.checkCoreAnnotations (pushChain n current) = true := by
  induction n generalizing current with
  | zero => simp [pushChain, letValue, obj, FirBlueprint.Contracts.CoreFragment.checkCoreAnnotations]
  | succ n ih =>
      simp [pushChain, letValue, obj, FirBlueprint.Contracts.CoreFragment.checkCoreAnnotations, ih]

private theorem bodyAnnotations (n : Nat) :
    FirBlueprint.Contracts.CoreFragment.checkCoreAnnotations (body n) = true := by
  simp [body, letValue, obj, FirBlueprint.Contracts.CoreFragment.checkCoreAnnotations,
    pushChainAnnotations]

theorem manyArrayProgram (n : Nat) :
    FirBlueprint.Contracts.ArrayFragment.ArrayProgram (program n) entry := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fir.LeanIR.Program.NamesUnique, program, decl, entry, emptyDecl,
      pushDecl, sizeDecl, arrayDecl, param, obj]
  · change ([entry.toString]).Nodup
    simp
  · simp [FirBlueprint.Contracts.CoreFragment.isCodeDecl, program, decl, entry,
      Fir.LeanIR.Program.findDecl?]
  · intro target member
    change target ∈ [decl n, emptyDecl, pushDecl, sizeDecl] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by simp [decl, param], entryBindersNodup n, ?_⟩
      simp only [decl, arrayArity?, entry, body]
      exact ⟨by simp [entry], bodyArrayCode n⟩
    · simp [FirBlueprint.Contracts.ArrayFragment.ArrayDecl,
        Fir.LeanIR.ImpureHygiene.declBinders, Fir.LeanIR.ImpureHygiene.paramIds,
        emptyDecl, arrayDecl, param, obj,
        arrayArity?]
    · simp [FirBlueprint.Contracts.ArrayFragment.ArrayDecl,
        Fir.LeanIR.ImpureHygiene.declBinders, Fir.LeanIR.ImpureHygiene.paramIds,
        pushDecl, arrayDecl, param, obj,
        arrayArity?]
    · simp [FirBlueprint.Contracts.ArrayFragment.ArrayDecl,
        Fir.LeanIR.ImpureHygiene.declBinders, Fir.LeanIR.ImpureHygiene.paramIds,
        sizeDecl, arrayDecl, param, obj,
        arrayArity?]

theorem manyCanonicalArrayProgram (n : Nat) :
    FirBlueprint.Contracts.ArrayFragment.CanonicalArrayProgram (program n) := by
  intro target member
  change target ∈ [decl n, emptyDecl, pushDecl, sizeDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · simp [FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl,
      FirBlueprint.Contracts.CoreFragment.CanonicalCoreDecl, decl, entry, param, obj,
      arrayArity?, bodyAnnotations]
  · simp [FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl,
      FirBlueprint.Contracts.ArrayFragment.arrayParamTypes,
      emptyDecl, arrayDecl, param, obj, arrayArity?]
  · simp [FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl,
      FirBlueprint.Contracts.ArrayFragment.arrayParamTypes,
      pushDecl, arrayDecl, param, obj, arrayArity?]
  · simp [FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl,
      FirBlueprint.Contracts.ArrayFragment.arrayParamTypes,
      sizeDecl, arrayDecl, param, obj, arrayArity?]

private theorem bodyCheckerOfCapacity (n : Nat) (locals : LocalKinds)
    (capacityObject : findLocalKind? locals ⟨`capacity⟩ = some .tobject) :
    checkUnifiedCode (program n) locals [] .tobject (body n) = true := by
  obtain ⟨letChecked, letSupported⟩ := emptyBindingChecked n locals capacityObject
  have letSupportedRecord : supportedLetDeclKind? (program n) locals
      { fvarId := ⟨`empty⟩, binderName := `empty, type := LCNF.ImpureType.tobject,
        value := .fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`capacity⟩] } = some .tobject := by
    simpa [letDecl] using letSupported
  have emptyDifferent : (⟨`empty⟩ : FVarId) ≠ ⟨`capacity⟩ := by
    intro equal
    have names := congrArg FVarId.name equal
    simp at names
  have capacityAfterEmpty : findLocalKind? (insertLocal locals ⟨`empty⟩ .tobject)
      ⟨`capacity⟩ = some .tobject := by
    rw [Fir.Wasm.findLocalKind?_insertLocal]
    simp [emptyDifferent, capacityObject]
  simp only [body, letValue, checkUnifiedCode, obj, unifiedTObject, Option.any_some]
  rw [letChecked]
  rw [letSupportedRecord]
  exact pushChainChecker n n (insertLocal locals ⟨`empty⟩ .tobject) ⟨`empty⟩
    (by simp [Fir.Wasm.findLocalKind?_insertLocal]) capacityAfterEmpty

private theorem entryParameterScope (n : Nat) :
    ∃ locals, addSupportedDeclarationParams? (program n) (decl n) [] = some locals ∧
      findLocalKind? locals ⟨`capacity⟩ = some .tobject := by
  have member : decl n ∈ (program n).decls.toList := by simp [program]
  have abi := FirBlueprint.Targets.ArrayFragment.codeParameterABI
    (manyArrayProgram n) (manyCanonicalArrayProgram n) member (rfl : (decl n).value = .code (body n))
  have rows := (FirBlueprint.Targets.CoreFragment.parameterRows abi []).1
  have scope : addSupportedDeclarationParams? (program n) (decl n) [] =
      some [(⟨`capacity⟩, .tobject)] := by
    simpa [Fir.LeanIR.ImpureHygiene.paramIds, decl, param, obj,
      FirBlueprint.Targets.NatFragment.objectRows, applyLocalKindInsertions,
      insertLocal] using rows
  exact ⟨[(⟨`capacity⟩, .tobject)], scope, by simp [findLocalKind?]⟩

/-- The generated entry body passes checker admission in its source-derived
parameter scope; its array operand is classified as an object by the actual
code-parameter analysis. -/
theorem bodyChecker (n : Nat) :
    ∃ locals, addSupportedDeclarationParams? (program n) (decl n) [] = some locals ∧
      checkUnifiedCode (program n) locals [] .tobject (body n) = true := by
  obtain ⟨locals, rows, capacityObject⟩ := entryParameterScope n
  exact ⟨locals, rows, bodyCheckerOfCapacity n locals capacityObject⟩

private def item (capacity : UInt64) : Value := .object (.tagged capacity)

private def arrayRef : Value := .object (.heap 0)

private def items (capacity : UInt64) : Nat → Array Value
  | 0 => #[]
  | n + 1 => (items capacity n).push (item capacity)

private def emptyRequest (capacity : UInt64) : ExternalRequest :=
  (arrayOperation ``Array.emptyWithCapacity emptyDecl).request
    #[.erased, item capacity]

private def pushRequest (capacity : UInt64) : ExternalRequest :=
  (arrayOperation ``Array.push pushDecl).request #[.erased, arrayRef, item capacity]

private def sizeRequest : ExternalRequest :=
  (arrayOperation ``Array.size sizeDecl).request #[.erased, arrayRef]

private def afterEmpty (capacity : UInt64) : RuntimeState :=
  semanticExternalRuntimeAfter (emptyRequest capacity) {}
    (semanticEmptyArrayResponse {} capacity.toNat)

private def afterPushState (capacity : UInt64) (before : RuntimeState) (n : Nat) : RuntimeState :=
  let after := { before with heap := [(0, semanticArrayCell (items capacity (n + 1)) capacity.toNat)] }
  semanticExternalRuntimeAfter (pushRequest capacity) before
    (arrayExternalResponse after arrayRef)

private def afterPushes (capacity : UInt64) : Nat → RuntimeState
  | 0 => afterEmpty capacity
  | n + 1 => afterPushState capacity (afterPushes capacity n) n

private theorem afterEmpty_heap (capacity : UInt64) :
    (afterEmpty capacity).heap = [(0, semanticArrayCell #[] capacity.toNat)] := by
  simp [afterEmpty, emptyRequest, semanticExternalRuntimeAfter, semanticEmptyArrayResponse,
    arrayExternalResponse, semanticArrayResult, arrayOperation, FirTalos.ExternalOperation.request]

private theorem afterPushes_heap (capacity : UInt64) (n : Nat) :
    (afterPushes capacity n).heap =
      [(0, semanticArrayCell (items capacity n) capacity.toNat)] := by
  induction n with
  | zero => exact afterEmpty_heap capacity
  | succ n ih =>
      simp [afterPushes, afterPushState, semanticExternalRuntimeAfter, arrayExternalResponse,
        items]

private theorem items_size (capacity : UInt64) (n : Nat) : (items capacity n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [items, ih]

private def afterSize (capacity : UInt64) (n : Nat) : RuntimeState :=
  semanticExternalRuntimeAfter sizeRequest (afterPushes capacity n)
    (semanticNaturalExternalResponse (afterPushes capacity n) n)

private def sizeValue (capacity : UInt64) (n : Nat) : Value :=
  (semanticNaturalExternalResponse (afterPushes capacity n) n).value

private def sourceEnv (capacity : UInt64) : Env := [(⟨`capacity⟩, item capacity)]

private theorem afterPushes_live (capacity : UInt64) (n : Nat)
    (fits : n ≤ capacity.toNat) :
    LiveArray (afterPushes capacity n) 0
      (semanticArrayCell (items capacity n) capacity.toNat) (items capacity n) capacity.toNat := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp [afterPushes_heap, findCell?]
  · rw [items_size]
    exact fits

private theorem pushStep (capacity : UInt64) (n : Nat) (spare : n < capacity.toNat) :
    ArrayExternalBudget (afterPushes capacity n) ``Array.push
      #[.erased, arrayRef, item capacity]
      (arrayExternalResponse
        { afterPushes capacity n with
          heap := [(0, semanticArrayCell (items capacity (n + 1)) capacity.toNat)] }
        arrayRef) 0 := by
  have elementsSpare : (items capacity n).size < capacity.toNat := by
    rw [items_size]
    exact spare
  refine .push (afterPushes_live capacity n (Nat.le_of_lt spare)) rfl rfl elementsSpare ?_
  simp [afterPushes_heap, setCell, replaceCell, semanticArrayCell, items]

private theorem sizeStep (capacity : UInt64) (n : Nat) (fits : n ≤ capacity.toNat) :
    ArrayExternalBudget (afterPushes capacity n) ``Array.size #[.erased, arrayRef]
      (semanticNaturalExternalResponse (afterPushes capacity n) n)
      (naturalAllocationBytes n) :=
  by
    simpa [arrayRef, items_size] using
      (ArrayExternalBudget.size (afterPushes_live capacity n fits))

/-- At every position below the reserved capacity, the source validation
handler accepts the actual Array.push request produced by this chain. -/
theorem manyPushSourceCall (capacity : UInt64) (n : Nat) (spare : n < capacity.toNat) :
    validationExternals.call
      { name := ``Array.push, args := #[.erased, arrayRef, item capacity],
        paramTypes := pushDecl.params.map (·.type), resultType := pushDecl.type }
      (afterPushes capacity n) =
        .ok (arrayExternalResponse
          { afterPushes capacity n with
            heap := [(0, semanticArrayCell (items capacity (n + 1)) capacity.toNat)] }
          arrayRef) := by
  simpa [pushRequest, arrayOperation, FirTalos.ExternalOperation.request, arrayRef] using
    (pushStep capacity n spare).sourceCall (pushDecl.params.map (·.type)) pushDecl.type (by decide)

/-- The same per-index push derivation invokes the real concrete array provider
and yields its concrete response relation whenever the live concrete store is
related to the source state. -/
theorem manyPushProviderCall {concrete : ConcreteRuntimeState} {witness : RefinementWitness}
    {lanes : List LaneValue} {bytes : Nat}
    (capacity : UInt64) (n : Nat) (spare : n < capacity.toNat)
    (related : ConcreteRuntimeRel concrete witness (afterPushes capacity n))
    (arguments : ArrayArguments witness true lanes
      [Value.erased, arrayRef, item capacity])
    (budget : concrete.heap.AddressSpaceBudget bytes) :
    ∃ response' nextWitness word,
      validationExternals.call
        { name := ``Array.push, args := #[.erased, arrayRef, item capacity],
          paramTypes := pushDecl.params.map (·.type), resultType := pushDecl.type }
        (afterPushes capacity n) =
          .ok (arrayExternalResponse
            { afterPushes capacity n with
              heap := [(0, semanticArrayCell (items capacity (n + 1)) capacity.toNat)] }
            arrayRef) ∧
      arrayExternalProvider.call
        (arrayRequest ``Array.push (pushDecl.params.map (·.type)) pushDecl.type
          #[.tobject, .tobject] lanes) concrete = .ok response' ∧
      ConcreteExternalResponseRel witness nextWitness
        { name := ``Array.push, args := #[.erased, arrayRef, item capacity],
          paramTypes := pushDecl.params.map (·.type), resultType := pushDecl.type }
        (afterPushes capacity n) .tobject response'
        (arrayExternalResponse
          { afterPushes capacity n with
            heap := [(0, semanticArrayCell (items capacity (n + 1)) capacity.toNat)] }
          arrayRef) ∧
      response'.value = .word32 word ∧ response'.heap.AddressSpaceBudget bytes := by
  have result := (pushStep capacity n spare).refines related arguments
    (pushDecl.params.map (·.type)) pushDecl.type #[.tobject, .tobject]
    (by intro impossible; simp at impossible) budget (by omega)
  simpa [arrayRequest, arrayOperation, FirTalos.ExternalOperation.request, arrayRef] using result

private theorem chainBudget (total : Nat) (capacity : UInt64) :
    ∀ (n k : Nat) (current : FVarId) (env : Env),
      k + n ≤ capacity.toNat →
      lookup env current = some arrayRef →
      lookup env ⟨`capacity⟩ = some (item capacity) →
      ArrayExecutionBudget (program total) (afterPushes capacity k) env
        (pushChain n current) (afterSize capacity (k + n)) (sizeValue capacity (k + n))
        (naturalAllocationBytes (k + n)) := by
  intro n
  induction n with
  | zero =>
      intro k current env fits currentFound capacityFound
      change ArrayExecutionBudget (program total) (afterPushes capacity k) env
        (letValue `length (.fap ``Array.size #[.erased, .fvar current]) (.return ⟨`length⟩))
        (afterSize capacity (k + 0)) (sizeValue capacity (k + 0))
        (naturalAllocationBytes (k + 0))
      unfold letValue
      have operands :
          evalArgs env #[.erased, .fvar current] = .ok #[.erased, arrayRef] := by
        simp [evalArgs, evalArg, Array.mapM_eq_mapM_toList, currentFound,
          Bind.bind, Except.bind, pure, Except.pure]
      refine .external (program := program total) (name := ``Array.size)
        (args := #[.erased, .fvar current])
        (decl := letDecl `length (.fap ``Array.size #[.erased, .fvar current]))
        (target := sizeDecl) (bytes := 0)
        (source := rfl) (operands := operands)
        (found := by simp [program, Fir.LeanIR.Program.findDecl?, decl, entry,
          arrayDecl, emptyDecl, pushDecl, sizeDecl])
        (external := rfl)
        (positive := by decide) (bound := rfl) (step := sizeStep capacity k (by omega)) ?_
      refine .ret ?_
      change lookup (bind env ⟨`length⟩ (sizeValue capacity k)) ⟨`length⟩ =
        some (sizeValue capacity k)
      exact Fir.LeanIR.Impure.lookup_bind_self _ _ _
  | succ n ih =>
      intro k current env fits currentFound capacityFound
      change ArrayExecutionBudget (program total) (afterPushes capacity k) env
        (letValue (pushId n) (.fap ``Array.push #[.erased, .fvar current, .fvar ⟨`capacity⟩])
          (pushChain n ⟨pushId n⟩))
        (afterSize capacity (k + (n + 1))) (sizeValue capacity (k + (n + 1)))
        (naturalAllocationBytes (k + (n + 1)))
      unfold letValue
      let next := pushId n
      let nextEnv := Fir.LeanIR.Impure.bind env ⟨next⟩ arrayRef
      have spare : k < capacity.toNat := by omega
      have restFits : k + 1 + n ≤ capacity.toNat := by omega
      have operands :
          evalArgs env #[.erased, .fvar current, .fvar ⟨`capacity⟩] =
            .ok #[.erased, arrayRef, item capacity] := by
        simp [evalArgs, evalArg, Array.mapM_eq_mapM_toList, currentFound, capacityFound,
          Bind.bind, Except.bind, pure, Except.pure]
      have sumEq : k + 1 + n = k + (n + 1) := by omega
      have run : ArrayExecutionBudget (program total) (afterPushes capacity k) env
          (.let (letDecl (pushId n)
            (.fap ``Array.push #[.erased, .fvar current, .fvar ⟨`capacity⟩]))
            (pushChain n ⟨pushId n⟩))
          (afterSize capacity (k + 1 + n)) (sizeValue capacity (k + 1 + n))
          (naturalAllocationBytes (k + 1 + n)) := by
        simpa [letDecl, Nat.zero_add] using
          (ArrayExecutionBudget.external (program := program total) (name := ``Array.push)
            (args := #[.erased, .fvar current, .fvar ⟨`capacity⟩])
            (decl := letDecl (pushId n)
              (.fap ``Array.push #[.erased, .fvar current, .fvar ⟨`capacity⟩]))
            (target := pushDecl) (bytes := naturalAllocationBytes (k + 1 + n)) (charge := 0)
            rfl operands
            (by simp [program, Fir.LeanIR.Program.findDecl?, decl, entry,
              arrayDecl, emptyDecl, pushDecl, sizeDecl])
            rfl (by decide) rfl (pushStep capacity k spare)
            (by
              simpa [next, nextEnv, afterPushes, afterPushState, pushRequest, sizeValue,
                pushChain, letDecl, arrayOperation, arrayExternalResponse,
                FirTalos.ExternalOperation.request] using
                (ih (k := k + 1) (current := ⟨next⟩) (env := nextEnv) restFits
                  (Fir.LeanIR.Impure.lookup_bind_self _ _ _)
                  (by
                    have different : next ≠ `capacity := by simp [next, pushId, entry]
                    simp [nextEnv, Fir.LeanIR.Impure.bind, Fir.LeanIR.Impure.lookup,
                      different, capacityFound]))))
      simpa [sumEq, letDecl] using run

/-- The source execution allocates the reserved Array once, performs any
number of in-place pushes within its requested capacity, then returns size. -/
theorem manyBudget (n : Nat) (capacity : UInt64) (fits : n ≤ capacity.toNat) :
    ArrayExecutionBudget (program n) {} (sourceEnv capacity) (body n)
      (afterSize capacity n) (sizeValue capacity n)
      (residentArrayAllocationBytes capacity.toNat + naturalAllocationBytes n) := by
  refine .external (program := program n) (name := ``Array.emptyWithCapacity)
    (args := #[.erased, .fvar ⟨`capacity⟩])
    (decl := letDecl `empty
      (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`capacity⟩]))
    (target := emptyDecl) (response := semanticEmptyArrayResponse {} capacity.toNat)
    (charge := residentArrayAllocationBytes capacity.toNat)
    (bytes := naturalAllocationBytes n) (tail := pushChain n ⟨`empty⟩)
    (final := afterSize capacity n) (result := sizeValue capacity n)
    (source := rfl)
    (operands := by
      simp [evalArgs, evalArg, Array.mapM_eq_mapM_toList, sourceEnv, item,
        Fir.LeanIR.Impure.lookup, Bind.bind, Except.bind, pure, Except.pure])
    (found := by simp [program, Fir.LeanIR.Program.findDecl?, decl, entry,
      arrayDecl, emptyDecl, pushDecl, sizeDecl])
    (external := rfl) (positive := by decide) (bound := rfl)
    (step := .empty (.tagged capacity))
    (next := by
      have emptyDifferent : `empty ≠ `capacity := by decide
      have currentFound : lookup (bind (sourceEnv capacity) ⟨`empty⟩ arrayRef) ⟨`empty⟩ = some arrayRef :=
        Fir.LeanIR.Impure.lookup_bind_self _ _ _
      have capacityFound : lookup (bind (sourceEnv capacity) ⟨`empty⟩ arrayRef)
          ⟨`capacity⟩ = some (item capacity) := by
        simp [Fir.LeanIR.Impure.bind, Fir.LeanIR.Impure.lookup, sourceEnv, emptyDifferent]
      simpa [afterPushes, afterEmpty, emptyRequest, arrayRef, sourceEnv, item, letDecl, arrayOperation,
        arrayExternalResponse, semanticArrayResult, semanticEmptyArrayResponse,
        FirTalos.ExternalOperation.request] using
        (chainBudget n capacity n 0 ⟨`empty⟩
          (bind (sourceEnv capacity) ⟨`empty⟩ arrayRef) (by omega)
          currentFound capacityFound))

private theorem sizeFitsImmediate (n : Nat) (capacity : UInt64)
    (fits : n ≤ capacity.toNat) (capacityFits : capacity.toNat ≤ 536870780) :
    n ≤ maxImmediatePayload := by
  unfold maxImmediatePayload
  omega

private theorem sizeValue_eq (n : Nat) (capacity : UInt64)
    (fits : n ≤ capacity.toNat) (capacityFits : capacity.toNat ≤ 536870780) :
    sizeValue capacity n = .object (.tagged (UInt64.ofNat n)) := by
  have immediate := sizeFitsImmediate n capacity fits capacityFits
  have tagged : n ≤ maxTaggedPayload := by
    have bound : maxImmediatePayload ≤ maxTaggedPayload := by decide
    omega
  simp [sizeValue, semanticNaturalExternalResponse, Fir.LeanIR.Impure.literal, tagged]

/-- Every generated chain with enough reserved slots executes in the actual
validation interpreter and returns its requested length. -/
theorem manySourceRun (n : Nat) (capacity : UInt64)
    (capacityFits : capacity.toNat ≤ 536870780) (fits : n ≤ capacity.toNat) :
    ∃ threshold, ∀ fuel ≥ threshold,
      runProgram fuel validationExternals (program n) entry (args capacity) {} =
        .done (ReturnedObservation (afterSize capacity n) (.object (.tagged (UInt64.ofNat n)))) := by
  have charged := manyBudget n capacity fits
  have within : residentArrayAllocationBytes capacity.toNat + naturalAllocationBytes n < UInt32.size := by
    have immediate := sizeFitsImmediate n capacity fits capacityFits
    have noNaturalCharge : naturalAllocationBytes n = 0 := by
      have tagged : n ≤ maxTaggedPayload := by
        have bound : maxImmediatePayload ≤ maxTaggedPayload := by decide
        omega
      simp [naturalAllocationBytes, tagged, immediate]
    rw [noNaturalCharge]
    have address := Capacity.budget_iff capacity.toNat |>.mpr capacityFits
    have headroom := address.endWithinAddressSpace
    change 1024 + residentArrayAllocationBytes capacity.toNat ≤ 4294967296 at headroom
    change residentArrayAllocationBytes capacity.toNat < 4294967296
    omega
  have evaluated : ExecEvaluates validationExternals
      (initialState (program n) entry (args capacity) {})
      (ReturnedObservation (afterSize capacity n) (sizeValue capacity n)) := by
    exact charged.entryEvaluates (decl := decl n) (name := entry)
      (found := by simp [program, Fir.LeanIR.Program.findDecl?, decl, entry])
      (body := rfl) (positive := by simp [decl, param])
      (bound := by simp [args, sourceEnv, decl, param, item,
        Fir.LeanIR.Impure.bindParams, Fir.LeanIR.Impure.bind])
      within
  obtain ⟨threshold, eventual⟩ := SourceFuel.evaluates_iff_eventually_done.mp evaluated
  refine ⟨threshold, ?_⟩
  intro fuel enough
  simpa [runProgram, sizeValue_eq n capacity fits capacityFits] using eventual fuel enough

private theorem capacityImmediate {capacity : UInt64}
    (fits : capacity.toNat ≤ 536870780) : capacity.toNat ≤ maxImmediatePayload := by
  unfold maxImmediatePayload
  omega

/-- The modeled Wasm32 address space admits exactly capacities through
536870780: the next slot would exceed the reserved heap extent. -/
theorem capacityBoundSharp :
    Capacity.initial.host.runtime.heap.AddressSpaceBudget
        (residentArrayAllocationBytes 536870780) ∧
    ¬ Capacity.initial.host.runtime.heap.AddressSpaceBudget
        (residentArrayAllocationBytes 536870781) := by
  constructor
  · exact (Capacity.budget_iff _).mpr (by omega)
  · intro budget
    have bound := (Capacity.budget_iff _).mp budget
    omega

/-- The two-push instance is accepted by the Unified checker and compiles to
a successful named Wasm export for every capacity with two free slots. The
source observation and concrete export both return size two. -/
theorem twoPushAllCapacities :
    ∃ symbolic target hosts,
      lowerSupported programTwo = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ (capacity : UInt64) (_slots : 2 ≤ capacity.toNat)
        (capacityFits : capacity.toNat ≤ 536870780),
        (∃ threshold, ∀ fuel ≥ threshold,
          runProgram fuel validationExternals programTwo entry (args capacity) {} =
            .done (ReturnedObservation (afterSize capacity 2) (.object (.tagged (UInt64.ofNat 2))))) ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString Capacity.initial
          [physicalOfLane (.word32
            (Word32.encodeImmediate capacity.toNat (capacityImmediate capacityFits)))]
          (RefinedReturnPost (afterSize capacity 2) (.object (.tagged (UInt64.ofNat 2)))
            .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution (decl := decl 2) (body := body 2)
      (paramKinds := #[.tobject]) (resultKind := .tobject) admittedTwo rfl rfl
      (by simp [decl, param]) (by cbv) (by cbv)
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro capacity _slots capacityFits
  have twoSlots : 2 ≤ capacity.toNat := _slots
  have sizeCharge : naturalAllocationBytes 2 = 0 := by
    norm_num [naturalAllocationBytes, maxImmediatePayload, maxTaggedPayload]
  have execution : UnifiedExecutionBudget programTwo [] {} (sourceEnv capacity) (body 2)
      (afterSize capacity 2) (.returned (.object (.tagged (UInt64.ofNat 2))))
      (residentArrayAllocationBytes capacity.toNat) := by
    have raw := ofArrayExecution (manyBudget 2 capacity twoSlots)
    rw [sizeValue_eq 2 capacity twoSlots capacityFits, sizeCharge] at raw
    simpa [programTwo] using raw
  have state : ExecutionState unifiedProvider {} Capacity.initial (initialWitness #[] #[])
      (residentArrayAllocationBytes capacity.toNat) :=
    ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [],
      by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields], rfl, rfl,
      ⟨rfl, rfl⟩, (Capacity.budget_iff _).mpr capacityFits⟩
  have bound : bindParams (decl 2).params (args capacity) = .ok (sourceEnv capacity) := by
    simp [args, sourceEnv, decl, param, item,
      Fir.LeanIR.Impure.bindParams, Fir.LeanIR.Impure.bind]
  exact agree (args := args capacity)
    (physical := [physicalOfLane
      (.word32 (Word32.encodeImmediate capacity.toNat (capacityImmediate capacityFits)))])
    state bound
    (.cons (.word32 (.tobject (.tagged
      (.immediate capacity (capacityImmediate capacityFits))))) .nil)
    execution

end FirBlueprint.Targets.UnifiedFragment.ArrayMany

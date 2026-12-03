import FirBlueprint.Targets.UnifiedFragmentBinderLayout
import FirBlueprint.Targets.UnifiedFragmentImportAcceptance

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment
open private FirTalos.Concrete.findLocalKind?_of_getLocal from FirTalos.ConcreteStructuredValidation

namespace FirBlueprint.Targets.UnifiedFragment

abbrev Compatible := List.Forall₂ (fun (a e : AbiKind) => a.leanCompatible e = true)

theorem compatibleSelf (ks : List AbiKind) : Compatible ks ks := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih => exact .cons (by cases k <;> rfl) ih

private theorem normalizedCompatible {p sc d ps as es actual ks}
    (rows : DeclarationArgumentsSupported p sc d ps as es actual ks) : Compatible ks es := by
  induction rows with
  | nil => exact .nil
  | erased _ _ eq _ _ ih => exact .cons (by rw [eq]; rfl) ih
  | value _ _ _ typed _ ih => exact .cons typed ih

/-- Each operand instruction contributes one stack element, in source order. -/
inductive OperandTape (locals : LocalKinds) : List Instruction → List AbiKind → Prop where
  | nil : OperandTape locals [] []
  | erased {code ks} (tail : OperandTape locals code ks) :
    OperandTape locals (.i32Const .erased 0 :: code) (.erased :: ks)
  | read {id k code ks} (slot : findLocalKind? locals id = some k) (tail : OperandTape locals code ks) :
    OperandTape locals (.localGet id :: code) (k :: ks)

private theorem OperandTape.ofConstructor {ctx args code kinds} (h : ConstructorArgsCompiled ctx args code kinds) :
    OperandTape ctx.localKinds code kinds := by
  induction h with
  | nil => exact .nil
  | erased _ ih => exact .erased ih
  | fvar read _ ih => exact .read read ih

private theorem OperandTape.ofDeclaration {ctx args code kinds} (h : DeclarationArgsCompiled ctx args code kinds) :
    OperandTape ctx.localKinds code kinds := by
  induction h with
  | nil => exact .nil
  | canonicalErased _ _ ih => exact .erased ih
  | fvar read _ ih => exact .read read ih

inductive CallTyping (program : ImpureProgram) : CallTarget → Signature → Prop where
  | runtime (op : RuntimeOp) : CallTyping program (.runtime op) op.signature
  | named {name d ks r} (found : program.findDecl? name = some d) (ps : declarationParameterKinds? program d = some ks)
      (rs : effectiveDeclarationResultKind? d = some r) : CallTyping program (.declaration name) ⟨ks, #[r]⟩

inductive ValueTyping (program : ImpureProgram) (locals : LocalKinds) : AbiKind → List Instruction → Prop where
  | const32 {k : AbiKind} {n} (width : k.valueType = .i32) : ValueTyping program locals k [.i32Const k n]
  | const64 {k : AbiKind} {n} (width : k.valueType = .i64) : ValueTyping program locals k [.i64Const k n]
  | call {reads args target signature k} (read : OperandTape locals reads args) (sig : CallTyping program target signature)
      (fits : Compatible args signature.params.toList) (one : signature.results = #[k]) :
      ValueTyping program locals k (reads ++ [.call target])

open private abiOfUnified from FirBlueprint.Targets.UnifiedFragmentLowering

/-- The selected let kind is the sole value on the stack after the production
value compiler emits its operand reads and its call or literal instruction. -/
theorem letTyping {ctx : Context} {scope decl declared kind tape}
    (ann : unifiedAbi? decl.type = some declared)
    (admitted : checkLet ctx.program scope declared decl.value = true)
    (selected : supportedLetDeclKind? ctx.program scope decl = some kind)
    (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (compiled : compileLetValue ctx decl = .ok tape) : ValueTyping ctx.program ctx.localKinds kind tape := by
  have abi : abiValueKind? decl.type = some declared := by simp [abiValueKind?, abiOfUnified ann]
  have backend := checkedAbiKind_of_abiValueKind? abi
  simp only [supportedLetDeclKind?, abi] at selected
  cases v : decl.value <;> rw [v] at admitted selected
  case lit lit =>
    have fits : declared.acceptsLiteralInvariant lit = true := by
      by_contra h
      simp [h] at selected
    have eq : tape = compileLiteral declared lit := by
      simpa [compileLetValue, letValueKind, v, backend, AbiKind.acceptsLiteral_of_acceptsLiteralInvariant fits,
        Bind.bind, Except.bind, pure, Except.pure] using compiled.symm
    subst tape
    have kindEq : declared = kind := by simpa [fits] using selected
    subst kind
    cases lit <;> simp only [checkLet, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at admitted
    case nat n =>
      exact .call (reads := []) (args := []) .nil (.runtime (.literal (.nat n) declared)) .nil rfl
    all_goals first | contradiction | (simp [AbiKind.acceptsLiteralInvariant, AbiKind.acceptsLiteral, literalKind] at fits; subst declared; first | exact .const32 rfl | exact .const64 rfl)
  case ctor info args _ =>
    cases hk : args.mapM (supportedArgKind? scope) with
    | none => simp [hk] at selected
    | some kinds =>
      simp [hk] at selected
      obtain ⟨⟨⟨⟨tag, size⟩, fields⟩, refines⟩, rfl⟩ := selected
      obtain ⟨code, known⟩ := align.compileArgs_of_supported hk
      have eq : tape = code ++ [.call (.runtime (.allocCtor info kinds declared))] := by
        simpa [compileLetValue, letValueKind, v, backend, tag, known, Bind.bind, Except.bind,
          pure, Except.pure] using compiled.symm
      rw [eq]
      exact .call (OperandTape.ofConstructor (ConstructorArgsCompiled.ofCompileArgs known))
        (.runtime (.allocCtor info kinds declared)) (compatibleSelf _) rfl
  case oproj idx id _ =>
    cases read : findLocalKind? scope id <;> simp [read] at selected
    have declaredEq : declared = .tobject := by simpa [checkLet] using admitted
    subst declared
    have eq : tape = [.localGet id, .call (.runtime (.objectProj idx .tobject))] := by
      simpa [compileLetValue, letValueKind, v, backend, align read, Bind.bind, Except.bind,
        pure, Except.pure] using compiled.symm
    rw [eq]
    rename_i input
    obtain ⟨⟨allowed, _⟩, equal⟩ := selected
    subst kind
    apply ValueTyping.call (reads := [.localGet id]) (.read (FirTalos.Concrete.findLocalKind?_of_getLocal (align read)) .nil)
      (.runtime (.objectProj idx .tobject)) _ rfl
    exact .cons (by rcases allowed with rfl | rfl <;> rfl) .nil
  case unbox id _ =>
    cases read : findLocalKind? scope id <;> simp [read] at selected
    have eq : tape = [.localGet id, .call (.runtime (.unbox declared))] := by
      simpa [compileLetValue, letValueKind, v, backend, align read, Bind.bind, Except.bind,
        pure, Except.pure] using compiled.symm
    rw [eq]
    rename_i input
    obtain ⟨⟨allowed, _⟩, equal⟩ := selected
    subst kind
    apply ValueTyping.call (reads := [.localGet id]) (.read (FirTalos.Concrete.findLocalKind?_of_getLocal (align read)) .nil)
      (.runtime (.unbox declared)) _ rfl
    exact .cons (by cases input <;> first | rfl | contradiction) .nil
  case box ty id _ =>
    cases hk : unifiedAbi? ty with
    | none => simp [checkLet, hk] at admitted
    | some lane =>
      have typed : abiValueKind? ty = some lane := by simp [abiValueKind?, abiOfUnified hk]
      cases read : findLocalKind? scope id <;> cases upstream : upstreamBoxResultKind? ty <;>
        simp [read, upstream, typed] at selected
      obtain ⟨⟨⟨rfl, _⟩, h⟩, rfl⟩ := selected
      have eq : tape = [.localGet id, .call (.runtime (.box lane (boxResultKind ty declared)))] := by
        simpa [compileLetValue, letValueKind, v, backend, checkedAbiKind_of_abiValueKind? typed,
          align read, Bind.bind, Except.bind, pure, Except.pure] using compiled.symm
      rw [eq]
      exact .call (reads := [.localGet id]) (.read (FirTalos.Concrete.findLocalKind?_of_getLocal (align read)) .nil)
        (.runtime (.box lane (boxResultKind ty declared))) (compatibleSelf _) rfl
  case fap name args _ =>
    simp only [checkLet, Bool.and_eq_true, Bool.not_eq_true'] at admitted
    cases found : ctx.program.findDecl? name with
    | none => simp [found] at admitted
    | some target =>
      cases ps : declarationParameterKinds? ctx.program target with
      | none => simp [found, ps] at admitted
      | some params =>
        cases normal : supportedDeclarationArgumentKinds? ctx.program scope target args with
        | none =>
          cases val : target.value <;> cases res : effectiveDeclarationResultKind? target <;>
            simp [supportedNamedCall, found, val, res, normal] at selected
        | some normalized =>
          obtain ⟨_, _, rows⟩ := DeclarationArgumentsSupported.ofValidation ps normal
          obtain ⟨code, argsCompiled⟩ := rows.compileDeclarationArguments align
          have eq : tape = code ++ [.call (.declaration name)] := by
            simpa [compileLetValue, letValueKind, v, backend, admitted.1, found, argsCompiled,
              Bind.bind, Except.bind, pure, Except.pure] using compiled.symm
          rw [eq]
          have result : effectiveDeclarationResultKind? target = some kind := by
            cases ok : supportedNamedCall ctx.program scope declared name args <;> simp [ok, found] at selected
            exact selected
          exact .call (OperandTape.ofDeclaration (DeclarationArgsCompiled.ofCompileDeclarationArguments argsCompiled))
            (.named found ps result) (normalizedCompatible rows) rfl
  all_goals simp [checkLet] at admitted

/-- The compiler reads all jump arguments before writing any join parameter.
The write sequence is reversed so each operand is popped into its own slot. -/
inductive TransferTyping (locals : LocalKinds) : List Instruction → List Instruction → Prop where
  | nil : TransferTyping locals [] []
  | cons {src dst k e reads writes}
      (read : findLocalKind? locals src = some k) (write : findLocalKind? locals dst = some e)
      (fits : k.leanCompatible e = true) (rest : TransferTyping locals reads writes) :
      TransferTyping locals (.localGet src :: reads) (writes ++ [.localSet dst])

theorem transferTyping {ctx : Context} {scope join params args reads}
    (rows : JumpOperands scope join params args reads)
    (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (slots : ∀ p ∈ params, ∀ k, checkedJoinParamKind join p = .ok k →
      getLocal ctx p.fvarId = .ok (.localGet p.fvarId, k)) :
    TransferTyping ctx.localKinds reads (params.reverse.map (fun p => .localSet p.fvarId)) := by
  induction rows with
  | nil => exact .nil
  | cons param read fit _ ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact .cons (FirTalos.Concrete.findLocalKind?_of_getLocal (align read))
      (FirTalos.Concrete.findLocalKind?_of_getLocal (slots _ (.head _) _ param))
      (AbiKind.leanCompatible_of_refines fit) (ih (fun p hp => slots p (.tail _ hp)))

/-- Body typing records lexical branch targets and the exact stack-neutral
prefixes before each control transfer. -/
inductive BodyTyping (p : ImpureProgram) (locals : LocalKinds) (result : AbiKind) :
    List FVarId → List Instruction → Prop where
  | ret {labels id kind} (slot : findLocalKind? locals id = some kind) (fits : kind.leanCompatible result = true) :
    BodyTyping p locals result labels [.localGet id, .ret]
  | unreachable {labels} : BodyTyping p locals result labels [.unreachable]
  | letBind {labels val k id tail} (value : ValueTyping p locals k val) (write : findLocalKind? locals id = some k)
      (rest : BodyTyping p locals result labels tail) :
    BodyTyping p locals result labels (val ++ [.localSet id] ++ tail)
  | effect {labels id kind op tail} (read : findLocalKind? locals id = some kind)
      (fits : kind.leanCompatible .tobject = true) (signature : op.signature = ⟨#[.tobject], #[]⟩)
      (rest : BodyTyping p locals result labels tail) :
    BodyTyping p locals result labels ([.localGet id, .call (.runtime op)] ++ tail)
  | branch {labels id kind mode info yes no} (slot : findLocalKind? locals id = some kind)
      (modeEq : supportedCaseDiscriminatorMode? kind = some mode)
      (yesBody : BodyTyping p locals result labels yes) (noBody : BodyTyping p locals result labels no) :
    BodyTyping p locals result labels (caseTagTest mode id info ++ [caseTagEq mode, .ifElse yes no])
  | joinPoint {labels label entry dest}
      (start : BodyTyping p locals result (label :: labels) entry) (body : BodyTyping p locals result labels dest) :
    BodyTyping p locals result labels ([.block label entry] ++ dest)
  | jump {labels label reads writes} (visible : label ∈ labels) (args : TransferTyping locals reads writes) :
    BodyTyping p locals result labels (reads ++ writes ++ [.br label])

/-- The order of join bodies changes during lowering. Counts bound the emitted
labels independently of that permutation. -/
def LabelBound (tape : List Instruction) (binders : List FVarId) : Prop :=
  ∀ id, (collectLabels tape).count id ≤ binders.count id

theorem OperandTape.labels {locals tape kinds} (h : OperandTape locals tape kinds) : collectLabels tape = [] := by
  rw [collectLabels_eq_flatMap]
  induction h <;> simp_all [collectLabelsInstruction]

theorem ValueTyping.labels {p locals k tape} (h : ValueTyping p locals k tape) : collectLabels tape = [] := by
  cases h with
  | const32 | const64 => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | call read _ _ _ =>
    have h := read.labels
    rw [collectLabels_eq_flatMap] at h ⊢
    simp [List.flatMap_append, collectLabelsInstruction, h]

theorem TransferTyping.labels {locals reads writes} (h : TransferTyping locals reads writes) :
    collectLabels reads = [] ∧ collectLabels writes = [] := by
  simp only [collectLabels_eq_flatMap]
  induction h <;> simp_all [collectLabelsInstruction, List.flatMap_append]

theorem emptyLabelBound {tape} (h : collectLabels tape = []) (bs : List FVarId) : LabelBound tape bs := by
  intro id
  simp [h]

end FirBlueprint.Targets.UnifiedFragment

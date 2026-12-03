import FirBlueprint.Targets.UnifiedFragmentAcceptance

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open FirBlueprint.Contracts.UnifiedFragment
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment

/-- Each emitted operation has a well-formed semantic signature and an
executable concrete host with exactly its physical parameter and result types. -/
structure RuntimeImportReady (op : RuntimeOp) : Prop where
  wellFormed : op.abiWellFormed = true
  ordinary : op.isClosure = false
  noTarget : op.closureTarget? = none
  noDescriptor : op.closureDescriptor? = none
  host : ∃ f : Wasm.HostFn Host, hostFn? op = some f ∧
    f.params = op.signature.params.toList.map FirTalos.abiKind ∧
    f.results = op.signature.results.toList.map FirTalos.abiKind

private structure Collected (st : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop where
  unique : st.1.toList.Nodup
  ready : ∀ op ∈ st.1, RuntimeImportReady op
  members : ∀ op, st.2.contains op = true ↔ op ∈ st.1

def HasReadyImports (tape : List Instruction) : Prop :=
  ∀ st, Collected st → Collected (tape.foldl collectInstruction st)

theorem HasReadyImports.append {a b} (ha : HasReadyImports a) (hb : HasReadyImports b) :
    HasReadyImports (a ++ b) := fun st h => List.foldl_append .. ▸ hb _ (ha st h)

theorem HasReadyImports.call {op} (ready : RuntimeImportReady op) :
    HasReadyImports [.call (.runtime op)] := by
  intro st h
  simp only [List.foldl_cons, List.foldl_nil, collectInstruction]
  split
  · exact h
  · rename_i missing
    have fresh : op ∉ st.1 := fun mem => missing ((h.members op).mpr mem)
    constructor
    · simp only [Array.toList_push, List.nodup_append]
      exact ⟨h.unique, by simp, fun a ha b hb eq => fresh ((eq.trans (List.mem_singleton.mp hb)) ▸ Array.mem_toList_iff.mp ha)⟩
    · intro other member
      rcases Array.mem_push.mp member with mem | rfl
      · exact h.ready _ mem
      · exact ready
    · intro other
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, h.members, Array.mem_push]
      simp only [beq_iff_eq]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)

theorem HasReadyImports.block {tape} (label : FVarId) (h : HasReadyImports tape) :
    HasReadyImports [.block label tape] := by
  simpa only [HasReadyImports, List.foldl_cons, List.foldl_nil, collectInstruction] using h

theorem HasReadyImports.branch {a b} (ha : HasReadyImports a) (hb : HasReadyImports b) :
    HasReadyImports [.ifElse a b] := by
  intro st h
  simpa only [List.foldl_cons, List.foldl_nil, collectInstruction] using hb _ (ha _ h)

macro "unified_plain_imports" : tactic =>
  `(tactic| (intro st h; simpa only [List.map_nil, compileLiteral, List.foldl_cons, List.foldl_nil, collectInstruction] using h))

private theorem plainArgCode {ctx args tape kinds} (h : ConstructorArgsCompiled ctx args tape kinds) :
    HasReadyImports tape := by
  induction h with
  | nil => unified_plain_imports
  | erased _ ih | fvar _ _ ih => simpa only [HasReadyImports, List.foldl_cons, collectInstruction] using ih

private theorem namedArgCode {ctx args tape kinds} (h : DeclarationArgsCompiled ctx args tape kinds) :
    HasReadyImports tape := by
  induction h with
  | nil => unified_plain_imports
  | canonicalErased _ _ ih | fvar _ _ ih => simpa only [HasReadyImports, List.foldl_cons, collectInstruction] using ih

theorem jumpImports (label : FVarId) {scope decl params args reads} (h : JumpOperands scope decl params args reads) :
    HasReadyImports (reads ++ params.reverse.map (fun p => .localSet p.fvarId) ++ [.br label]) := by
  have readsOk : HasReadyImports reads := by
    induction h with
    | nil => unified_plain_imports
    | cons _ _ _ _ ih => simpa only [HasReadyImports, List.foldl_cons, collectInstruction] using ih
  apply HasReadyImports.append (HasReadyImports.append readsOk ?_)
  · unified_plain_imports
  · generalize params.reverse = ps
    induction ps with
    | nil => unified_plain_imports
    | cons p ps ih => simpa only [List.map_cons, HasReadyImports, List.foldl_cons, collectInstruction] using ih

open private abiOfUnified from FirBlueprint.Targets.UnifiedFragmentLowering

private theorem boxImport {ty input declared precise} (ann : unifiedAbi? ty = some input)
    (scalar : input.isScalar = true) (upstream : upstreamBoxResultKind? ty = some precise)
    (output : declared = .tobject ∨ declared = precise) :
    RuntimeImportReady (.box input (boxResultKind ty declared)) := by
  unfold unifiedAbi? at ann
  split at ann <;> cases ann <;> try contradiction
  all_goals cases upstream; rcases output with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩

private theorem unboxImport {ty k} (ann : unifiedAbi? ty = some k) (scalar : k.isScalar = true) :
    RuntimeImportReady (.unbox k) := by
  unfold unifiedAbi? at ann
  split at ann <;> cases ann <;> first | contradiction | exact ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩

/-- Runtime operations in value code are selected by the production
ABI and operand checks, including the refined result of an explicit box. -/
theorem letImports {ctx : Context} {scope decl declared kind tape}
    (ann : unifiedAbi? decl.type = some declared)
    (admitted : checkLet ctx.program scope declared decl.value = true)
    (selected : supportedLetDeclKind? ctx.program scope decl = some kind)
    (align : ConcreteStructuredValidationLocalsAgree ctx scope)
    (compiled : compileLetValue ctx decl = .ok tape) : HasReadyImports tape := by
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
    cases lit <;> simp only [checkLet, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at admitted
    case nat n =>
      apply HasReadyImports.call
      rcases admitted with rfl | ⟨rfl, _⟩ <;> exact ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩
    all_goals first | contradiction | unified_plain_imports
  case ctor info args _ =>
    cases hk : args.mapM (supportedArgKind? scope) with
    | none => simp [hk] at selected
    | some kinds =>
      simp [hk] at selected
      obtain ⟨⟨⟨⟨tag, size⟩, fields⟩, refines⟩, _⟩ := selected
      obtain ⟨code, known⟩ := align.compileArgs_of_supported hk
      have eq : tape = code ++ [.call (.runtime (.allocCtor info kinds declared))] := by
        simpa [compileLetValue, letValueKind, v, backend, tag, known, Bind.bind, Except.bind,
          pure, Except.pure] using compiled.symm
      rw [eq]
      apply (plainArgCode (ConstructorArgsCompiled.ofCompileArgs known)).append
      apply HasReadyImports.call
      refine ⟨?_, rfl, rfl, rfl, _, rfl, rfl, rfl⟩
      have fs : kinds.all AbiKind.isObjectField = true := by simpa using fields
      simp only [RuntimeOp.abiWellFormed, size.trans (supportedArgumentKinds_size_of_some hk).symm, beq_self_eq_true, fs, refines, Bool.and_self]
  case oproj idx id _ =>
    cases read : findLocalKind? scope id <;> simp [read] at selected
    have declaredEq : declared = .tobject := by simpa [checkLet] using admitted
    subst declared
    have eq : tape = [.localGet id, .call (.runtime (.objectProj idx .tobject))] := by
      simpa [compileLetValue, letValueKind, v, backend, align read, Bind.bind, Except.bind,
        pure, Except.pure] using compiled.symm
    rw [eq]
    exact HasReadyImports.append (a := [.localGet id]) (by unified_plain_imports)
      (.call ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩)
  case unbox id _ =>
    cases read : findLocalKind? scope id <;> simp [read] at selected
    have eq : tape = [.localGet id, .call (.runtime (.unbox declared))] := by
      simpa [compileLetValue, letValueKind, v, backend, align read, Bind.bind, Except.bind,
        pure, Except.pure] using compiled.symm
    rw [eq]
    exact HasReadyImports.append (a := [.localGet id]) (by unified_plain_imports) (.call (unboxImport ann admitted))
  case box ty id _ =>
    cases hk : unifiedAbi? ty with
    | none => simp [checkLet, hk] at admitted
    | some lane =>
      have sc : lane.isScalar = true := by simpa [checkLet, hk] using admitted
      have typed : abiValueKind? ty = some lane := by simp [abiValueKind?, abiOfUnified hk]
      cases read : findLocalKind? scope id <;> cases upstream : upstreamBoxResultKind? ty <;>
        simp [read, upstream, typed] at selected
      obtain ⟨⟨⟨rfl, _⟩, h⟩, rfl⟩ := selected
      have eq : tape = [.localGet id, .call (.runtime (.box lane (boxResultKind ty declared)))] := by
        simpa [compileLetValue, letValueKind, v, backend, checkedAbiKind_of_abiValueKind? typed,
          align read, Bind.bind, Except.bind, pure, Except.pure] using compiled.symm
      rw [eq]
      exact HasReadyImports.append (a := [.localGet id]) (by unified_plain_imports) (.call (boxImport hk sc upstream h))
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
          exact (namedArgCode (DeclarationArgsCompiled.ofCompileDeclarationArguments argsCompiled)).append
            (by unified_plain_imports)
  all_goals simp [checkLet] at admitted

end FirBlueprint.Targets.UnifiedFragment

import Fir.Compiler.LinkCoverage.Batch1

/-!
# A literal that passes admission but exceeds the resident string limit

Both entries are requested. The first returns a byte and the second returns
a string. The byte count is witnessed by induction, so the proof never
materializes the large string. The final theorem tests the inference from
source admission to the internal linking predicate.
-/

namespace Fir.Compiler.LinkCoverageGeneral.StringLimit
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

private def body (ty : Expr) (v : LCNF.LitValue) : LCNF.Code .impure :=
  .let { fvarId := ⟨`x⟩, binderName := `x, type := ty,
         value := .lit v } (.return ⟨`x⟩)

private def decl (name : Name) (ty : Expr) (v : LCNF.LitValue) : LCNF.Decl .impure := {
  name
  levelParams := []
  type := ty
  params := #[{ fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.uint8, borrow := false }]
  value := .code (body ty v)
  inlineAttr? := none }

private def large (s : String) := decl `large LCNF.ImpureType.object (.str s)
private def mainDecl := decl `main LCNF.ImpureType.uint8 (.uint8 1)

def program (s : String) : ImpureProgram := {decls := #[large s, mainDecl]}
def source (s : String) := Spec.Module.ofProgram (program s)

/-- Arbitrary byte counts are attainable even with ASCII alone. -/
theorem byte_lengths (n : Nat) : ∃ s : String, s.toUTF8.data.toList.length = n := by
  suffices ∃ s : String, s.utf8ByteSize = n by
    obtain ⟨s,h⟩ := this
    exact ⟨s, by rw [Array.length_toList]; exact h⟩
  induction n with
  | zero => exact ⟨"", rfl⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s ++ "x", by rw [String.utf8ByteSize_append, h]; rfl⟩

theorem overflow (s : String) (b : Concrete.maxImmediatePayload < s.toUTF8.data.toList.length)
    (ord : Nat) :
    ResidentLiteral.literalFunction ord (.literal (.str s) .object) =
      .error (.metadataOverflow .stringBytes s.toUTF8.data.toList.length) := by
  unfold ResidentLiteral.literalFunction rlitStringFn rlitCheckedByteCount
  simp only [Nat.not_le.mpr b, ↓reduceIte]
  rfl

private theorem nilUnique (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

private theorem consUnique (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

private theorem hyg (name : Name) (ty : Expr) (v : LCNF.LitValue) :
    ImpureHygiene.declHygienic (decl name ty v) = true ↔
    ImpureHygiene.exprScoped [⟨`u⟩] ty = true := by
  have hu : ImpureHygiene.exprScoped [⟨`u⟩] LCNF.ImpureType.uint8 = true := by decide +kernel
  simp [hu, ImpureHygiene.declHygienic, decl, body, ImpureHygiene.paramIds,
    ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, consUnique, nilUnique,
    ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped] <;> decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1000000 in
/-- Admission does not inspect the number of bytes of the literal. -/
theorem admission {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi)) (s : String) :
    Accepted (source s) `main ∧ (binaryBackend lookup).Supported (source s).program #[`main, `large] := by
  have hMod : Spec.checkModule .bits32 (source s) = true := by
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC (program s) = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by rfl, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']; simp [program, large, mainDecl, hyg] <;> decide +kernel
      · rw [Array.all_eq_true']; intro d hd
        simp only [program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          simp only [Spec.Check.declaration, mainDecl, large, decl, body, Spec.Check.code]
        all_goals rfl'
    simp only [Spec.checkModule, source, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']; intro d hd
    simp only [program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> rfl'
  have hAcc : Accepted (source s) `main := by
    refine ⟨?_, ?_⟩
    · unfold Spec.checkTier1Wide
      cases h1 : Spec.checkTier1Closures .bits32 (source s) `main with
      | ok _ => rfl
      | error _ =>
          simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hCert : (Spec.RC.certifyClosures true .bits32 (source s) `main).isOk = true := by
            rfl'
          cases hC1 : Spec.RC.certifyClosures true .bits32 (source s) `main with
          | ok _ => rfl
          | error _ => simp [hC1, Except.isOk, Except.toBool] at hCert
    · apply Unrefined.unrefined_of_program
      intro d hd p hp
      simp only [source, Spec.Module.ofProgram, program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;>
        simp only [mainDecl, large, decl, List.mem_toArray, List.mem_singleton] at hp <;> subst p <;> rfl
  have hWasmSup : WasmSupported (program s) := by
    unfold WasmSupported supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    case refine_2 =>
      simp only [closureFlowSafeProgram, Array.all_eq_true', program, List.mem_toArray,
        List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, mainDecl, large, decl, body, closureFlowSafeCode]
      constructor <;> rfl'
    case refine_3 =>
      simp only [reuseCapacitySafeProgram, Array.all_eq_true', program, List.mem_toArray,
        List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, and_true, mainDecl, large, decl, body, reuseCapacitySafeCode, reuseCapacityLetFacts?]
    rw [Array.all_eq_true']; intro d hd
    simp only [program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      simp only [large, mainDecl, supportedDecl, Bool.and_eq_true, hyg] <;> refine ⟨by decide +kernel, ?_⟩
    · have pars : addSupportedDeclarationParams? (program s) (large s) = some [(⟨`u⟩, .uint8)] := by rfl'
      unfold large at pars
      rw [pars]
      simp only [decl, body, supportedCode, supportedCodeWithJoins]
      exact ⟨⟨⟨by rfl', by rfl'⟩, by rfl'⟩, by rfl'⟩
    · have pars : addSupportedDeclarationParams? (program s) mainDecl = some [(⟨`u⟩, .uint8)] := by rfl'
      unfold mainDecl at pars
      rw [pars]
      simp only [decl, body, supportedCode, supportedCodeWithJoins]
      exact ⟨⟨⟨by rfl', by rfl'⟩, by rfl'⟩, by rfl'⟩
  refine ⟨hAcc, ⟨validated_of_supported hWasmSup, by decide +kernel, ?_⟩, ?_⟩
  · intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨mainDecl, by simp [source, Spec.Module.ofProgram, program], rfl, _, rfl⟩
    · exact ⟨large s, by simp [source, Spec.Module.ofProgram, program], rfl, _, rfl⟩
  · intro d hd a hv
    simp only [source, Spec.Module.ofProgram, program, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> cases hv

def fn (name : Name) (kind : AbiKind) (i : Instruction) : Function :=
    { name, params := #[(⟨`u⟩, .uint8)], results := #[kind], locals := #[(⟨`x⟩, kind)],
      body := [i, .localSet ⟨`x⟩, .localGet ⟨`x⟩, .ret] }

def op (s : String) : RuntimeOp := .literal (.str s) .object
def big (s : String) := fn `large .object (.call (.runtime (op s)))
def small := fn `main .uint8 (.i32Const .uint8 1)

private theorem lowerLit (s : String) (nm : Name) (ty : Expr) (value : LCNF.LitValue)
    (kind : AbiKind) (i : Instruction)
    (hk : letValueKind { fvarId := ⟨`x⟩, binderName := `x, type := ty, value := .lit value } = .ok kind)
    (hi : ∀ ctx, compileLetValue ctx
      { fvarId := ⟨`x⟩, binderName := `x, type := ty, value := .lit value } = .ok [i])
    (ht : effectiveDeclarationResultKind? (decl nm ty value) = some kind) :
    lowerDeclWithClosureCandidates (program s) #[] none (decl nm ty value) =
      .ok (some (fn nm kind i)) := by
  have c : compileCode (Fir.Wasm.Context.mk (program s) [(⟨`u⟩,.uint8), (⟨`x⟩,kind)] [] #[] none)
      (body ty value) = .ok (fn nm kind i).body :=
    compileCode_let (valueCode := [i]) (restCode := [.localGet ⟨`x⟩, .ret]) (hi _)
      (compileCode_return (kind := kind) rfl)
  have hp : addDeclarationParams (program s) (decl nm ty value) = .ok [(⟨`u⟩,.uint8)] := by rfl'
  have hc : collectLocals [] (body ty value) = .ok [(⟨`x⟩,kind)] := by
    simp only [body, collectLocals, collectLocalKindInsertions, hk]; rfl'
  have hr : refineNamedCallLocalKinds (program s) [(⟨`x⟩,kind)] (body ty value) =
      .ok [(⟨`x⟩,kind)] := by
    simp only [body, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
      effectiveLetValueKind, hk]; rfl'
  unfold lowerDeclWithClosureCandidates
  rw [show (decl nm ty value).value = .code (body ty value) from rfl, hp]
  simp only [hc, hr, ht, Bind.bind, Except.bind, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, c]
  rfl'

private theorem lowerLarge (s : String) :
    lowerDeclWithClosureCandidates (program s) #[] none (large s) = .ok (some (big s)) :=
  lowerLit s `large LCNF.ImpureType.object (.str s) .object (.call (.runtime (op s)))
    rfl (fun _ => rfl) rfl

private theorem lowerSmall (s : String) :
    lowerDeclWithClosureCandidates (program s) #[] none mainDecl = .ok (some small) :=
  lowerLit s `main LCNF.ImpureType.uint8 (.uint8 1) .uint8 (.i32Const .uint8 1)
    rfl (fun _ => rfl) rfl

def rawSource (s : String) : Fir.Wasm.Module :=
  { functions := #[big s, small]
    imports := #[runtimeImport 0 (op s)]
    runtimeOperations := #[op s]
    exports := #[`large, `main]
    initializers := #[] }

/-- Lowering retains the literal in the runtime table, with a precise object result. -/
theorem rawEq (s : String) {raw : Fir.Wasm.Module}
    (low : Fir.Wasm.lower (program s) = .ok raw) : raw = rawSource s := by
  obtain ⟨declared, externals, rows, ext, _, _, eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  have cache : cachedDeclarationNames (program s) = #[] := by
    simp [cachedDeclarationNames, isCachedConstantDecl, program, mainDecl, large, decl, body,
      collectCachedCallsCode]
  have two : (program s).decls = [large s, mainDecl].toArray := rfl
  dsimp only [Option.map, Option.getD] at rows eq
  rw [cache, two, List.filterMapM_toArray] at rows
  simp only [List.filterMapM_cons, List.filterMapM_nil, lowerLarge, lowerSmall, Bind.bind, Except.bind,
    pure, Except.pure, Functor.map, Except.map, Except.ok.injEq] at rows
  have ext' : externals = #[] := Except.ok.inj ext.symm
  subst externals
  subst declared
  have empty : applyFunctions (program s) (program s).decls #[big s,small] = #[] := by
    simp [applyFunctions, big, small, fn, Instruction.applyCountCode, Instruction.applyCount, Array.range]
  have ops : collectRuntimeOps #[big s,small] = #[op s] := by
    simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, big, small, fn, collectRuntimeOpsFrom.collectInstruction,
      Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [eq, loweredModule, empty, Array.append_empty, ops, cache]
  rfl'

/-- In particular, even a successful lowering of an accepted and supported
source need not satisfy the core premise used by the resident linking proof. -/
theorem obstruction {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi)) :
    ∃ (m : Spec.Module) (entry : Name) (entries : Array Name) (raw : Fir.Wasm.Module),
      Accepted m entry ∧ (binaryBackend lookup).Supported m.program entries ∧ entry ∈ entries ∧
      Fir.Wasm.lower m.program = .ok raw ∧ ¬CoreLinkableModule raw := by
  obtain ⟨s,h⟩ := byte_lengths (Concrete.maxImmediatePayload + 1)
  obtain ⟨acc,sup⟩ := admission lookup s
  obtain ⟨raw,low⟩ := lower_ok_of_validated sup.1.1
  refine ⟨_,_,_,_,acc,sup,by simp,low,?_⟩
  intro good
  rw [rawEq s low] at good
  have ok := (good.1 (op s) (by simp [rawSource])).2
  unfold op at ok
  rw [overflow s (by omega)] at ok
  cases ok

end Fir.Compiler.LinkCoverageGeneral.StringLimit

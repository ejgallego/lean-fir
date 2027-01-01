import Fir.Compiler.LinkCoverage.Batch1

/-!
# Natural literals and the wasm32 allocation limit

A single requested entry can return a natural literal whose limb count is
encodable but whose resident allocation size is not. All large values stay
symbolic. The proof uses the real limb decomposition and builder checks.
-/

namespace Fir.Compiler.LinkCoverageGeneral.NatLimit
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

/-- Each positive limb count occurs above the immediate range. -/
theorem limb_counts (k : Nat) :
    ∃ n, Concrete.maxImmediatePayload < n ∧ (Concrete.naturalLimbs n).length = k + 1 := by
  induction k with
  | zero =>
    refine ⟨Concrete.maxImmediatePayload + 1, Nat.lt_succ_self _, ?_⟩
    rw [Concrete.naturalLimbs, dite_eq_left (by decide)]
    rfl
  | succ k ih =>
    obtain ⟨n, big, count⟩ := ih
    have pos : 0 < UInt64.size := by decide
    have ge : UInt64.size ≤ n * UInt64.size := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨n * UInt64.size, Nat.lt_of_lt_of_le big (Nat.le_mul_of_pos_right _ pos), ?_⟩
    rw [Concrete.naturalLimbs, dite_eq_right (Nat.not_lt.mpr ge), Nat.mul_div_cancel _ pos,
      List.length_cons, count]

/-- First count whose aligned allocation reaches 2^32 bytes. -/
def firstOverflow : Nat := (UInt32.size - Concrete.headerBytes) / Concrete.naturalLimbBytes

/-- The count field is checked before the byte allocation. -/
def builderError (limbs : Nat) : ResidentLiteral.LinkError :=
  if limbs < UInt32.size then
    .metadataOverflow "natural allocation bytes"
      (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * limbs))
  else
    .metadataOverflow "natural literal limb count" limbs

theorem overflowAt (n : Nat) (big : Concrete.maxImmediatePayload < n)
    (over : firstOverflow ≤ (Concrete.naturalLimbs n).length) (ord : Nat) :
    ResidentLiteral.literalFunction ord (.literal (.nat n) .tobject) =
      .error (builderError (Concrete.naturalLimbs n).length) := by
  have supported : ResidentLiteral.isNaturalLiteral (.literal (.nat n) .tobject) = true := by
    simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isBigNatural, big]
  have spill : ¬Concrete.align8
      (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs n).length) <
        UInt32.size := by
    change 536870908 ≤ _ at over
    change ¬((32 + 8 * (Concrete.naturalLimbs n).length + 7) / 8) * 8 < 4294967296
    omega
  unfold ResidentLiteral.literalFunction rlitNaturalFn
  by_cases count : (Concrete.naturalLimbs n).length < UInt32.size <;>
    simp only [supported, ↓reduceIte, Nat.not_le.mpr big, rlitCheckedWord, count, spill,
      builderError] <;> rfl'

theorem overflow (n : Nat) (big : Concrete.maxImmediatePayload < n)
    (count : (Concrete.naturalLimbs n).length = firstOverflow) (ord : Nat) :
    ResidentLiteral.literalFunction ord (.literal (.nat n) .tobject) =
      .error (.metadataOverflow "natural allocation bytes" UInt32.size) := by
  rw [overflowAt n big (Nat.le_of_eq count.symm), count]
  rfl

private def code (n : Nat) : LCNF.Code .impure :=
  .let { fvarId := ⟨`x⟩, binderName := `x, type := LCNF.ImpureType.tobject,
         value := .lit (.nat n) } (.return ⟨`x⟩)

private def mainDecl (n : Nat) : LCNF.Decl .impure := {
  name := `main
  levelParams := []
  type := LCNF.ImpureType.tobject
  params := #[{ fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.uint8, borrow := false }]
  value := .code (code n)
  inlineAttr? := none }

def program (n : Nat) : ImpureProgram := {decls := #[mainDecl n]}
def source (n : Nat) := Spec.Module.ofProgram (program n)

private theorem nilUnique (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

private theorem consUnique (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

private theorem hyg (n : Nat) : ImpureHygiene.declHygienic (mainDecl n) = true := by
  simp [ImpureHygiene.declHygienic, mainDecl, code, ImpureHygiene.paramIds,
    ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, consUnique, nilUnique,
    ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped] <;> decide +kernel

open Lean Elab Command in
local elab "nat_priv " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

nat_priv Fir.LeanIR.Spec.Ownership.Body Fir.LeanIR.Spec.RC.checkLet as rcCheckLet

/-- Specialize the literal check together with its dependent ownership proof. -/
private theorem applyLiteral {α : Type} {n : Nat} {m : Spec.Module} {Γ : Spec.RC.Context}
    {d : LCNF.LetDecl .impure}
    (big : Concrete.maxImmediatePayload < n)
    (leaf : (t : ImpureType) → Spec.RC.Atomic .bits32 m Γ d t → α)
    (pr : Spec.RC.Atomic .bits32 m Γ d (Spec.RC.literalType .bits32 (.nat n))) :
    leaf (Spec.RC.literalType .bits32 (.nat n)) pr =
      leaf .object (by
        have he : Spec.RC.literalType .bits32 (.nat n) = .object := ite_eq_right (Nat.not_le.mpr big)
        rw [← he]; exact @pr) := by
  have he : Spec.RC.literalType .bits32 (.nat n) = .object := ite_eq_right (Nat.not_le.mpr big)
  suffices ∀ t, t = .object → ∀ p q, leaf t p = leaf .object q from this _ he _ _
  rintro t rfl p q
  rfl

set_option maxHeartbeats 480000 in
private theorem body_ok (n : Nat) (big : Concrete.maxImmediatePayload < n) :
    (Spec.RC.runClosures false true false .bits32 (source n) [`main] .tobject
      (Spec.RC.parameters (mainDecl n).params.toList) (code n)
      (Spec.RC.paramFacts (mainDecl n).params.toList)).isOk = true := by
  let run := Spec.RC.runCodeCheck (mode := ⟨true,false,true,false,false,false⟩) true
    .bits32 (source n) [`main] .tobject (Spec.RC.parameters (mainDecl n).params.toList)
    (code n) (Spec.RC.paramFacts (mainDecl n).params.toList)
  have ok : run.isOk = true := by
    simp only [run, Spec.RC.runCodeCheck, code, Spec.RC.checkCode, Spec.RC.checkStep]
    unfold rcCheckLet
    simp (config := {zeta := false, beta := false}) only [applyLiteral big]
    rfl'
  unfold Spec.RC.runClosures
  cases h : run with
  | ok _ => unfold run at h; rw [h]; rfl
  | error _ => simp [h, Except.isOk, Except.toBool] at ok

set_option maxRecDepth 3500 in
set_option maxHeartbeats 600000 in
theorem admission {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi)) (n : Nat)
    (big : Concrete.maxImmediatePayload < n) :
    Accepted (source n) `main ∧ (binaryBackend lookup).Supported (source n).program #[`main] := by
  have gt : ¬ n ≤ WordSize.bits32.maxTaggedPayload := Nat.not_le.mpr big
  have typ : Spec.checkTypedImpureProgram .bits32 .leanC (program n) = true := by
    simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
    refine ⟨⟨by rfl, ?_⟩, ?_⟩
    · simp [program, hyg]
    · simp only [Array.all_eq_true', program, List.mem_toArray, List.mem_singleton, forall_eq]
      change (Spec.Check.code {
        arch := .bits32, limits := .leanC, program := program n,
        result := .tobject, vars := [(⟨`u⟩, .scalar .uint8)] } (code n)).isOk = true
      simp only [code, Spec.Check.code, Spec.Check.letDecl, Spec.Check.produced, gt, ↓reduceIte]
      rfl'
  have mod : Spec.checkModule .bits32 (source n) = true := by
    simp only [Spec.checkModule, source, Spec.Module.ofProgram, typ,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rfl'
  have acc : Accepted (source n) `main := by
    refine ⟨?_, ?_⟩
    · unfold Spec.checkTier1Wide
      cases h1 : Spec.checkTier1Closures .bits32 (source n) `main with
      | ok _ => rfl
      | error _ =>
          simp only [mod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have cert : (Spec.RC.certifyClosures true .bits32 (source n) `main).isOk = true := by
            have reach : Spec.RC.closureNames (source n) false [`main] = (false, [`main]) := by
              have empty : Spec.RC.bodyUses (source n) `main = [] := by
                change Spec.RC.uses (code n) = []
                simp only [code, Spec.RC.uses]
                rfl'
              simp [Spec.RC.closureNames, Spec.RC.reachClosures, empty, Spec.RC.applies]
            have split : Spec.RC.splitLending true (source n) [`main] = ([`main], []) := by rfl'
            have single : (Spec.RC.checkDeclClosures true false .bits32 (source n)
                [`main] `main).isOk = true := by
              have c := body_ok n big
              conv => lhs; arg 1; whnf
              cases H : Spec.RC.runClosures false true false .bits32 (source n) [`main] .tobject
                  (Spec.RC.parameters (mainDecl n).params.toList) (code n)
                  (Spec.RC.paramFacts (mainDecl n).params.toList) with
              | ok _ => erw [H]; rfl
              | error _ => simp [H, Except.isOk, Except.toBool] at c
            unfold Spec.RC.certifyClosures
            cases H : Spec.RC.checkDeclClosures true false .bits32 (source n) [`main] `main with
            | ok _ =>
              rw [reach]
              dsimp only
              rw [split]
              dsimp only
              rw [Spec.RC.checkAllClosures, H]
              rfl'
            | error _ => simp [H, Except.isOk, Except.toBool] at single
          cases hC : Spec.RC.certifyClosures true .bits32 (source n) `main with
          | ok _ => rfl
          | error _ => simp [hC, Except.isOk, Except.toBool] at cert
    · apply Unrefined.unrefined_of_program
      intro d hd p hp
      simp only [source, Spec.Module.ofProgram, program, List.mem_toArray, List.mem_singleton] at hd
      subst d
      simp only [mainDecl, List.mem_toArray, List.mem_singleton] at hp
      subst p
      rfl
  have sup : WasmSupported (program n) := by
    unfold WasmSupported supportedProgram
    simp only [Bool.and_eq_true, Array.all_eq_true', program, List.mem_toArray, List.mem_singleton,
      forall_eq, supportedDecl]
    refine ⟨⟨⟨hyg _, ?_⟩, ?_⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · change (declarationParameterIdsUnique (mainDecl 0) = true ∧ (applyArity? `main == none) = true) ∧
          abiTypeKnown LCNF.ImpureType.tobject = true
        decide +kernel
      have pars : addSupportedDeclarationParams? (program n) (mainDecl n) = some [(⟨`u⟩, .uint8)] := by rfl'
      unfold program at pars
      rw [pars]
      simp only [mainDecl, code, supportedCode, supportedCodeWithJoins]
      rfl'
    · simp only [closureFlowSafeProgram, Array.all_eq_true', List.mem_toArray, List.mem_singleton,
        forall_eq, mainDecl, code, closureFlowSafeCode]
      rfl'
    · simp only [reuseCapacitySafeProgram, Array.all_eq_true', List.mem_toArray, List.mem_singleton,
        forall_eq, mainDecl, code, reuseCapacitySafeCode, reuseCapacityLetFacts?]
  refine ⟨acc, ⟨sup, by decide +kernel, ?_⟩, ?_⟩
  · intro e he
    simp only [List.mem_toArray, List.mem_singleton] at he
    subst e
    exact ⟨mainDecl n, by simp [source, Spec.Module.ofProgram, program], rfl, _, rfl⟩
  · intro d hd a hv
    simp only [source, Spec.Module.ofProgram, program, List.mem_toArray, List.mem_singleton] at hd
    subst d
    cases hv

def op (n : Nat) : RuntimeOp := .literal (.nat n) .tobject

def fn (n : Nat) : Function :=
  { name := `main, params := #[(⟨`u⟩, .uint8)], results := #[.tobject], locals := #[(⟨`x⟩, .tobject)],
    body := [.call (.runtime (op n)), .localSet ⟨`x⟩, .localGet ⟨`x⟩, .ret] }

private theorem declared (n : Nat) :
    lowerDeclWithClosureCandidates (program n) #[] none (mainDecl n) = .ok (some (fn n)) := by
  have c : compileCode (Fir.Wasm.Context.mk (program n) [(⟨`u⟩,.uint8), (⟨`x⟩,.tobject)] [] #[] none)
      (code n) = .ok (fn n).body :=
    compileCode_let (valueCode := [.call (.runtime (op n))]) (restCode := [.localGet ⟨`x⟩, .ret]) rfl
      (compileCode_return (kind := .tobject) rfl)
  have hp : addDeclarationParams (program n) (mainDecl n) = .ok [(⟨`u⟩,.uint8)] := by rfl'
  have hc : collectLocals [] (code n) = .ok [(⟨`x⟩,.tobject)] := by
    simp only [code, collectLocals, collectLocalKindInsertions]
    rfl'
  have hr : refineNamedCallLocalKinds (program n) [(⟨`x⟩,.tobject)] (code n) =
      .ok [(⟨`x⟩,.tobject)] := by
    simp only [code, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates]
    rfl'
  have ht : effectiveDeclarationResultKind? (mainDecl n) = some .tobject := rfl
  unfold lowerDeclWithClosureCandidates
  rw [show (mainDecl n).value = .code (code n) from rfl, hp]
  simp only [hc, hr, ht, Bind.bind, Except.bind, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, c]
  rfl'

def rawSource (n : Nat) : Fir.Wasm.Module :=
  { functions := #[fn n]
    imports := #[runtimeImport 0 (op n)]
    runtimeOperations := #[op n]
    exports := #[`main]
    initializers := #[] }

theorem rawEq (n : Nat) {raw : Fir.Wasm.Module}
    (low : Fir.Wasm.lower (program n) = .ok raw) : raw = rawSource n := by
  obtain ⟨decls, externals, rows, ext, _, _, eq⟩ := lowerWithClosureTargetFilter_ok_iff.mp low
  have cache : cachedDeclarationNames (program n) = #[] := by
    simp [cachedDeclarationNames, isCachedConstantDecl, program, mainDecl, code,
      collectCachedCallsCode]
  have one : (program n).decls = [mainDecl n].toArray := rfl
  dsimp only [Option.map, Option.getD] at rows eq
  rw [cache, one, List.filterMapM_toArray] at rows
  simp only [List.filterMapM_cons, List.filterMapM_nil, declared, Bind.bind, Except.bind,
    pure, Except.pure, Functor.map, Except.map, Except.ok.injEq] at rows
  have noExt : externals = #[] := Except.ok.inj ext.symm
  subst externals
  subst decls
  have empty : applyFunctions (program n) (program n).decls #[fn n] = #[] := by
    simp [applyFunctions, fn, Instruction.applyCountCode, Instruction.applyCount, Array.range]
  have ops : collectRuntimeOps #[fn n] = #[op n] := by
    simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
      List.foldl_cons, List.foldl_nil, fn, collectRuntimeOpsFrom.collectInstruction,
      Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [eq, loweredModule, empty, Array.append_empty, ops, cache]
  rfl'

theorem operations (n : Nat) {raw : Fir.Wasm.Module}
    (low : Fir.Wasm.lower (program n) = .ok raw) : raw.runtimeOperations = #[op n] := by
  rw [rawEq n low]; rfl

/-- Only one declaration, one entry and one runtime operation. -/
theorem obstruction {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi)) :
    ∃ (n : Nat) (raw : Fir.Wasm.Module),
      (Concrete.naturalLimbs n).length = firstOverflow ∧
      Accepted (source n) `main ∧ (binaryBackend lookup).Supported (program n) #[`main] ∧
      Fir.Wasm.lower (program n) = .ok raw ∧ raw.runtimeOperations = #[op n] ∧
      ¬CoreLinkableModule raw := by
  obtain ⟨n, big, count⟩ := limb_counts (firstOverflow - 1)
  have size : (Concrete.naturalLimbs n).length = firstOverflow := count
  obtain ⟨acc,sup⟩ := admission lookup n big
  obtain ⟨raw,low⟩ := lower_ok_of_supported sup.1.1
  refine ⟨n, raw, size, acc, sup, low, operations n low, ?_⟩
  intro good
  have ok := (good.1 (op n) (by rw [operations n low]; simp)).2
  unfold op at ok
  rw [overflow n big size] at ok
  cases ok

end Fir.Compiler.LinkCoverageGeneral.NatLimit

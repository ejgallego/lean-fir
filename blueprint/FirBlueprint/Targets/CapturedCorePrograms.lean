import Fir.Compiler.LCNF.Reify
import FirBlueprint.Targets.CoreFragmentUniversal

/-!
# CoreFragment checks on captured Lean source

The reifier kernel-checks and reads back the compiler's final impure declarations.
The fragment checks below apply to those exact declarations. The arithmetic
and length captures contain explicit decrements. The option-to-pair capture
stays within the structural fragment and uses the compiler's narrower
`obj` annotation for the allocated pair. The option-to-natural capture uses
only the object-family annotations covered by the universal theorem.
-/

open Lean Lean.Compiler Elab Command
open Fir.LeanIR Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment FirBlueprint.Targets.CoreFragment

namespace FirBlueprint.Targets.CapturedCorePrograms

def sourceAffineNat (a b : @& Nat) : Nat := (a + b) + (a + 1)

@[noinline] def sourceMkProduct (a b : Nat) : Nat × Nat := (a, b)

def sourceOptionPair (option : @& Option Nat) (fallback : Nat) : Nat × Nat :=
  match option with
  | none => sourceMkProduct fallback (fallback + fallback)
  | some n => sourceMkProduct fallback (n + n)

def sourceRecursiveLength (xs : @& List Nat) : Nat :=
  match xs with
  | [] => 0
  | _ :: tail => sourceRecursiveLength tail + 1

@[noinline] def sourceTwiceNat (a : @& Nat) : Nat := a + a

def sourceOptionDouble (option : @& Option Nat) (fallback : @& Nat) : Nat :=
  match option with
  | none => sourceTwiceNat fallback
  | some n => sourceTwiceNat n

run_cmd do
  for (entry, program, declarations) in #[
      (``sourceAffineNat, `capturedAffineNat, #[(``sourceAffineNat, `affineDecl)]),
      (``sourceOptionPair, `capturedOptionPair,
        #[(``sourceOptionPair, `optionPairDecl), (``sourceMkProduct, `makePairDecl)]),
      (``sourceRecursiveLength, `capturedRecursiveLength,
        #[(``sourceRecursiveLength, `recursiveLengthDecl)]),
      (``sourceOptionDouble, `capturedOptionDouble,
        #[(``sourceOptionDouble, `optionDoubleDecl), (``sourceTwiceNat, `doubleDecl),
          (``Nat.add, `doubleAddDecl)])] do
    let qualify := (`FirBlueprint.Targets.CapturedCorePrograms ++ ·)
    let artifact ← liftCoreM <| withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry
    let program := qualify program
    let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact program artifact
    for (name, declaration) in declarations do
      liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations program name (qualify declaration)
    addDeclarationRangesFromSyntax program (← getRef)

-- Name rendering has a partial ASCII fast path. To prove export uniqueness
-- in the kernel, use the last character of the unescaped leaf.
private def lastNameChar (s : String) : Option Char :=
  (s.toList.reverse.filter (· != '»')).head?

private theorem lastNameChar_append (stem s : String) (letter : Char)
    (last : lastNameChar s = some letter) : lastNameChar (stem ++ s) = some letter := by
  unfold lastNameChar at last ⊢
  rw [String.toList_append, List.reverse_append, List.filter_append]
  cases chars : (s.toList.reverse.filter (· != '»')) with
  | nil => simp [chars] at last
  | cons head tail => simpa [chars] using last

private theorem renderedLast (pre : Name) (s : String) (letter : Char)
    (leaf : lastNameChar s = some letter) :
    lastNameChar (Name.str pre s).toString = some letter := by
  have escaped : lastNameChar ((Name.escapePart s false).getD s) = some letter := by
    have wrap : lastNameChar ("«" ++ s ++ "»") = some letter := by
      unfold lastNameChar
      rw [String.toList_append, List.reverse_append, List.filter_append]
      change lastNameChar ("«" ++ s) = some letter
      exact lastNameChar_append _ _ _ leaf
    unfold Name.escapePart
    split
    · split
      · exact leaf
      · split
        · exact leaf
        · exact wrap
    · exact wrap
  have rendered (flag : Bool) :
      lastNameChar (Name.toStringWithSep "." flag (.str pre s) (fun _ => false)) = some letter := by
    have part : lastNameChar (if flag then (Name.escapePart s false).getD s else s) = some letter := by
      cases flag
      · exact leaf
      · exact escaped
    by_cases empty : pre = .anonymous
    · subst pre
      rw [Name.toStringWithSep.eq_2]
      exact part
    · rw [Name.toStringWithSep.eq_4 _ _ _ _ _ (by simpa using empty)]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact lastNameChar_append _ _ _ part
  unfold Name.toString Name.toStringWithToken
  exact rendered _

private theorem pairExportsUnique :
    [(``sourceOptionPair).toString, (``sourceMkProduct).toString].Nodup := by
  simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true]
  intro equal
  have left := renderedLast `FirBlueprint.Targets.CapturedCorePrograms "sourceOptionPair" 'r' rfl
  have right := renderedLast `FirBlueprint.Targets.CapturedCorePrograms "sourceMkProduct" 't' rfl
  have different : (some 'r' : Option Char) ≠ some 't' := by decide
  exact different (left.symm.trans ((congrArg lastNameChar equal).trans right))

private theorem doubleExportsUnique :
    [(``sourceOptionDouble).toString, (``sourceTwiceNat).toString].Nodup := by
  simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true]
  intro equal
  have left := renderedLast `FirBlueprint.Targets.CapturedCorePrograms "sourceOptionDouble" 'e' rfl
  have right := renderedLast `FirBlueprint.Targets.CapturedCorePrograms "sourceTwiceNat" 't' rfl
  have different : (some 'e' : Option Char) ≠ some 't' := by decide
  exact different (left.symm.trans ((congrArg lastNameChar equal).trans right))

-- The borrowed arguments survive all three calls, but the first two sums
-- are owned temporaries. The final addition is followed by two decrements.
theorem capturedAffineNat_rejected : ¬ CoreProgram capturedAffineNat ``sourceAffineNat := by
  decide +kernel

theorem capturedAffineNat_noncanonical : ¬ CanonicalCoreProgram capturedAffineNat := by
  decide +kernel

-- The two case arms call the same constructor helper. The code is
-- in the structural fragment, but the pair result is annotated `obj`.
theorem capturedOptionPair_core : CoreProgram capturedOptionPair ``sourceOptionPair := by
  refine ⟨by unfold Program.NamesUnique; decide +kernel, pairExportsUnique, rfl, ?_⟩
  intro decl member
  change decl ∈ [optionPairDecl, makePairDecl, capturedOptionPair.decls[2]] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with head | helper | extern
  all_goals subst decl; decide +kernel

theorem capturedOptionPair_noncanonical : ¬ CanonicalCoreProgram capturedOptionPair := by
  decide +kernel

-- The cons arm projects the tail and calls itself. The Nat.add call
-- borrows the recursive result, which is decremented before the return.
theorem capturedRecursiveLength_rejected :
    ¬ CoreProgram capturedRecursiveLength ``sourceRecursiveLength := by
  decide +kernel

theorem capturedRecursiveLength_noncanonical : ¬ CanonicalCoreProgram capturedRecursiveLength := by
  decide +kernel

theorem capturedOptionDouble_core : CoreProgram capturedOptionDouble ``sourceOptionDouble := by
  refine ⟨by unfold Program.NamesUnique; decide +kernel, doubleExportsUnique, rfl, ?_⟩
  intro decl member
  change decl ∈ [optionDoubleDecl, doubleDecl, capturedOptionDouble.decls[2]] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with head | helper | extern
  all_goals subst decl; decide +kernel

theorem capturedOptionDouble_canonical : CanonicalCoreProgram capturedOptionDouble := by
  decide +kernel

/-- Production lowering, validation, adaptation and host resolution for the
captured option match and the non-inlined arithmetic helper. -/
theorem capturedOptionDouble_acceptance :
    capturedOptionDouble.NamesUnique ∧ capturedOptionDouble.ImpureHygienic ∧
    WasmSupported capturedOptionDouble ∧ cachedDeclarationNames capturedOptionDouble = #[] ∧
    ∃ symbolic target hosts,
      lowerSupported capturedOptionDouble = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts :=
  coreFragmentCompilerAcceptance capturedOptionDouble_core capturedOptionDouble_canonical

/-- The immediate tag for `none` or the tag and decoded field for `some`. -/
inductive EncodedNatOption (runtime : RuntimeState) : Value → Option Nat → Prop where
  | none : EncodedNatOption runtime (.object (.tagged 0)) none
  | some (tag : getTag runtime input = .ok 1) (field : getObjectField runtime input 0 = .ok value)
      (natural : NatArgument runtime value n) : EncodedNatOption runtime input (some n)

open private codeOf evalOne evalTwo from FirBlueprint.Targets.CoreFragmentPreservation

private theorem doubleSourceBody {runtime : RuntimeState} {value : Value} {n : Nat}
    (natural : NatArgument runtime value n) :
    CoreExecutionBudget capturedOptionDouble runtime [(doubleDecl.params[0].fvarId, value)]
      (codeOf doubleDecl) (NatFragment.additionRuntime runtime value value (n + n))
      (literal runtime (.nat (n + n))).2 (naturalAllocationBytes (n + n)) := by
  exact .add (target := doubleAddDecl) rfl (evalTwo rfl rfl) doubleAddDecl.findDecl rfl rfl
    natural natural (.ret (lookup_bind_self ..))

private theorem optionDoubleSourceBody {runtime : RuntimeState} {input fallbackValue : Value}
    {option : Option Nat} {fallback : Nat} (encoded : EncodedNatOption runtime input option)
    (fallbackNat : NatArgument runtime fallbackValue fallback) :
    ∃ operand, NatArgument runtime operand (option.getD fallback) ∧
      CoreExecutionBudget capturedOptionDouble runtime
        (bind (bind [] optionDoubleDecl.params[0].fvarId input)
          optionDoubleDecl.params[1].fvarId fallbackValue)
        (codeOf optionDoubleDecl)
        (NatFragment.additionRuntime runtime operand operand (sourceOptionDouble option fallback))
        (literal runtime (.nat (sourceOptionDouble option fallback))).2
        (naturalAllocationBytes (sourceOptionDouble option fallback)) := by
  cases encoded with
  | none =>
    refine ⟨fallbackValue, fallbackNat, .caseOf ⟨_, 0, rfl, rfl, rfl⟩ ?_⟩
    exact .call (target := doubleDecl) rfl (evalOne rfl) doubleDecl.findDecl rfl (by decide)
      rfl (doubleSourceBody fallbackNat) (.ret (lookup_bind_self ..))
  | some tag field natural =>
    refine ⟨_, natural, .caseOf ⟨_, 1, rfl, tag, rfl⟩ (.proj rfl rfl field ?_)⟩
    exact .call (target := doubleDecl) rfl (evalOne rfl) doubleDecl.findDecl rfl (by decide)
      rfl (doubleSourceBody natural) (.ret (lookup_bind_self ..))

/-- Both branches return the natural specified by `sourceOptionDouble` for
arbitrary encoded inputs. The budget includes the exact cost of the sum,
including when the representation requires a heap allocation. -/
theorem capturedOptionDouble_preservation :
    ∃ symbolic target hosts,
      lowerSupported capturedOptionDouble = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
        {option : Option Nat} {fallback : Nat} {input fallbackValue : Value} {word fallbackWord : Word32},
        EncodedNatOption runtime input option →
        NatArgument runtime fallbackValue fallback →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        AllObjectFields runtime →
        initial.host.externals = natAddProvider →
        initial.host.failure? = none →
        ValueRel witness .tobject (.word32 word) input →
        ValueRel witness .tobject (.word32 fallbackWord) fallbackValue →
        initial.host.runtime.heap.AddressSpaceBudget
          (naturalAllocationBytes (sourceOptionDouble option fallback)) →
        ∃ operand, NatArgument runtime operand (option.getD fallback) ∧
          let n := sourceOptionDouble option fallback
          let final := NatFragment.additionRuntime runtime operand operand n
          let result := (literal runtime (.nat n)).2
          NatArgument final result n ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule (``sourceOptionDouble).toString
            initial [physicalOfLane (.word32 fallbackWord), physicalOfLane (.word32 word)]
            (RefinedReturnPost final result .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    coreFragmentUniversalPreservation capturedOptionDouble_core capturedOptionDouble_canonical
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime initial witness option fallback input fallbackValue word fallbackWord
    encoded natural related fields installed clear operand fallbackOperand budget
  obtain ⟨value, valueNat, execution⟩ := optionDoubleSourceBody encoded natural
  refine ⟨value, valueNat, ?_, preserves related fields installed clear
    (.cons operand (.cons fallbackOperand .nil)) budget optionDoubleDecl.findDecl rfl rfl execution⟩
  exact NatFragment.NatArgument.transportHeap (NatFragment.literalNatArgument _ _) rfl

end FirBlueprint.Targets.CapturedCorePrograms

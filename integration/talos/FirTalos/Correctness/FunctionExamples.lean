import FirTalos.Correctness.Program
import FirTalos.ConcreteRuntimeAlignment
import Fir.Wasm.Examples

/-! Regression tests: the result kind chosen for a `tobject` declaration, and the
exact module `lowerSupported` produces for a program returning a literal. -/

namespace FirTalos.Correctness

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples

deriving instance DecidableEq for AbiKind
deriving instance DecidableEq for Wasm.Locals
deriving instance ReflBEq, LawfulBEq for ImportKey

/-- The declared `tobject` result restricts the compiler's refinement to the object family. -/
theorem effectiveTObjectResultKind_cases (decl : LCNF.Decl .impure)
    (classified : abiKind? decl.type = .ok (some .tobject)) :
    effectiveDeclarationResultKind? decl = some .tobject ∨
      effectiveDeclarationResultKind? decl = some .object ∨
      effectiveDeclarationResultKind? decl = some .tagged := by
  unfold effectiveDeclarationResultKind?
  simp only [classified, Bind.bind, Option.bind_some,
    show (AbiKind.tobject != .tobject) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  rename_i kind _
  split
  · rename_i refines
    cases kind <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl) | (change false = true at refines; cases refines)
  · exact Or.inl rfl

attribute [local cbv_opaque] effectiveDeclarationResultKind?

private theorem abiLiteralResultKind_cases :
    effectiveDeclarationResultKind? abiLiteralProgram.decls[0]! = some .tobject ∨
      effectiveDeclarationResultKind? abiLiteralProgram.decls[0]! = some .object ∨
      effectiveDeclarationResultKind? abiLiteralProgram.decls[0]! = some .tagged :=
  effectiveTObjectResultKind_cases abiLiteralProgram.decls[0]! abiKind?_tobject

/-- The module that `lowerSupported` produces for the natural-literal example. -/
def abiLiteralSourceModule : Fir.Wasm.Module :=
  match Fir.Wasm.lowerSupported abiLiteralProgram with
  | .ok source => source
  | .error _ => default

private def exampleSymbolicModule (result : AbiKind) (locals : Array (FVarId × AbiKind))
    (operations : Array RuntimeOp) (body : List Fir.Wasm.Instruction) : Fir.Wasm.Module :=
  let ops := operations.push (.cacheSet `main result)
  { imports := ops.mapIdx runtimeImport
    functions := #[{ name := `main, params := #[], locals, results := #[result], body }]
    exports := #[`main]
    initializers := #[`main]
    runtimeOperations := ops }

private def literalSymbolicModule (result : AbiKind) : Fir.Wasm.Module :=
  let operation := RuntimeOp.literal (.nat 42) .tobject
  exampleSymbolicModule result #[(x, .tobject)] #[operation]
    [.call (.runtime operation), .localSet x, .localGet x, .ret]

private theorem abiLiteralLoweredModule :
    lowerSupported abiLiteralProgram =
      .ok (literalSymbolicModule
        ((effectiveDeclarationResultKind? abiLiteralProgram.decls[0]!).getD .tobject)) := by
  rcases abiLiteralResultKind_cases with selected | selected | selected
  all_goals
    -- Validation and declaration lowering consult the same selector.
    cbv at selected ⊢
    rw [selected]
    cbv
    rw [selected]
    cbv

@[local cbv_eval] theorem abiLiteralSourceModule_eq :
    abiLiteralSourceModule = literalSymbolicModule
      ((effectiveDeclarationResultKind? abiLiteralProgram.decls[0]!).getD .tobject) := by
  simp [abiLiteralSourceModule, abiLiteralLoweredModule]

theorem abiLiteralSourceModule_lowered :
    Fir.Wasm.lowerSupported abiLiteralProgram = .ok abiLiteralSourceModule := by
  rw [abiLiteralSourceModule_eq, abiLiteralLoweredModule]

end FirTalos.Correctness

module

public import FirTalos.Binary.ExternalEmbeddingRC
public import FirTalos.Binary.ExternalEmbeddingJump
public import FirTalos.Binary.ExternalEmbeddingStart
public import FirTalos.Binary.ExternalEmbeddingControl
public import FirTalos.Binary.ExternalEmbeddingReturn
public import FirTalos.Binary.ExternalEmbeddingMutate
public import FirTalos.Binary.ExternalEmbeddingEval

/-!
# Scalar budget transfer with unobservable allocations

Every continuing step on the specified side is matched by one witness
step, preserving the injection into the larger heap. A source shape
violation also forces a violation there. The small-run proof only uses
those two directions.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Linking

variable {m : Spec.Module} {src other : ExternalOracle .bits32}
  {ρ : Renaming} {s t : St} {a b : Sc}

private theorem local_step {body : Spec.Code} (st : States ρ s t) (sc : Scopes ρ a b)
    (left : s.control = .code a body) (right : t.control = .code b body) :
    Advances m src other s t := by
  cases body with
  | «let» d k => exact (evalLet_both m st sc d k).advance (code_step left) (code_step right)
  | «fun» _ _ h => cases h
  | jp d k => exact (jp_both m st sc d k).advance (code_step left) (code_step right)
  | jmp j args => exact (jmp_both m st sc j args).advance (code_step left) (code_step right)
  | «return» x => exact (return_both m st sc x).advance (code_step left) (code_step right)
  | unreach e =>
    apply Both.advance _ (code_step left) (code_step right)
    exact .error .invalid
  | cases cs => exact (cases_both m st sc cs).advance (code_step left) (code_step right)
  | inc x n check persistent k =>
    exact (inc_both m st sc x n check persistent k).advance (code_step left) (code_step right)
  | dec => exact dec_step st sc left right
  | del x k => exact (del_both m st sc x k).advance (code_step left) (code_step right)
  | oset x i y k => exact (oset_both m st sc x i y k).advance (code_step left) (code_step right)
  | uset x i y k => exact (uset_both m st sc x y i k).advance (code_step left) (code_step right)
  | sset x i off y ty k =>
    exact (sset_both m st sc x y i off ty k).advance (code_step left) (code_step right)
  | setTag x n k => exact (setTag_both m st sc x n k).advance (code_step left) (code_step right)

private theorem progress
    (related : Next s t)
    (answers : ∀ f ys, t.control = .call f ys → ∀ q,
      Dispatched m f ys q → Answer src other q t.rt.heap t.rt.world) :
    Advances m src other s t := by
  obtain ⟨ρ, st⟩ := related
  cases s with
  | mk c fs r =>
    cases t with
    | mk d gs u =>
      have rel : Controls ρ c d := st.control
      cases rel with
      | «initialize» ns e vals => exact init_step st vals rfl rfl
      | call f vals => exact call_step st vals rfl rfl (answers _ _ rfl)
      | apply vals args => exact apply_step st vals args rfl rfl
      | code body sc => exact local_step st sc rfl rfl
      | ret mode vals => exact ret_step st vals rfl rfl

end FirTalos.Binary.ExternalEmbedding

namespace FirTalos.Binary.ExternalWords
open Lean (Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary.ExternalEmbedding FirTalos.Binary.ExternalOracleBridge
open FirTalos.Linking FirTalos.Binary.BinaryModel

/-- Private scalar rows recover a bounded run from an arbitrary admissible
budget witness, including witnesses that append garbage on scalar calls. -/
theorem WordDeclarations.transfer {m : Spec.Module} {entry : Name} {entries : Array Name}
    {src : Spec.ExternalOracle .bits32}
    {artifact : CompiledArtifact typedBinaryBackend m.program entries entry}
    (typed : WordDeclarations m) (accepted : Accepted m entry)
    (priv : PrivateScalarImports m) (admissible : Spec.ExternalOracle.Admissible m src)
    (agrees : Interprets m scalarPrimitives src) : ScalarWitnessTransfer artifact src := by
  intro input init legal _ _ prims other hosts _ small
  obtain ⟨_, _, _, preserved, _⟩ := Spec.wide_preservation accepted.1 legal.args legal.owned
    hosts.admissible (Spec.stickyRcPolicy .bits32)
  refine smallRun accepted admissible legal.args legal.owned (start_related legal) ?_ small
  intro n s t atT pair
  apply progress pair
  intro f ys _ q dispatch
  exact witness_answer typed accepted priv agrees hosts
    (preserved.owned n t atT).heap dispatch

end FirTalos.Binary.ExternalWords

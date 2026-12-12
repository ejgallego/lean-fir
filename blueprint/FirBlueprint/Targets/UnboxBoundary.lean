import FirBlueprint.Targets.UnifiedGuardedPreservation

/-! The universal Talos admission premise and the actual unbox operand. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment

private def singleBox (scalar : BoxedScalar) : RuntimeState :=
  { heap := [(0, { object := .boxed scalar.kind.semanticType scalar.semanticValue })],
    nextLocation := 1 }

theorem unboxCounterexample (id : FVarId) (kind : BoxedScalarKind) :
    ∃ runtime env object value,
      lookup env id = some object ∧
      unbox runtime kind.semanticType object = .ok value ∧
      ¬ SourceUnboxKindCompatible runtime kind object := by
  let wrong : BoxedScalar := if kind = .uint64 then .uint32 7 else .uint64 7
  refine ⟨singleBox wrong, [(id, .object (.heap 0))], .object (.heap 0), wrong.semanticValue,
    ?_, ?_, ?_⟩
  · simp [lookup]
  · cases kind <;> rfl
  · intro eq
    cases eq with
    | heap ty scalar found live valueEq kindEq =>
      have cell := Option.some.inj (show
        some ({ object := .boxed wrong.kind.semanticType wrong.semanticValue } : HeapCell) = _
        from found)
      subst_vars
      cases scalar <;> cases valueEq

theorem unboxSupported_empty (context : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) :
    ¬ UnboxSupported context decl := by
  rintro ⟨id, _, kind, _, _, _, _, _, _, compatible⟩
  obtain ⟨_, _, _, _, found, success, mismatch⟩ := unboxCounterexample id kind
  exact mismatch (compatible found success)


/-- For a successful unbox, compatibility is exactly typing of the
actual source result. No well-formed heap or typed environment is assumed. -/
theorem unboxCompatible_iff {runtime : RuntimeState} {kind : BoxedScalarKind}
    {object value : Value}
    (success : unbox runtime kind.semanticType object = .ok value) :
    SourceUnboxKindCompatible runtime kind object ↔
      ∃ scalar : BoxedScalar, value = scalar.semanticValue ∧ scalar.kind = kind := by
  cases object <;> try contradiction
  rename_i ref
  cases ref with
  | tagged payload =>
    refine iff_of_true .tagged ⟨.ofPayload kind payload, ?_, BoxedScalar.kind_ofPayload ..⟩
    cases kind <;> cases success <;> rfl
  | heap loc =>
    cases found : findCell? runtime.heap loc with
    | none => simp [unbox, getLiveCell, found, Bind.bind, Except.bind] at success
    | some cell =>
      cases live : cell.live with
      | false => simp [unbox, getLiveCell, found, live, Bind.bind, Except.bind] at success
      | true =>
        cases obj : cell.object <;>
          simp [unbox, getLiveCell, found, live, obj, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at success
        rename_i type stored
        subst value
        constructor
        · intro compatible
          cases compatible with
          | heap _ scalar old _ eq same =>
            cases Option.some.inj (found.symm.trans old)
            exact ⟨_, (HeapObject.boxed.inj (obj.symm.trans eq)).2, same⟩
        · rintro ⟨scalar, rfl, same⟩
          exact .heap type scalar found live obj same

end FirBlueprint.Targets.UnifiedFragment

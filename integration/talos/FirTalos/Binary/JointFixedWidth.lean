module

public import FirTalos.Binary.ExternalFixedWidth
public import FirTalos.Binary.JointHelpers
import all FirTalos.Binary.ExternalFixedWidth
import all FirTalos.Binary.ExternalOracleBridge
import all FirTalos.Binary.ExternalWordBounds
import all FirTalos.HostedGeneralExternalCall

/-!
# The fixed-width family as an entry

This is the example of a complete entry. The helpers call nothing and
keep the memory, so `HelperEntry.plain` takes the known placement and
operation theorems. Only `served` and the choice of `Typed` are new here:

* `Typed`: the declaration has the signature of its helper.
* `served`: the primitive answers a scalar on every heap, and the host agrees.
* `bounded`: typed narrow arguments are below the limit that the operation needs.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.Fixed
open Lean (Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open FirTalos.Binary.LinkerFixedWidth
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open FirTalos.Linking.Joint FirTalos.Binary.ExternalWords FirTalos.Binary.LinkerFixedWidth
open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep)

section Entry
open Wasm Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.ExternalSlots (Emits)
open FirTalos.Binary.ExternalSlots (fixed_installs)
open private decode_small from FirTalos.Binary.ExternalWordBounds
open private scalarExternalTarget_eq_leafHost from FirTalos.Binary.ExternalOracleBridge

theorem not_read {n : Name} (h : PureFixedWidthExt n) : isArrayRead n = false := by
  have all : allPureFixedWidthDecls.all (fun n => !isArrayRead n) = true := by decide_names
  have := Array.all_eq_true_iff_forall_mem.mp all n (Array.contains_iff_mem.mp h)
  simpa using this

def Typed (m : Spec.Module) (n : Name) : Prop :=
  ∃ d attr, m.program.findDecl? n = some d ∧ d.value = .extern attr ∧ WordAt n d attr

theorem host_same {m : Spec.Module} {n : Name} (h : PureFixedWidthExt n) (io : (m.metaOf n).publicIO = false)
    (args : Array ConcreteValue) (s : MemoryState) (w : Nat) :
    tableHost m n args s w = scalarExternalTarget m n args s w := by
  simp [tableHost, not_read h, scalarExternalTarget, withPublicHost, io]

theorem Typed.priv {m : Spec.Module} {entry : Name} {n : Name} (p : ProgramFacts m entry) (t : Typed m n) :
    (m.metaOf n).publicIO = false :=
  let ⟨d, attr, found, ext, _, quiet, _⟩ := t
  p.priv n d found attr ext quiet

/-- The answer of the table at a typed request of the family. -/
theorem answers {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry) {q : Spec.Request .bits32}
    (t : Typed m q.name) (wf : q.wellFormed m) :
    ∃ x : Spec.ScalarValue .bits32, ∀ h w, tablePrimitives.meaning q h w = .ok (.scalar x) h w ∧
      scalarPrimitives.meaning q h w = .ok (.scalar x) h w := by
  obtain ⟨d, attr, found, ext, supp, _, sig⟩ := t
  obtain ⟨f, made⟩ := Option.isSome_iff_exists.mp (emittedHelper_isSome supp.1)
  obtain ⟨ts, r, row, tags, ret⟩ := (sig f made).row supp made
  obtain ⟨_, d', found', ext', params, result, _, mode, env, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have owned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start p.accepted).1).mode found).trans row.owned)
  obtain ⟨_, x, _, reply⟩ := row.scalars (q := q) (by rw [params]; exact tags)
    (Option.some.inj (result.symm.trans ret)) owned bound
  refine ⟨x, fun h w => ⟨?_, reply h w⟩⟩
  simp only [tablePrimitives, Contract.Primitives.select, not_read supp.1, Bool.false_eq_true, ↓reduceIte]
  exact reply h w

theorem served : Served tablePrimitives tableHost Typed where
  total w p t wf _ _ _ _ := let ⟨x, eq⟩ := answers p t wf; ⟨_, _, (eq _ w).1⟩
  related {m entry tables q h h' s am args w v} p t wf _ live _ mem vals ok := by
    obtain ⟨x, eq⟩ := answers p t wf
    rw [(eq h w).1] at ok
    cases ok
    have pure : PureFixedWidthExt q.name := let ⟨_, _, _, _, supp, _⟩ := t; supp.1
    refine .inr ⟨lane x, s, am, ?_, Nat.le_refl _, .refl _, mem, lane_rel x, Nat.le_refl _, Nat.le_add_right _ _⟩
    rw [host_same pure (t.priv p)]
    exact scalar_target (t.priv p) wf live mem.heap vals (eq h w).2

/-- Only the limit of one declaration matters at its calls. -/
theorem bounded {m : Spec.Module} {q : Spec.Request .bits32} {am : AddrMap} {args : Array ConcreteValue}
    (t : Typed m q.name) (wf : q.wellFormed m) (vals : TraceRel (SpecValueRel am) args q.args) :
    boundedArgs narrowLimit q.name args = true := by
  obtain ⟨d, attr, found, ext, supp, _, sig⟩ := t
  let one : Name → Option Nat := fun k => if k = q.name then narrowLimit k else none
  have declared : DeclaredBounds m one := by
    intro n d' found' attr' _ k bounded p mem
    simp only [one] at bounded
    split at bounded
    case isFalse => cases bounded
    next eq =>
    subst eq
    cases Option.some.inj (found.symm.trans found')
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (emittedHelper_isSome supp.1)
    have tag := List.mem_map_of_mem
      (f := fun x : Spec.Param => (ImpureType.ofExpr? x.type).bind impureTypeToAbiKind?)
      (Array.mem_toList_iff.mpr mem)
    rw [(sig f hf).1] at tag
    obtain ⟨byte, short⟩ := narrow_params supp.1 hf _ tag
    unfold narrowLimit at bounded
    split at bounded
    · next yes =>
        cases bounded
        exact .inl ⟨decode_small (k := .uint8) (byte yes), Nat.le_refl _⟩
    · next no =>
        split at bounded
        · next yes =>
            cases bounded
            exact .inr ⟨decode_small (k := .uint16) (short (Bool.eq_false_iff.mpr no) yes), Nat.le_refl _⟩
        · cases bounded
  have := boundedArgs_valid declared q am args wf vals
  simpa [boundedArgs, one] using this

/-- **The family that is complete today is an entry.** Placement, operation and
the facts on names are the theorems of FirTalos without a change. -/
noncomputable def entry : HelperEntry tablePrimitives tableHost :=
  .plain SupportedWidth Typed (fun n f => emittedHelper n = some f)
    (own := fun ⟨_, _, _, _, supp, _⟩ => supp)
    (names := fun {n} supp => by
      obtain ⟨f, made⟩ := Option.isSome_iff_exists.mp (emittedHelper_isSome supp.1)
      obtain ⟨_, _, row, _⟩ := emitted_row supp made
      exact row.not_flat)
    (ordinary := by
      rintro m n d attr ⟨d', attr', found', ext', _, ok, _⟩ found ext
      cases Option.some.inj (found'.symm.trans found)
      cases ext'.symm.trans ext
      exact ok)
    (free := fun supp made => emittedHelper_free supp.1 made)
    (still := fun supp made => emittedHelper_still supp.1 made)
    (installs := fun n supp s nc light => fixed_installs s nc light supp)
    served
    (fun m _ => guardedTarget (boundedArgs narrowLimit) (scalarExternalTarget m))
    (agrees := by
      intro m entry tables n p t args s w
      by_cases here : TypedCall m tables n args s
      · left
        obtain ⟨q, h, am, rfl, wf, _, _, _, _, vals⟩ := id here
        have pure : PureFixedWidthExt q.name := let ⟨_, _, _, _, supp, _⟩ := t; supp.1
        simp [typedTarget, here, guardedTarget, bounded t wf vals, host_same pure (t.priv p)]
      · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩)
    (operation := by
      intro mod entry entries art hosted before n f l p ok imports t made
      have priv := t.priv p
      obtain ⟨d, attr, found, ext, word⟩ := t
      refine @guarded_fixedWidth_operation (seen art hosted) hosted mod n l f word.1.1 made priv ?_
      intro i mem key
      have mem : i ∈ hosted.symbolic.imports := mem
      rw [imports.same] at mem
      exact WordAt.matchesImport p.accepted ok n d attr f found ext made word i mem key)

end Entry

end FirTalos.Linking.Joint.Fixed

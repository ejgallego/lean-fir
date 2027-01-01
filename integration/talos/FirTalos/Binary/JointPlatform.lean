import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointSmallToNat
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.LinkerMiscResident
import FirTalos.Binary.LinkerNatArith

/-!
# The target word width in the joint table

The argument is Unit. Neither the source row nor the resident function
inspects its payload. The coverage test needs only the impure signature.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.Platform

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.LinkerMiscResident
open FirTalos.Binary.LinkerStringRead FirTalos.Binary.LinkerNatArith
open FirTalos.Binary.NonAllocatingCoreContract
open private tagged_target from FirTalos.Binary.JointSmallToNat
open private adapted_import_results_length terminatesWith_mono from FirTalos.Binary.LinkerStringRead

def row : PrimitiveSignatures.Row :=
  ⟨`System.Platform.getNumBits, [(.tagged, false)], .tobject⟩

def Typed (m : Spec.Module) (n : Name) : Prop :=
  n = row.name ∧ PrimitiveSignatures.Declared m row

private theorem answers {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry)
    {q : Spec.Request .bits32} (t : Typed m q.name) (wf : q.wellFormed m)
    (h : Spec.Heap .bits32) (w : Nat) :
    tablePrimitives.meaning q h w = .ok (.object (.tagged 32 (by decide))) h w ∧
    scalarPrimitives.meaning q h w = .ok (.object (.tagged 32 (by decide))) h w := by
  obtain ⟨name, d, attr, found, _, _, _, sig, ret⟩ := t
  obtain ⟨_, d', found', _, params, result, _, mode, env, bound⟩ := wf
  rw [name] at found'
  cases Option.some.inj (found.symm.trans found')
  have owned : q.resultMode = .owned := by
    rw [← mode, name, (Spec.checkModule_sound (accepted_start p.accepted).1).mode found]
    rfl
  have res : q.result = .tobject := Option.some.inj (result.symm.trans ret)
  obtain ⟨size, each⟩ := Spec.RC.bindParams_typed bound
  rw [params] at size each
  obtain ⟨param, ps, ty, borrow⟩ : ∃ param, d.params = #[param] ∧
      ImpureType.ofExpr? param.type = some .tagged ∧ param.borrow = false := by
    cases l : d.params.toList with
    | nil => simp [Spec.RC.signature, l, row, PrimitiveSignatures.Row.expected] at sig
    | cons x xs =>
      cases xs <;> simp [Spec.RC.signature, l, row, PrimitiveSignatures.Row.expected] at sig
      exact ⟨x, Array.toList_inj.mp l, sig⟩
  rw [ps] at size each
  have len : q.args.toList.length = 1 := by simpa using size.symm
  obtain ⟨v, args⟩ : ∃ v, q.args = #[v] := by
    obtain ⟨v, eq⟩ := List.length_eq_one_iff.mp len
    exact ⟨v, Array.toList_inj.mp eq⟩
  rw [args] at each
  obtain ⟨_, u, pt, checked⟩ := each (param, v) (by simp)
  cases Option.some.inj (ty.symm.trans pt)
  have scalar : scalarPrimitives.meaning q h w = .ok (.object (.tagged 32 (by decide))) h w := by
    change leafMeaning (scalarTable q.name) q h w = _
    unfold leafMeaning
    rw [name, params, ps, args, owned, res]
    simp only [allLent, List.zip_cons_cons, List.zip_nil_left,
      List.all_cons, borrow, Bool.false_or, List.all_nil, Bool.and_true]
    cases v with
    | erased => rfl
    | object o => cases o with
      | tagged => rfl
      | heap => cases checked
    | scalar s => cases s <;> cases checked
  refine ⟨?_, scalar⟩
  simp only [tablePrimitives, Contract.Primitives.select, name,
    show isArrayRead row.name = false from rfl, Bool.false_eq_true, ↓reduceIte]
  exact scalar

private theorem privateIO {m : Spec.Module} {entry : Name} {n : Name}
    (p : ProgramFacts m entry) (t : Typed m n) : (m.metaOf n).publicIO = false := by
  obtain ⟨rfl, d, attr, found, ext, ordinary, _⟩ := t
  exact p.priv _ d found attr ext ordinary

private theorem host_same {m : Spec.Module} {entry : Name} {n : Name}
    (p : ProgramFacts m entry) (t : Typed m n) :
    tableHost m n = scalarExternalTarget m n := by
  have priv := privateIO p t
  obtain ⟨rfl, _⟩ := t
  funext args s w
  simp [tableHost, show isArrayRead row.name = false from rfl, scalarExternalTarget, withPublicHost, priv]

private theorem served : Served tablePrimitives tableHost Typed where
  total w p t wf _ _ _ _ := ⟨_, _, (answers p t wf _ w).1⟩
  related {m entry tables q h h' s am args w v} p t wf _ live _ mem vals ok := by
    have eq := answers p t wf h w
    rw [eq.1] at ok
    cases ok
    refine .inr ⟨.word32 (Word32.encodeImmediate 32 (by decide)), s, am, ?_, Nat.le_refl _, .refl _,
      mem, .tagged 32 (by decide), Nat.le_refl _, Nat.le_add_right _ _⟩
    rw [host_same p t]
    exact tagged_target (privateIO p t) wf live mem.heap vals eq.2

private theorem output {xs : List Content} {c : Content}
    (ok : scalarTable row.name xs = some c) : c = .tagged 32 (by decide) := by
  change platformNumBits .bits32 xs = some c at ok
  match xs with
  | [] | _ :: _ :: _ => cases ok
  | [x] => cases x <;> cases ok <;> rfl

/-- The emitted signature fixes the stack shape. A successful scalar call
can only return the immediate width, so it never needs allocation. -/
private theorem operation {m : Spec.Module} {entry : Name} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact} {before : FwModule} {l : Nat}
    (p : ProgramFacts m entry) (ok : compileBinaryArtifact m.program entries = .ok art)
    (warm : WarmImports art hosted before) (decl : PrimitiveSignatures.Declared m row) :
    ScalarHelperOperation (seen art hosted) hosted (scalarExternalTarget m)
      row.name l ResidentPlatform.function := by
  intro rows decoded hosts d _ resolved imp src srcAt impAt key i actual adapted
    same adapt func g _ R ends store V view full z
  have mem : src ∈ art.source.imports := by
    rw [← warm.same]
    exact Array.mem_of_getElem? srcAt
  obtain ⟨declaration, attr, found, ext, emitted⟩ := sourceExternal_of_key p.accepted ok mem key
  have matchesRow := decl.shape found
  obtain ⟨lowered, lower, _, sig⟩ := matchesRow.lower
  have sameImport := Except.ok.inj (lower.symm.trans emitted)
  subst lowered
  have results : src.signature.results = #[.tobject] := by rw [sig]; rfl
  obtain ⟨types, extTypes, _, hostAt⟩ :=
    FirTalos.Binary.LinkerStringRead.resolveHostsIn_external_at resolved srcAt key results
  let op : ExternalOperation :=
    { name := row.name, signature := src.signature, paramTypes := types.params
      resultType := types.result, isPanicCore := types.isPanicCore }
  have ordinary : op.isPanicCore = false := by
    obtain ⟨decl', attr', found', ext', quiet, _⟩ := decl
    cases Option.some.inj (found.symm.trans found')
    cases ext.symm.trans ext'
    exact (StringRead.ordinaryExternalImport_of_result (l := l) p ok warm found ext quiet
      matchesRow.2.2 rfl).2 _ _ srcAt key extTypes
  have closed : (translated (seen art hosted).linked rows).imports = [] := by
    simp [translated]; exact d.closed
  have len : imp.results.length = 1 := by
    rw [adapted_import_results_length srcAt impAt, results]; rfl
  rw [function_eq_of_same_ret same rfl] at adapt
  refine operation_helper closed (translated_emitted d) func impAt hostAt ?_ ?_
  · intro a a' b args vs tail rel ran
    left
    obtain ⟨lanes, res, mem', w', ev, dec, target, _, vals, after⟩ :=
      externalFn_return_decomp (store.pinned rel) ordinary ran
    obtain ⟨_, _, _, _, _, _, _, _, applied, _, _, reply⟩ := scalarExternalTarget_ok_decomp target
    rw [output applied] at reply
    simp only [answer, TargetReply.ok.injEq] at reply
    obtain ⟨rfl, rfl, rfl, rfl⟩ := reply
    have post : R a' b := by
      rw [after]
      refine store.response rel rfl rfl ?_
      exact hostedServices_observe_scalar_none ordinary target
    have params : op.signature.params.toList = [.tagged] := by
      dsimp only [op]; rw [sig]; rfl
    rw [params] at dec
    obtain ⟨unit, rfl⟩ : ∃ unit, args = [.i32 unit] := by
      match args with
      | [] => cases dec
      | [a] => cases a <;> first | exact ⟨_, rfl⟩ | cases dec
      | a :: _ :: _ => cases a <;> cases dec
    have run := platformGetNumBits_runs (unitVal := unit) (tail := tail) (b := b) closed adapt func
    refine terminatesWith_mono run ?_
    rintro final values ⟨rfl, rfl⟩
    refine ⟨?_, post⟩
    rw [vals, len, platformNumBits_eq_32]
    rfl
  · intro a a' b args tail msg rel trapped ended
    refine absurd (store.exhausted a' ended)
      (externalFn_trap_not_exhausted (store.pinned rel) ordinary
        (scalarExternalTarget_noExhaust_of_nonLeaf ?_) trapped)
    intro xs c applied _ o
    rw [output applied]
    nofun

private noncomputable def hostEntry : HelperEntry tablePrimitives tableHost :=
  .plain (· = row.name) Typed
    (fun n f => n = ResidentPlatform.declaration ∧ f = ResidentPlatform.function)
    (own := fun t => t.1)
    (names := by rintro _ rfl ⟨_, h⟩; cases h)
    (ordinary := by
      rintro m n d attr ⟨rfl, d', attr', found', ext', quiet, _⟩ found ext
      cases Option.some.inj (found'.symm.trans found)
      cases ext'.symm.trans ext
      exact quiet)
    (free := by rintro _ _ _ ⟨_, rfl⟩; exact platform_hygiene.2.2.1)
    (still := by rintro _ _ _ ⟨_, rfl⟩; exact platform_hygiene.2.2.2.1)
    (installs := by rintro _ rfl _ nc light; exact platform_allSteps_installs nc light)
    served (fun m _ => scalarExternalTarget m)
    (agrees := by
      intro m entry tables n p t args s w
      by_cases here : TypedCall m tables n args s
      · left; simp only [typedTarget, here, ↓reduceIte, host_same p t]
      · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩)
    (operation := by
      rintro m entry entries art hosted before n f l p ok warm ⟨rfl, decl⟩ ⟨_, rfl⟩
      exact operation p ok warm decl)

noncomputable def entry : HelperEntry tablePrimitives tableHostIn :=
  hostEntry.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun w p ⟨_, eq, t⟩ wf _ _ => by
      cases eq
      exact .inr ⟨_, (answers p t wf _ w).1⟩)

end FirTalos.Linking.Joint.Platform

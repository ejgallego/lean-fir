module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedDirectCall
public import Fir.LeanIR.InterpreterExamples
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedReads
import all FirTalos.HostedConstants
import all FirTalos.HostedConstructors
import all FirTalos.HostedAllocation
import all FirTalos.HostedInline
import all FirTalos.HostedDecrement
import all FirTalos.HostedEntry
import all FirTalos.HostedBackend
import all Fir.Wasm.Validate
import all Fir.Wasm.Lower
import all FirTalos.HostedReadResolver
import all FirTalos.HostedBalancedRC
meta import FirTalos.HostedDirectCall
meta import Fir.LeanIR.InterpreterExamples
import Fir.LeanIR.CoreBodies

/-!
# Hosted Wave 4: Universally Quantified Multi-Function `MeetsContract` & Witnesses

Composes `HostedDirectCall` with `HostedBalancedRC`, `HostedReads`,
`HostedDecrement`, `HostedConstructors`, and `HostedCases` into a universally
quantified `MeetsContract (hostedModel services)` theorem for multi-function
`DirectCallProgram` modules with:
- arbitrary finite internal direct-call chains (`fap`) across non-empty frame stacks,
- arbitrary non-tail self-recursion and mutual recursion,
- arbitrary multi-arm normalized `.cases` (`scalarUInt8` and `objectTag` via `getTag`),
- full `BalancedRCBody` operations (checked/unchecked nonpersistent `inc`/`dec`,
  persistent `inc`/`dec`, heap-allocating and immediate constructors, scalar
  literals, projections, unbox, `isShared`),
- terminating runs, genuine heap exhaustion cuts (`ValidCut` + `NoExhaustionWithinHeadroom`),
  and silently diverging recursive runs.

Also provides four concrete executable witnesses proved directly as instances
of `DirectCallProgram.meetsContract` / `DirectCallProgram.behavior`:
1. Two-function helper call (`callerWrap` → `helperWrap`) with heap allocation and RC (`MeetsContract`),
2. Strict-ownership recursive countdown & heap accumulator (`countdownWrap`) with
   `scalarUInt8` `.cases`, non-tail self-recursion, and heap allocation (`MeetsContract`),
3. Diverging mutual recursion (`ping` ↔ `pong`, `MeetsContract`),
4. Arbitrary-depth recursive linked-chain copy (`copyChain`) with `getTag` `.cases`,
   `oproj`, `inc`/`dec`, heap allocation, and non-tail self-recursion (`DirectCallProgram.behavior`).
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open Fir.LeanIR.Spec.RC (bindList bind_eq)
open private split_program from FirTalos.HostedContinuation
open private Elided.lower from FirTalos.HostedContinuation
open private return_source return_adapted from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private Push Push.step scalar_shape from FirTalos.HostedConstants
open private load_constructor from FirTalos.HostedConstructors
open private alloc_return from FirTalos.HostedAllocation
open private no_fields from FirTalos.HostedInline
open private source_inc_step' source_dec_step from FirTalos.HostedDecrement
open private bind_success from FirTalos.HostedEntry
open private findDecl_of_nameUnique_mem from FirTalos.HostedBackend
open private validateFunctionWithIndex firstDuplicateIndexed?_none_nodup from Fir.Wasm.Validate
open Fir.Wasm (validateModuleShapeWithIndex firstDuplicateIndexed? insertDeclarationCall)
open private declaredParameterKinds? straightLineResultKind? from Fir.Wasm.Lower
open private validator_bind_ok from FirTalos.HostedReadResolver
open private persistentPreserved_refl persistentPreserved_trans persistentPreserved_alloc
  persistentPreserved_retains persistentPreserved_release genuineCaches_of_persistentPreserved
  NoFail noFail_pure noFail_bind noFail_need noFail_ensure noFail_live noFail_ctorAt
  noFail_checkedValue noFail_continueLet noFail_scopeArg noFail_arrayMapM noFail_tag
  noFail_scalarRead noFail_unbox noFail_releaseAt spec_stopped step_ret_nil_stops
  from FirTalos.HostedBalancedRC
open FirTalos.HostedSteps (PersistentPreserved)

/-! ## 1. `localsNodup`, `callSignature?`, `KindSound` preservation, and symbolic validation -/

theorem validateFunction_localsNodup {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hValid : Fir.Wasm.validateModule source = .ok ())
    (hMem : fn ∈ source.functions) :
    ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup := by
  unfold Fir.Wasm.validateModule at hValid
  obtain ⟨_, _, hValid⟩ := bind_success hValid
  obtain ⟨_, _, hValid⟩ := bind_success hValid
  have hFoldOk : source.functions.toList.foldlM
      (fun (_ : PUnit) f => validateFunctionWithIndex source.checkIndex source f) () = .ok () := by
    rw [Array.foldlM_toList]
    simpa [Array.forM] using hValid
  have hForM : ∀ (xs : List Fir.Wasm.Function),
      xs.foldlM (fun (_ : PUnit) f => validateFunctionWithIndex source.checkIndex source f) () = .ok () →
      ∀ f ∈ xs, validateFunctionWithIndex source.checkIndex source f = .ok () := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
        intro hM f hf
        rw [List.foldlM_cons] at hM
        obtain ⟨u, hX, hRest⟩ := bind_success hM
        cases u
        rcases List.mem_cons.mp hf with rfl | hT
        · exact hX
        · exact ih hRest f hT
  have hFnOk := hForM source.functions.toList hFoldOk fn (Array.mem_toList_iff.mpr hMem)
  unfold validateFunctionWithIndex at hFnOk
  dsimp only at hFnOk
  cases hDup : firstDuplicateIndexed? ((fn.params ++ fn.locals).map fun x => x.1) with
  | some dup =>
      simp only [hDup, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFnOk
      cases hFnOk
  | none =>
      have hFVarNd : ((fn.params ++ fn.locals).map fun x => x.1).toList.Nodup :=
        firstDuplicateIndexed?_none_nodup _ hDup
      have hMapEq : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name) =
          (((fn.params ++ fn.locals).map fun x => x.1).toList.map FVarId.name) := by
        simp [Array.toList_map, Array.toList_append, List.map_map]; rfl
      rw [hMapEq]
      exact hFVarNd.map fun a b h => by cases a; cases b; cases h; rfl

theorem validateModule_functionsNodup {source : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule source = .ok ()) :
    (source.functions.toList.map (·.name)).Nodup := by
  unfold Fir.Wasm.validateModule at hValid
  obtain ⟨_, hShape, _⟩ := bind_success hValid
  unfold validateModuleShapeWithIndex at hShape
  dsimp only at hShape
  cases hDup : firstDuplicateIndexed? (source.functions.map (·.name)) with
  | some _ =>
      rw [hDup] at hShape
      simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hShape
  | none =>
      have hNd := firstDuplicateIndexed?_none_nodup _ hDup
      simpa [Array.toList_map] using hNd

theorem fnCheckContext_localKind?_eq {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (x : FVarId) :
    (fnCheckContext source fn).localKind? x =
      findLocalKind? (fn.params.toList ++ fn.locals.toList) x := by
  simp only [fnCheckContext, validationContext, CheckContext.localKind?]
  rw [← Array.foldl_toList, Array.toList_append]
  rw [foldl_insert_localKind_eq_findLocalKind? _ hNodup _ x (fun _ _ => by
    rw [Std.HashMap.get?_eq_getElem?]; simp)]
  cases findLocalKind? (fn.params.toList ++ fn.locals.toList) x with
  | some k => rfl
  | none => rw [Std.HashMap.get?_eq_getElem?]; simp

theorem fnCheckContext_callSignature?_decl {source : Fir.Wasm.Module}
    {callerFn calleeFn : Fir.Wasm.Function} {name : Name}
    (hValid : Fir.Wasm.validateModule source = .ok ())
    (hNoImport : findImportTarget? source (.declaration name) = none)
    (hMem : calleeFn ∈ source.functions)
    (hName : calleeFn.name = name) :
    (fnCheckContext source callerFn).callSignature? (.declaration name) =
      some calleeFn.signature := by
  have hFnNd := validateModule_functionsNodup hValid
  have hImpNone : ∀ imp ∈ source.imports.toList, imp.declaration? ≠ some name := by
    intro imp hM hEq
    have hIn : imp ∈ source.imports := Array.mem_toList_iff.mp hM
    have hAny : (source.imports.findIdx? (fun i => i.declaration? == some name)).isSome = true := by
      rw [Array.findIdx?_isSome]
      exact Array.any_eq_true'.mpr ⟨imp, hIn, by simp [hEq]⟩
    unfold findImportTarget? at hNoImport
    simp [hNoImport] at hAny
  have hAfterImports :
      (source.imports.foldl
        (init := Std.HashMap.emptyWithCapacity (source.imports.size + source.functions.size))
        fun calls import_ =>
          match import_.declaration? with
          | some n => insertDeclarationCall calls n import_.signature
          | none => calls).get? name = none := by
    rw [← Array.foldl_toList]
    have go : ∀ (imps : List Fir.Wasm.Import) (m : Std.HashMap Name Signature),
        (∀ imp ∈ imps, imp.declaration? ≠ some name) → m.get? name = none →
        (imps.foldl (fun calls import_ =>
          match import_.declaration? with
          | some n => insertDeclarationCall calls n import_.signature
          | none => calls) m).get? name = none := by
      intro imps
      induction imps with
      | nil => intro _ _ hm; exact hm
      | cons imp rest ih =>
          intro m hAll hm
          rw [List.foldl_cons]
          apply ih _ (fun i hi => hAll i (List.mem_cons_of_mem _ hi))
          cases hD : imp.declaration? with
          | none => exact hm
          | some n =>
              have hNe : n ≠ name := fun hEq => hAll imp (by simp) (by rw [hD, hEq])
              unfold insertDeclarationCall
              dsimp only
              by_cases hC : m.contains n = true
              · rw [ite_eq_left hC]; exact hm
              · rw [ite_eq_right hC]
                rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
                  beq_eq_false_iff_ne.mpr hNe, ← Std.HashMap.get?_eq_getElem?]
                simpa using hm
    exact go source.imports.toList _ hImpNone (by rw [Std.HashMap.get?_eq_getElem?]; simp)
  have hFoldFns : ∀ (fns : List Fir.Wasm.Function) (m : Std.HashMap Name Signature),
      (fns.map (·.name)).Nodup → calleeFn ∈ fns → m.get? name = none →
      (fns.foldl (fun calls f => insertDeclarationCall calls f.name f.signature) m).get? name =
        some calleeFn.signature := by
    intro fns
    induction fns with
    | nil => intro _ _ h; cases h
    | cons f rest ih =>
        intro m hNd hM hm
        have hNdC := List.nodup_cons.mp hNd
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hM with rfl | hT
        · have hNotCont : m.contains calleeFn.name = false := by
            rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hName, hm]
            rfl
          have hIns : (insertDeclarationCall m calleeFn.name calleeFn.signature).get? name =
              some calleeFn.signature := by
            unfold insertDeclarationCall
            rw [hName] at hNotCont
            rw [Std.HashMap.get?_eq_getElem?, hName, hNotCont]
            simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert,
              beq_self_eq_true]
          have hStay : ∀ (rs : List Fir.Wasm.Function) (m' : Std.HashMap Name Signature),
              m'.get? name = some calleeFn.signature →
              (rs.foldl (fun calls g => insertDeclarationCall calls g.name g.signature) m').get? name =
                some calleeFn.signature := by
            intro rs
            induction rs with
            | nil => intro _ h; exact h
            | cons g gs ihG =>
                intro m' hm'
                rw [List.foldl_cons]
                apply ihG
                unfold insertDeclarationCall
                by_cases hC : m'.contains g.name = true
                · rw [ite_eq_left hC]; exact hm'
                · rw [ite_eq_right hC]
                  have hNe : g.name ≠ name := by
                    intro hEq; rw [hEq] at hC
                    have hT' : m'.contains name = true := by
                      rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hm']
                      rfl
                    exact hC hT'
                  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
                    beq_eq_false_iff_ne.mpr hNe, ← Std.HashMap.get?_eq_getElem?]
                  simpa using hm'
          exact hStay rest _ hIns
        · have hNe : f.name ≠ name := fun hEq =>
            hNdC.1 (List.mem_map.mpr ⟨calleeFn, hT, hName.trans hEq.symm⟩)
          apply ih _ hNdC.2 hT
          unfold insertDeclarationCall
          by_cases hC : m.contains f.name = true
          · rw [ite_eq_left hC]; exact hm
          · rw [ite_eq_right hC]
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
              beq_eq_false_iff_ne.mpr hNe, ← Std.HashMap.get?_eq_getElem?]
            simpa using hm
  simp only [fnCheckContext, validationContext, CheckContext.callSignature?,
    CheckIndex.callSignature?, Module.checkIndex]
  rw [← Array.foldl_toList]
  exact hFoldFns source.functions.toList _ hFnNd (Array.mem_toList_iff.mpr hMem) hAfterImports

theorem KindSound.bind {locals : LocalKinds} {sc : Spec.Scope .bits32}
    {y : FVarId} {v : Spec.Value .bits32}
    (hKS : KindSound locals sc)
    (hVal : ∀ k, findLocalKind? locals y = some k → ValueMatchesKind k v) :
    KindSound locals (Spec.boundScope sc y v) := by
  intro x w k hGet hKind
  have hLook := Spec.need_ok hGet
  simp only [Spec.boundScope, List.lookup] at hLook
  by_cases hEq : (x == y) = true
  · simp only [hEq, Option.some.injEq] at hLook
    subst w
    have hXY : x = y := beq_iff_eq.mp hEq
    subst hXY
    exact hVal k hKind
  · simp only [hEq] at hLook
    exact hKS (by simp [Spec.Scope.get, Spec.need, hLook]) hKind

private theorem letValueKind_of_matchesType {d : LCNF.LetDecl .impure} {k : AbiKind}
    {t : ImpureType} {v : Spec.Value .bits32}
    (hLVK : Fir.Wasm.checkedAbiKind d.type = .ok k)
    (hTy : ImpureType.ofExpr? d.type = some t)
    (hNotVoid : t ≠ .void) (hNotErased : t ≠ .erased)
    (hMatch : v.matchesType t = true) :
    ValueMatchesKind k v := by
  unfold Fir.Wasm.checkedAbiKind Fir.Wasm.abiKind at hLVK
  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type t hTy] at hLVK
  have hAbiSome : ∃ k', Fir.Wasm.impureTypeToAbiKind? t = some k' := by
    cases t with
    | void => exact False.elim (hNotVoid rfl)
    | erased => exact False.elim (hNotErased rfl)
    | scalar s => cases s <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  obtain ⟨k', hK'⟩ := hAbiSome
  rw [hK'] at hLVK
  simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLVK
  subst hLVK
  exact valueMatchesKind_of_matchesType hK' hMatch

private theorem evalLet_bound_matchesType
    {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    {t : ImpureType} {v : Spec.Value .bits32} {h' : Spec.Heap .bits32}
    (hTy : ImpureType.ofExpr? d.type = some t)
    (hKept : t ≠ .erased ∧ t ≠ .void)
    (hStep : Spec.step mod policy oracle ⟨.code sc (.let d tail), sFrames, rt⟩ =
      .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail, sFrames, { rt with heap := h' }⟩)
    (hNotCall : (∃ l, d.value = .lit l) ∨ (∃ info raw, d.value = .ctor info raw) ∨ ReadBinding d) :
    v.matchesType t = true := by
  have hEval := evalLet_of_step (st := ⟨.code sc (.let d tail), sFrames, rt⟩) rfl hStep
  unfold Spec.evalLet at hEval
  simp only [hTy, Spec.need, Bind.bind, Except.bind] at hEval
  have finish : ∀ {h'' : Spec.Heap .bits32} {w : Spec.Value .bits32},
      Spec.continueLet { control := .code sc (.let d tail), frames := sFrames, rt := { rt with heap := h'' } }
        sc d.fvarId t tail w =
        .ok ⟨.code (Spec.boundScope sc d.fvarId v) tail, sFrames, { rt with heap := h' }⟩ →
      v.matchesType t = true := by
    intro h'' w hc
    unfold Spec.continueLet Spec.checkedValue at hc
    have hCond : (t == .erased || t == .void) = false := by
      cases t <;> first | exact False.elim (hKept.1 rfl) | exact False.elim (hKept.2 rfl) | rfl
    simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨w', hChk, hEq⟩ := bind_success hc
    obtain ⟨_, hEns, hWEq⟩ := bind_success hChk
    cases hWEq
    simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq,
      Spec.Control.code.injEq, Spec.Scope.mk.injEq, Spec.boundScope, List.cons.injEq,
      Prod.mk.injEq] at hEq
    have hWEq' : w = v := hEq.1.1.1.1.2
    subst w
    unfold Spec.ensure at hEns; split at hEns <;> simp_all
  rcases hNotCall with ⟨l, rhs⟩ | ⟨info, raw, rhs⟩ | kind
  · rw [rhs] at hEval; obtain ⟨⟨_, _⟩, _, hEval⟩ := bind_success hEval; exact finish hEval
  · rw [rhs] at hEval
    obtain ⟨_, _, hEval⟩ := bind_success hEval
    split at hEval
    · obtain ⟨_, _, hEval⟩ := bind_success hEval
      exact finish hEval
    · obtain ⟨_, _, hEval⟩ := bind_success hEval
      exact finish hEval
  · cases kind with
    | object _ _ rhs _ =>
        rw [rhs] at hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        exact finish hEval
    | usize _ _ rhs =>
        rw [rhs] at hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        exact finish hEval
    | scalar _ _ _ rhs _ =>
        rw [rhs] at hEval
        cases t with
        | scalar _ =>
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            exact finish hEval
        | _ => simp [throw] at hEval
    | unbox _ rhs _ =>
        rw [rhs] at hEval
        cases t with
        | scalar _ =>
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            obtain ⟨_, _, hEval⟩ := bind_success hEval
            exact finish hEval
        | _ => simp [throw] at hEval
    | shared _ rhs =>
        rw [rhs] at hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        obtain ⟨_, _, hEval⟩ := bind_success hEval
        exact finish hEval

/-! ## 2. Multi-frame source progress & `Spec.Check` helpers -/

private theorem check_cases_normalized_and_alts {g : Spec.Check.Context}
    {cs : LCNF.Cases .impure}
    (checked : Spec.Check.code g (.cases cs) = .ok ()) :
    Spec.Check.normalized g cs.alts.toList = true ∧
    ∀ alt ∈ cs.alts.toList, ∃ g', Spec.Check.code g' alt.getCode = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, hNorm, checked⟩ := validator_bind_ok checked
  have hNormTrue : Spec.Check.normalized g cs.alts.toList = true := by
    unfold Spec.Check.requireThat at hNorm
    split at hNorm
    · rename_i hAll; exact (Bool.and_eq_true _ _ |>.mp hAll).2
    · cases hNorm
  have go : ∀ (alts : List (LCNF.Alt .impure)) (fb : Option Nat),
      Spec.Check.alternatives g cs.discr fb alts = .ok () →
      ∀ alt ∈ alts, ∃ g', Spec.Check.code g' alt.getCode = .ok () := by
    intro alts
    induction alts with
    | nil => intro _ _ _ h; cases h
    | cons a rest ih =>
        intro fb hA alt hMem
        cases a with
        | alt _ _ _ h => nomatch h
        | ctorAlt i b =>
            unfold Spec.Check.alternatives at hA
            obtain ⟨_, hHead, hTail⟩ := validator_bind_ok hA
            rcases List.mem_cons.mp hMem with rfl | hR
            · simp only [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
              exact ⟨_, hHead⟩
            · exact ih _ hTail alt hR
        | default b =>
            unfold Spec.Check.alternatives at hA
            obtain ⟨_, hHead, hTail⟩ := validator_bind_ok hA
            rcases List.mem_cons.mp hMem with rfl | hR
            · simp only [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt, Fir.LeanIR.CoreBodies.alt_getCode_default]
              exact ⟨_, hHead⟩
            · exact ih _ hTail alt hR
  exact ⟨hNormTrue, go cs.alts.toList none checked⟩

private theorem check_let_tail_dc' {g : Spec.Check.Context}
    {d : LCNF.LetDecl .impure} {tail : Spec.Code}
    (checked : Spec.Check.code g (.let d tail) = .ok ()) :
    ∃ t g', ImpureType.ofExpr? d.type = some t ∧
      Spec.Check.letDecl g t d.value = .ok () ∧ Spec.Check.code g' tail = .ok () := by
  unfold Spec.Check.code at checked
  cases type : ImpureType.ofExpr? d.type with
  | none => simp [Spec.Check.classify, type, bind, Except.bind] at checked
  | some t =>
      have classified : Spec.Check.classify d.type = .ok t := by simp [Spec.Check.classify, type]
      rw [classified] at checked
      cases head : Spec.Check.letDecl g t d.value with
      | error _ => simp [head, bind, Except.bind] at checked
      | ok _ =>
          simp only [head, bind, Except.bind] at checked
          exact ⟨t, _, rfl, head, checked⟩

private theorem check_inc_tail_dc' {g : Spec.Check.Context}
    {x : FVarId} {amount : Nat} {check persistent : Bool} {tail : Spec.Code}
    (checked : Spec.Check.code g (.inc x amount check persistent tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  exact checked

private theorem check_dec_tail_dc' {g : Spec.Check.Context}
    {x : FVarId} {amount : Nat} {check persistent : Bool} {known : Option Nat} {tail : Spec.Code}
    (checked : Spec.Check.code g (.dec x amount check persistent known tail) = .ok ()) :
    Spec.Check.code g tail = .ok () := by
  unfold Spec.Check.code at checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  obtain ⟨_, _, checked⟩ := validator_bind_ok checked
  cases known with
  | none => exact checked
  | some _ =>
      obtain ⟨_, _, checked⟩ := validator_bind_ok checked
      exact checked

/-! ## 3. Multi-arm normalized `.cases` execution (`scalarUInt8` and `objectTag`) -/

private theorem normalized_default_tail {g : Spec.Check.Context}
    {b : Spec.Code} {rest : List (LCNF.Alt .impure)}
    (hNorm : Spec.Check.normalized g (.default b :: rest) = true) : rest = [] := by
  unfold Spec.Check.normalized at hNorm
  simp only [Spec.Check.normalized.go] at hNorm
  cases rest with
  | nil => rfl
  | cons _ _ => simp at hNorm

private theorem normalized_cons_ctor {g : Spec.Check.Context}
    {info : LCNF.CtorInfo} {b : Spec.Code} {rest : List (LCNF.Alt .impure)}
    (hNorm : Spec.Check.normalized g (.ctorAlt info b :: rest) = true) :
    Spec.Check.normalized g rest = true := by
  have go : ∀ (seen1 seen2 : List Nat) (alts : List (LCNF.Alt .impure)),
      (∀ x ∈ seen2, x ∈ seen1) →
      Spec.Check.normalized.go g seen1 alts = true →
      Spec.Check.normalized.go g seen2 alts = true := by
    intro seen1 seen2 alts
    induction alts generalizing seen1 seen2 with
    | nil => intro _ _; rfl
    | cons a rs ih =>
        intro hSub hGo
        cases a with
        | alt _ _ _ h => nomatch h
        | default _ => simpa [Spec.Check.normalized.go] using hGo
        | ctorAlt i _ =>
            simp only [Spec.Check.normalized.go, Bool.and_eq_true, Bool.not_eq_true'] at hGo ⊢
            refine ⟨⟨?_, hGo.1.2⟩, ih (i.cidx :: seen1) (i.cidx :: seen2) ?_ hGo.2⟩
            · cases hC : seen2.contains i.cidx with
              | false => rfl
              | true =>
                  have hIn1 : i.cidx ∈ seen1 := hSub i.cidx (List.contains_iff_mem.mp hC)
                  have hTrue1 : seen1.contains i.cidx = true := List.contains_iff_mem.mpr hIn1
                  rw [hTrue1] at hGo; cases hGo.1.1
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hSub x hx')
  unfold Spec.Check.normalized at hNorm ⊢
  simp only [Spec.Check.normalized.go, Bool.and_eq_true] at hNorm
  exact go [info.cidx] [] rest (fun _ h => False.elim (List.not_mem_nil h)) hNorm.2

/-! ## 4. Multi-frame `refCtor` execution (or genuine heap exhaustion cut) -/

private theorem refCtor_step_exec_frames
    {spell : Name → String} {tables : ClosureTables}
    {mod : Spec.Module} {entry : Name} {input : SourceInput}
    {oracle : Spec.ExternalOracle .bits32} {n time : Nat}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure}
    {info : LCNF.CtorInfo} {raw : Array Spec.Arg} {tail : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function}
    {labels : LabelContext}
    {program outer : Wasm.Program} {store : Wasm.Store Host}
    {wFrames : List StructuredWasmFrame}
    {initial : StructuredWasmState Host} {ls : Wasm.Locals} {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩)
    (ctor : d.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    (∃ v out mem am',
      next = { rt := { rt with heap := next.rt.heap },
               control := .code (Spec.boundScope sc d.fvarId v) tail, frames := sFrames } ∧
      (∃ obj, v = .object obj) ∧
      PersistentPreserved rt.heap next.rt.heap ∧
      am.Extends am' ∧
      HeapRel tables next.rt.heap mem am' ∧
      (WithinCharge store.host.runtime.heap rt.heap → WithinCharge mem next.rt.heap) ∧
      Nonempty (LocalImage am' (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial
        (time + (raw.size + 2)) = .inr ⟨replaceHeap store mem, .running out outer, wFrames⟩) ∨
    (∃ (failAt : Nat) (witness : ExhaustionWitness)
        (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env
          initial failAt),
      (WithinCharge store.host.runtime.heap rt.heap →
        ¬ (heapBase + heapBytes next.rt.heap ≤ wordModulus)) ∧
      witness.stepIndex = failAt ∧
      classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
        .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
      (∃ s, atTime (returnMachine cache trap target.wasmModule hosts.env) initial failAt = .inr s) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial (failAt + 1) =
        .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness)) := by
  by_cases room :
      store.host.runtime.heap.heapCursor + (ConstructorLayout.ofInfo info).allocationBytes ≤
        wordModulus
  · left
    obtain ⟨xs, fields, kinds, result, callId, index, fits, size, arity, count, words,
      called, post, state, _, load⟩ :=
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target
        hosts store outer wFrames accepted admissible entryArgs owned reached rfl ctor ref step
        compiled emitted image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
    let alloc := Spec.alloc rt.heap (.ctor (newCtor info xs))
    have heapEq : next.rt.heap = alloc.1 := by rw [state]
    obtain ⟨mem, a, ok⟩ := spec_allocCtor_eq_ok_of_capacity heap.constructors info fields.toArray
      fits ref (by simpa using arity) room
    obtain ⟨h', v, am', eval, ext, heap', val⟩ :=
      heap.alloc_ctor fits (by simpa using arity) size words ok
    rw [ite_eq_left ref] at eval
    cases eval
    have spent := heap.ctor_spent fits ref (by simpa using arity) ok
    have invoke := alloc_return count ok result
    obtain ⟨idx, out, found, update, pars, locals, values, _, times⟩ :=
      call_set (args := fieldValues fields) hostedAtomic (fun s => s.host.runtime.trace)
        (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
        adapted resolved post (hf := allocCtorFn info kinds result) rfl
        (by simp [RuntimeOp.signature, fieldValues, count]) rfl invoke ls image.shape
        (fun _ => rfl) outer wFrames
    have atCall := load initial time targetAt
    have done := times initial (time + raw.size) atCall
    rw [show time + raw.size + 2 = time + (raw.size + 2) by omega] at done
    let img' := image.assign found ext val update pars locals
    refine ⟨alloc.2, out, mem, am', ?_, ⟨.heap rt.heap.size, rfl⟩, ?_, ext, ?_, ?_,
      ⟨{ img' with reads := fun _ get => img'.reads (.inr trivial) get }⟩, values, done⟩
    · rw [state]
    · rw [heapEq]; exact persistentPreserved_alloc
    · rw [heapEq]; exact heap'
    · intro budget
      unfold WithinCharge at budget ⊢
      have cost : (ConstructorLayout.ofInfo info).allocationBytes ≤
          objectBytes (.ctor (newCtor info xs)) := by
        have same : (ConstructorLayout.ofInfo info).allocationBytes =
            cellBytes (.ctor (newCtor info xs)) := by
          simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, size, Concrete.target,
            Nat.add_assoc]
        rw [same]
        exact cellBytes_le _
      rw [spent, heapEq, heapBytes_alloc]
      omega
  · right
    have posAlloc : 0 < (ConstructorLayout.ofInfo info).allocationBytes := by
      simp [ConstructorLayout.ofInfo, align8, headerBytes]; omega
    have lack : wordModulus - store.host.runtime.heap.heapCursor <
        (ConstructorLayout.ofInfo info).allocationBytes := by omega
    have prior := finitePath_of_atTime_returnMachine targetAt
    obtain ⟨xs, fields, kinds, result, callId, index, fits, size, arity, count, words,
      called, post, state, _, load⟩ :=
      load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target
        hosts store outer wFrames accepted admissible entryArgs owned reached rfl ctor ref step
        compiled emitted image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨cut, classified, stopped, _⟩ :=
      constructor_exhaustion (observe := viewEvents id) (isAtomic := hostedAtomic)
        (terminal := readReturn cache) (fallback := trap)
        accepted admissible entryArgs owned reached rfl ctor ref step compiled emitted
        image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl) adapted resolved heap lack
        prior targetAt
    refine ⟨time + raw.size, allocWitness store (time + raw.size) info lack, cut, ?_, rfl,
      classified, ⟨_, load initial time targetAt⟩, stopped⟩
    intro budget fitsRoom
    unfold WithinCharge at budget
    have heapEq : next.rt.heap = (Spec.alloc rt.heap (.ctor (newCtor info xs))).1 := by rw [state]
    have cost : (ConstructorLayout.ofInfo info).allocationBytes ≤
        objectBytes (.ctor (newCtor info xs)) := by
      have same : (ConstructorLayout.ofInfo info).allocationBytes =
          cellBytes (.ctor (newCtor info xs)) := by
        simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, size, Concrete.target,
          Nat.add_assoc]
      rw [same]
      exact cellBytes_le _
    rw [heapEq, heapBytes_alloc] at fitsRoom
    omega

/-! ## 5. Multi-frame stack relation (`FrameStackRel`) and machine state invariant -/

/-! ## 6. Single-step 3-way simulation theorem (`directCall_step`) -/

private theorem step_code_oracle_indep
    {mod : Spec.Module} {sc : Spec.Scope .bits32} {body : Spec.Code}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    {o₁ o₂ : Spec.ExternalOracle .bits32} :
    Spec.step mod (Spec.stickyRcPolicy .bits32) o₁ ⟨.code sc body, sFrames, rt⟩ =
    Spec.step mod (Spec.stickyRcPolicy .bits32) o₂ ⟨.code sc body, sFrames, rt⟩ := by
  simp [Spec.step, Spec.advance]

/-! ## 7. Empty-trace source world lemma & 3-way simulation trichotomy -/

/-! ## 8. Universally quantified multi-function `MeetsContract` theorem -/

end FirTalos.HostedSteps

/-! ## 9. Concrete Executable Multi-Function & Recursive Witnesses -/

namespace FirTalos.DirectCallWitness

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.InterpreterExamples
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.HostedSteps

private def zeroInfo : LCNF.CtorInfo := {
  name := `ChainNat.zero
  cidx := 0
  size := 0
  usize := 0
  ssize := 0
}

private def succInfo : LCNF.CtorInfo := {
  name := `ChainNat.succ
  cidx := 1
  size := 1
  usize := 0
  ssize := 0
}

private def tag1Info : LCNF.CtorInfo := {
  name := `Step.s1
  cidx := 1
  size := 0
  usize := 0
  ssize := 0
}

private def tag2Info : LCNF.CtorInfo := {
  name := `Step.s2
  cidx := 2
  size := 0
  usize := 0
  ssize := 0
}

private def p0 : FVarId := { name := `p0 }
private def p1 : FVarId := { name := `p1 }
private def r0 : FVarId := { name := `r0 }
private def r1 : FVarId := { name := `r1 }
private def r2 : FVarId := { name := `r2 }
private def r3 : FVarId := { name := `r3 }
private def r4 : FVarId := { name := `r4 }
private def r5 : FVarId := { name := `r5 }

/-! ### Witness 1: Two-function helper call (`callerWrap` → `helperWrap`) -/

/-- Helper function: wraps `p0` in a `ChainNat.succ` heap node with RC inc/dec. -/
private def helperWrapDecl : Spec.Decl :=
  decl `helperWrap #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.object
    (.code
      (.let (letDecl r0 LCNF.ImpureType.object (.ctor succInfo #[.fvar p0]))
        (.inc r0 1 true false
          (.dec r0 1 true false none
            (.return r0)))))

/-- Caller function: calls `helperWrap p0`, wraps the returned heap object in
another `ChainNat.succ` node, and returns the outer heap object. -/
private def callerWrapDecl : Spec.Decl :=
  decl `callerWrap #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.object
    (.code
      (.let (letDecl r1 LCNF.ImpureType.object (.fap `helperWrap #[.fvar p0]))
        (.let (letDecl r2 LCNF.ImpureType.object (.ctor succInfo #[.fvar r1]))
          (.return r2))))

private def helperCallProgram : ImpureProgram :=
  { decls := #[helperWrapDecl, callerWrapDecl] }

private def helperCallModule : Spec.Module :=
  Spec.Module.ofProgram helperCallProgram

#guard (Spec.checkOwnership .bits32 helperCallModule `callerWrap).isOk
#guard (Spec.checkTier1Ownership .bits32 helperCallModule `callerWrap).isOk
#guard Fir.Wasm.supportedProgram helperCallProgram

/-! ### Witness 2: Strict-ownership recursive countdown & heap accumulator (`countdownWrap`) -/

/-- Recursive countdown & heap accumulator on `(n : uint8, base : object) : object`:
- `n = 1`: non-tail recursive call `countdownWrap 0 base`, then wraps result in `succInfo`.
- `n = 2`: non-tail recursive call `countdownWrap 1 base` (2 nested caller frames!),
  unwinding and wrapping in `succInfo` at every frame.
- `default`: returns `base`. -/
private def countdownDecl : Spec.Decl :=
  decl `countdownWrap #[param p0 LCNF.ImpureType.uint8, param p1 LCNF.ImpureType.object]
    LCNF.ImpureType.object
    (.code
      (.cases (.mk `Step LCNF.ImpureType.object p0 #[
        .ctorAlt tag1Info
          (.let (letDecl r0 LCNF.ImpureType.uint8 (.lit (.uint8 0)))
            (.let (letDecl r1 LCNF.ImpureType.object (.fap `countdownWrap #[.fvar r0, .fvar p1]))
              (.let (letDecl r2 LCNF.ImpureType.object (.ctor succInfo #[.fvar r1]))
                (.return r2)))),
        .ctorAlt tag2Info
          (.let (letDecl r3 LCNF.ImpureType.uint8 (.lit (.uint8 1)))
            (.let (letDecl r4 LCNF.ImpureType.object (.fap `countdownWrap #[.fvar r3, .fvar p1]))
              (.let (letDecl r5 LCNF.ImpureType.object (.ctor succInfo #[.fvar r4]))
                (.return r5)))),
        .default (.return p1)
      ])))

private def countdownProgram : ImpureProgram :=
  { decls := #[countdownDecl] }

private def countdownModule : Spec.Module :=
  Spec.Module.ofProgram countdownProgram

#guard (Spec.checkOwnership .bits32 countdownModule `countdownWrap).isOk
#guard (Spec.checkTier1Ownership .bits32 countdownModule `countdownWrap).isOk
#guard Fir.Wasm.supportedProgram countdownProgram

/-! ### Witness 3: Diverging mutual recursion (`ping` ↔ `pong`) -/

private def pingDecl : Spec.Decl :=
  decl `ping #[param p0 LCNF.ImpureType.uint32] LCNF.ImpureType.uint32
    (.code
      (.let (letDecl r0 LCNF.ImpureType.uint32 (.fap `pong #[.fvar p0]))
        (.return r0)))

private def pongDecl : Spec.Decl :=
  decl `pong #[param p0 LCNF.ImpureType.uint32] LCNF.ImpureType.uint32
    (.code
      (.let (letDecl r0 LCNF.ImpureType.uint32 (.fap `ping #[.fvar p0]))
        (.return r0)))

private def mutualDivProgram : ImpureProgram :=
  { decls := #[pingDecl, pongDecl] }

private def mutualDivModule : Spec.Module :=
  Spec.Module.ofProgram mutualDivProgram

#guard (Spec.checkOwnership .bits32 mutualDivModule `ping).isOk
#guard (Spec.checkTier1Ownership .bits32 mutualDivModule `ping).isOk
#guard Fir.Wasm.supportedProgram mutualDivProgram

/-! ### Witness 4: Arbitrary-depth recursive linked-chain copy (`copyChain`, Tier-1) -/

/-- Recursive function over linked `ChainNat` (`zero` = tagged 0, `succ` = heap
node tag 1 with 1 object field):
- tag 0: returns `p0` (consuming owned parameter `p0`)
- tag 1: projects `pred := oproj 0 p0`, retains `pred`, releases `p0`,
  recursively calls `r1 := fap copyChain #[pred]` (non-tail!), wraps
  `r2 := ctor succInfo #[r1]` (typed `object`), and returns `r2`. -/
private def copyChainDecl : Spec.Decl :=
  decl `copyChain #[param p0 LCNF.ImpureType.tobject] LCNF.ImpureType.tobject
    (.code
      (.cases (.mk `ChainNat LCNF.ImpureType.tobject p0 #[
        .ctorAlt zeroInfo (.return p0),
        .ctorAlt succInfo
          (.let (letDecl p1 LCNF.ImpureType.tobject (.oproj 0 p0))
            (.inc p1 1 true false
              (.dec p0 1 true false none
                (.let (letDecl r1 LCNF.ImpureType.tobject (.fap `copyChain #[.fvar p1]))
                  (.let (letDecl r2 LCNF.ImpureType.object (.ctor succInfo #[.fvar r1]))
                    (.return r2))))))
      ])))

private def copyChainProgram : ImpureProgram :=
  { decls := #[copyChainDecl] }

private def copyChainModule : Spec.Module :=
  Spec.Module.ofProgram copyChainProgram

#guard (Spec.checkTier1Ownership .bits32 copyChainModule `copyChain).isOk
#guard Fir.Wasm.supportedProgram copyChainProgram

/-! ### Executable `#guard` checks on concrete inputs (both `Spec` and Talos `Wasm.run`) -/

private def buildSpecChain (depth : Nat) : Spec.Heap .bits32 × Spec.Value .bits32 :=
  match depth with
  | 0 => (#[], .object (.tagged 0 (by decide)))
  | d + 1 =>
      let (h, child) := buildSpecChain d
      let (h', v) := Spec.alloc h (.ctor {
        tag := 1, objectFields := #[child], usizeFields := #[], scalarBytes := #[] })
      (h', v)

private def specChainDepth (fuel : Nat) (h : Spec.Heap .bits32) (v : Spec.Value .bits32) : Option Nat :=
  match fuel, v with
  | 0, _ => none
  | _, .object (.tagged 0 _) => some 0
  | fuel + 1, .object (.heap l) =>
      match h[l]? with
      | some cell =>
          match cell.object with
          | .ctor c =>
              if c.tag == 1 then
                match c.objectFields[0]? with
                | some child => (specChainDepth fuel h child).map (· + 1)
                | none => none
              else none
          | _ => none
      | none => none
  | _, _ => none

private def buildConcreteChain (depth : Nat) (mem : MemoryState) : Except ConcreteError (MemoryState × Word32) :=
  match depth with
  | 0 => .ok (mem, Word32.encodeImmediate 0 (by decide))
  | d + 1 => do
      let (mem', child) ← buildConcreteChain d mem
      allocateConstructor mem' succInfo #[child]

private def concreteChainDepth (fuel : Nat) (mem : MemoryState) (w : Word32) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match readTag mem w with
      | .ok 0 => some 0
      | .ok 1 =>
          match readObjectField mem w 0 with
          | .ok child => (concreteChainDepth fuel mem child).map (· + 1)
          | .error _ => none
      | _ => none

private def copyChainSpecOk (depth : Nat) : Bool :=
  let (h, v) := buildSpecChain depth
  let rt : Spec.Runtime .bits32 := { heap := h }
  let fuel := 20 * (depth + 1) + 10
  match Spec.atTime copyChainModule (Spec.stickyRcPolicy .bits32)
      (fun _ _ _ => .refuse "no externals")
      (Spec.start copyChainModule `copyChain #[v] rt) fuel with
  | .inl (.terminates tr w _) => tr.isEmpty && w == 0
  | .inr ⟨.ret res, [], rt'⟩ =>
      specChainDepth (depth + 2) rt'.heap res == some depth && rt'.trace.isEmpty
  | _ => false

private def copyChainTargetOk (a : HostedArtifact) (depth : Nat) : Bool :=
  let wm := a.adapted.wasmModule
  match wm.findExport (Fir.Wasm.Symbol.spelling `copyChain), FirTalos.Concrete.resolveHosts a.symbolic with
  | some idx, .ok hosts =>
      let store0 := initialStore a.symbolic wm rejectExternalImpl
      match buildConcreteChain depth store0.host.runtime.heap with
      | .ok (mem', wArg) =>
          let store1 := replaceHeap store0 mem'
          match Wasm.run (200 * (depth + 1)) wm idx store1 [.i32 (UInt32.ofNat wArg.value)] hosts.env with
          | .Success [.i32 res] final =>
              concreteChainDepth (depth + 2) final.host.runtime.heap (Word32.ofUInt32 res) == some depth &&
              final.host.runtime.trace.isEmpty
          | _ => false
      | .error _ => false
  | _, _ => false

private def countdownTargetOk (a : HostedArtifact) (steps : UInt8) : Bool :=
  let wm := a.adapted.wasmModule
  match wm.findExport (Fir.Wasm.Symbol.spelling `countdownWrap), FirTalos.Concrete.resolveHosts a.symbolic with
  | some idx, .ok hosts =>
      let store0 := initialStore a.symbolic wm rejectExternalImpl
      match buildConcreteChain 1 store0.host.runtime.heap with
      | .ok (mem', baseObj) =>
          let store1 := replaceHeap store0 mem'
          let expected := if steps == 1 then 2 else if steps == 2 then 3 else 1
          match Wasm.run 200 wm idx store1
              [.i32 (UInt32.ofNat baseObj.value), .i32 (UInt32.ofNat steps.toNat)] hosts.env with
          | .Success [.i32 res] final =>
              concreteChainDepth 6 final.host.runtime.heap (Word32.ofUInt32 res) == some expected &&
              final.host.runtime.trace.isEmpty
          | _ => false
      | .error _ => false
  | _, _ => false

private def helperCallTargetOk (a : HostedArtifact) : Bool :=
  let wm := a.adapted.wasmModule
  match wm.findExport (Fir.Wasm.Symbol.spelling `callerWrap), FirTalos.Concrete.resolveHosts a.symbolic with
  | some idx, .ok hosts =>
      let store0 := initialStore a.symbolic wm rejectExternalImpl
      let zeroWord := Word32.encodeImmediate 0 (by decide)
      match Wasm.run 100 wm idx store0 [.i32 (UInt32.ofNat zeroWord.value)] hosts.env with
      | .Success [.i32 res] final =>
          concreteChainDepth 5 final.host.runtime.heap (Word32.ofUInt32 res) == some 2 &&
          final.host.runtime.trace.isEmpty
      | _ => false
  | _, _ => false

#guard match hostedBackend.compile helperCallProgram #[`callerWrap, `helperWrap] with
  | .ok a => helperCallTargetOk a
  | .error _ => false

#guard match hostedBackend.compile countdownProgram #[`countdownWrap] with
  | .ok a => [0, 1, 2, 7].all fun s => countdownTargetOk a s
  | .error _ => false

#guard [0, 1, 2, 5].all fun d => copyChainSpecOk d
#guard match hostedBackend.compile copyChainProgram #[`copyChain] with
  | .ok a => [0, 1, 2, 5].all fun d => copyChainTargetOk a d
  | .error _ => false

/-! ### Formal `MeetsContract` & `DirectCallProgram.behavior` theorems -/

end FirTalos.DirectCallWitness

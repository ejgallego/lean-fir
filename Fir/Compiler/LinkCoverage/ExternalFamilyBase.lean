import Fir.Compiler.LinkCoverage.Plan1Ext
import Fir.Compiler.LinkCoverage.ExtNatProbe

/-!
# Modular External-Family Linking Coverage (`OutOfLineExternalFamily` & `ExtFamilySuite`)

Generalizes Stage 4 `Covers (binaryBackend)` (`Fir.Compiler.LinkCoverageGeneral`) from
extern-free core+closures programs to programs declaring **resident external primitives**.

## Modular Architecture
- `OutOfLineExternalFamily` covers the resident helpers installed by one external
  `ResidentLinker.Step`. The probe also accounts for the two inline Array updates,
  including the locals they reserve and the calls to their cold paths.
- `ExtFamilySuite`: composes any mutually disjoint collection of `OutOfLineExternalFamily`s
  across the 12 external step slots of `plan2Batch`.
- `plan2_ok_of_ext_suite`: proves `rlApplyPersistentPlan plan2Batch m3 = .ok m4` with
  `validateModule m4 = .ok ()`, `CacheGlobalsBacked m4`, `m4.imports = #[]`, and
  `m4.runtimeOperations = #[]`.
- `linkModule_and_finalize_ok_of_ext_suite`, `link_ok_of_general_ext_accepted`, and
  `compileBinaryArtifact_ok_of_general_ext_accepted`: compose `Plan1Ext`, `plan2_ok_of_ext_suite`,
  `Batch2.helperTailCalls_ok_of_post_plan2`, `Validation.pruneToExports_ok_of_validated_closed`,
  `Validation.reserveRange_ok_of_general_linked`, and `EncodeCoverage` end-to-end.
-/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

theorem array_append_left_cancel {α : Type} {a b c d : Array α}
    (hSz : a.size = c.size) (h : a ++ b = c ++ d) : b = d := by
  have hL : a.toList ++ b.toList = c.toList ++ d.toList := by
    rw [← Array.toList_append, ← Array.toList_append, h]
  exact Array.ext' ((List.append_inj hL (by simpa using hSz)).2)

/-! ## Section 1: Core Helper Signatures, Plan 2 Probe Shape, and Plugin Contracts -/

/-- Any `Instruction.mapCalls f g` that fixes all `fir_*` names is the identity on
instructions satisfying `callsAllFirList` and `NoRuntimeOpInstr`. -/
theorem mapCalls_id_of_callsAllFir
    (f : Name → Name) (g : RuntimeOp → Option Name)
    (hFix : ∀ n, isFirSimpleName n = true → f n = n) :
    ∀ xs : List Instruction, callsAllFirInstr.callsAllFirList xs = true →
      (∀ x ∈ xs, NoRuntimeOpInstr x) →
      xs.map (Instruction.mapCalls f g) = xs := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hCF hNR; cases xs with
      | nil => rfl
      | cons hd tl =>
          simp only [callsAllFirInstr.callsAllFirList, Bool.and_eq_true] at hCF
          rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl hCF.2
            (fun y hy => hNR y (List.mem_cons_of_mem _ hy))]
          congr 1
          have hNHd := hNR hd List.mem_cons_self
          cases hd with
          | call t =>
              cases t with
              | declaration c =>
                  simp only [callsAllFirInstr] at hCF
                  simp [Instruction.mapCalls, hFix c hCF.1]
              | runtime _ => unfold NoRuntimeOpInstr at hNHd; exact False.elim hNHd
          | block _ b | loop _ b =>
              simp only [callsAllFirInstr] at hCF
              unfold NoRuntimeOpInstr at hNHd
              simp only [Instruction.mapCalls]; congr 1
              exact ih (sizeOf b) (by simp +arith) b rfl hCF.1 hNHd
          | ifElse t e =>
              simp only [callsAllFirInstr, Bool.and_eq_true] at hCF
              unfold NoRuntimeOpInstr at hNHd
              simp only [Instruction.mapCalls]; congr 1
              · exact ih (sizeOf t) (by simp +arith) t rfl hCF.1.1 hNHd.1
              · exact ih (sizeOf e) (by simp +arith) e rfl hCF.1.2 hNHd.2
          | _ => simp [Instruction.mapCalls]

theorem sb_big_flt_callsAllFir :
    (∀ op f, rsbRuntimeFn op = .ok f → callsAllFirInstr.callsAllFirList f.body = true) ∧
    (∀ f ∈ plan2BigHelpers.toList, callsAllFirInstr.callsAllFirList f.body = true) ∧
    (∀ op f, (∀ w o k, op ≠ .scalarProj w o k) → rfRuntimeFn op = .ok f → callsAllFirInstr.callsAllFirList f.body = true) ∧
    (∀ op nm, rsbRuntimeName? op = some nm → isFirSimpleName nm = true) ∧
    (∀ op nm, (∀ w o k, op ≠ .scalarProj w o k) → rfRuntimeName? op = some nm → isFirSimpleName nm = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro op f hFn
    cases op with
    | box sk rk =>
        cases sk <;> cases rk <;>
          (unfold rsbRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn) <;>
          first | exact (by decide +kernel) | (subst hFn; decide +kernel)
    | unbox sk =>
        cases sk <;>
          (unfold rsbRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn) <;>
          first | exact (by decide +kernel) | (subst hFn; decide +kernel)
    | _ => unfold rsbRuntimeFn at hFn; simp [throw, throwThe, MonadExceptOf.throw] at hFn
  · have hAll : (plan2BigHelpers.toList.all fun f => callsAllFirInstr.callsAllFirList f.body) = true := by decide +kernel
    exact fun f hf => List.all_eq_true.mp hAll f hf
  · intro op f hNS hFn
    cases op with
    | box sk rk =>
        cases sk <;> cases rk <;>
          (unfold rfRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn) <;>
          first | exact (by decide +kernel) | (subst hFn; decide +kernel)
    | unbox sk =>
        cases sk <;>
          (unfold rfRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn) <;>
          first | exact (by decide +kernel) | (subst hFn; decide +kernel)
    | scalarProj w o k => exact False.elim (hNS w o k rfl)
    | _ => unfold rfRuntimeFn at hFn; simp [throw, throwThe, MonadExceptOf.throw] at hFn
  · intro op nm hN
    cases op with
    | box sk rk =>
        cases sk <;> cases rk <;>
          (unfold rsbRuntimeName? at hN; try cases hN) <;>
          decide +kernel
    | unbox sk =>
        cases sk <;>
          (unfold rsbRuntimeName? at hN; try cases hN) <;>
          decide +kernel
    | _ => unfold rsbRuntimeName? at hN; cases hN
  · intro op nm hNS hN
    cases op with
    | box sk rk =>
        cases sk <;> cases rk <;>
          (unfold rfRuntimeName? at hN; try cases hN) <;>
          decide +kernel
    | unbox sk =>
        cases sk <;>
          (unfold rfRuntimeName? at hN; try cases hN) <;>
          decide +kernel
    | scalarProj w o k => exact False.elim (hNS w o k rfl)
    | _ => unfold rfRuntimeName? at hN; cases hN

theorem list_mapM_congr_left {ε α β : Type} {f g : α → Except ε β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | a :: tl, h => by
      rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self,
        list_mapM_congr_left (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem array_mapM_eq_ok_toList {ε α β : Type} {f : α → Except ε β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) : xs.toList.mapM f = .ok ys.toList := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hL : xs.toList.mapM f with
  | error _ => rw [hL] at h; simp [Functor.map, Except.map] at h
  | ok zs =>
      rw [hL] at h; simp only [Functor.map, Except.map, Except.ok.injEq] at h
      subst h; rfl

theorem list_findSome?_eq_some_mem {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
      simp only [List.findSome?_cons] at h
      cases hF : f hd with
      | some v => rw [hF] at h; cases h; exact ⟨hd, List.mem_cons_self, hF⟩
      | none =>
          rw [hF] at h; obtain ⟨a, ha, hFa⟩ := ih h
          exact ⟨a, List.mem_cons_of_mem _ ha, hFa⟩

/-- Core resident helpers guaranteed to be installed in a post-Plan-2 module `m`
with their canonical signatures by Plan 1 + `.numericAvailable` + `.bigNumeric`. -/
structure CoreHelpersInModule (m : Fir.Wasm.Module) : Prop where
  mem : m.memory = some ResidentRuntime.residentMemory
  frontier : m.checkIndex.callSignature? (.declaration ResidentAllocator.frontierName) =
    some (ResidentAllocator.frontierFunction 0).signature
  setFrontier : m.checkIndex.callSignature? (.declaration ResidentAllocator.setFrontierName) =
    some (ResidentAllocator.setFrontierFunction 0).signature
  alloc : m.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
    some (ResidentAllocator.allocateFunction 0).signature
  recycle : m.checkIndex.callSignature? (.declaration ResidentAllocator.recycleName) =
    some (ResidentAllocator.recycleFunction 0).signature
  oom : m.checkIndex.callSignature? (.declaration ResidentAllocator.oomTrapName) =
    some (ResidentAllocator.oomTrapFunction 0).signature
  incOnce : m.checkIndex.callSignature? (.declaration ResidentReferenceCount.incrementOnceName) =
    some rrcIncOnceFn.signature
  decOnce : m.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
    some decOnceStub.signature
  bigHelpers : ∀ f ∈ plan2BigHelpers.toList,
    m.checkIndex.callSignature? (.declaration f.name) = some f.signature

namespace ArrayCoverage

open Lean Elab Command in
local elab "array_private " decl:ident " as " aliasName:ident : command => do
  let base := `Fir.Wasm.Emit.ResidentArray
  let hidden := mkPrivateNameCore base (base ++ decl.getId)
  let nm := if (← getEnv).contains hidden then hidden else base ++ decl.getId
  unless (← getEnv).contains nm do throwError "missing declaration {nm}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ aliasName.getId) nm

array_private trustedSetCallSiteRewrite as rawSet
array_private trustedSetBangCallSiteRewrite as rawSetBang

def setRewrite : ResidentCallSite.Rewrite := ResidentArray.trustedCallSiteRewrites[0]!

def setBangRewrite : ResidentCallSite.Rewrite := ResidentArray.trustedCallSiteRewrites[1]!

open InlineProof (bodySafe)

theorem bothSafe : bodySafe setRewrite = true ∧ bodySafe setBangRewrite = true := by
  change bodySafe rawSet = true ∧ bodySafe rawSetBang = true
  have h1 : ResidentArray.externalName `Array.set = ExtNames.plainExtName `Array.set :=
    ExtNames.externalName_eq_plain (by decide +kernel)
  have h2 : ResidentArray.externalName `Array.set! = ExtNames.plainExtName `Array.set! :=
    ExtNames.externalName_eq_plain (by decide +kernel)
  simp only [rawSet, rawSetBang, h1, h2]
  decide +kernel

theorem rewrite_safe (r : ResidentCallSite.Rewrite) (h : r = setRewrite ∨ r = setBangRewrite) :
    (∀ i ∈ r.body, NoRuntimeOpInstr i) ∧ callsAllFirInstr.callsAllFirList r.body = true := by
  have safe : bodySafe r = true := h.elim (fun h => h.symm ▸ bothSafe.1) (fun h => h.symm ▸ bothSafe.2)
  simp only [bodySafe, Bool.and_eq_true] at safe
  exact ⟨fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp safe.1.1 i hi), safe.2⟩

end ArrayCoverage

theorem SiteTable.rewrite_safe (r : ResidentCallSite.Rewrite)
    (h : r ∈ SiteTable.all.toList) :
    (∀ i ∈ r.body, NoRuntimeOpInstr i) ∧ callsAllFirInstr.callsAllFirList r.body = true := by
  rcases SiteTable.cases_mem r h with num | arr
  · have safe := List.all_eq_true.mp InlineProof.numericSafe r num
    simp only [InlineProof.bodySafe, Bool.and_eq_true] at safe
    exact ⟨fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp safe.1.1 i hi), safe.2⟩
  · change r ∈ [ArrayCoverage.setRewrite, ArrayCoverage.setBangRewrite] at arr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at arr
    exact ArrayCoverage.rewrite_safe _ arr

theorem SiteTable.not_singleton (r : ResidentCallSite.Rewrite)
    (h : r ∈ SiteTable.all.toList) : r.body.length ≠ 1 := by
  have inv : SiteTable.all.toList.all (fun r => r.body.length != 1) = true := by decide +kernel
  exact bne_iff_ne.mp (List.all_eq_true.mp inv r h)

def plan2Block (rt : RuntimeOp → Option Name) (ext : Name → Option Name) :
    CallTarget → List Instruction
  | .runtime op => [.call (match rt op with | some nm => .declaration nm | none => .runtime op)]
  | .declaration d => match ext d with
    | some nm => resolvedBody d nm
    | none => [.call (.declaration d)]

theorem resolvedBody_nr (d n : Name) : ∀ i ∈ resolvedBody d n, NoRuntimeOpInstr i := by
  unfold resolvedBody
  split
  · rename_i r h
    exact (SiteTable.rewrite_safe r (SiteTable.found h).1).1
  · simp [NoRuntimeOpInstr]

theorem resolvedBody_map (d n : Name) (f : Name → Name) (g : RuntimeOp → Option Name)
    (fix : ∀ x, isFirSimpleName x = true → f x = x) (keep : f n = n) :
    (resolvedBody d n).map (Instruction.mapCalls f g) = resolvedBody d n := by
  unfold resolvedBody
  split
  · rename_i r h
    obtain ⟨nr, cf⟩ := SiteTable.rewrite_safe r (SiteTable.found h).1
    exact mapCalls_id_of_callsAllFir _ _ fix _ cf nr
  · simp [Instruction.mapCalls, keep]

theorem plan2Block_decl_nr (rt : RuntimeOp → Option Name) (ext : Name → Option Name) (d : Name) :
    ∀ x ∈ plan2Block rt ext (.declaration d), NoRuntimeOpInstr x := by
  rw [plan2Block]; split
  · exact resolvedBody_nr _ _
  · simp [NoRuntimeOpInstr]

theorem plan2Block_decl_map (rt : RuntimeOp → Option Name) (ext : Name → Option Name)
    (d : Name) (g : RuntimeOp → Option Name) :
    (plan2Block rt ext (.declaration d)).map (Instruction.mapCalls id g) =
      plan2Block rt ext (.declaration d) := by
  rw [plan2Block]; split
  · exact resolvedBody_map _ _ _ _ (fun _ _ => rfl) rfl
  · simp [Instruction.mapCalls]

/-- Canonical Plan 2 rewrite probe for runtime operations and external
declarations. Each labelled block retains the whole replacement sequence. -/
def plan2ExtProbe (opsAll : Array RuntimeOp) (extDecls : Array Name)
    (rtLookup : RuntimeOp → Option Name) (extLookup : Name → Option Name) : Function := {
  name := rlRewriteProbeName
  params := #[]
  results := #[]
  locals := plan2ProbeLocals extDecls extLookup
  body := (opsAll.toList.map CallTarget.runtime ++ extDecls.toList.map CallTarget.declaration).zipIdx.map
    fun p => .block (rlRewriteProbeLabel p.2) (plan2Block rtLookup extLookup p.1) }

theorem plan2ExtProbe_congr (ops : Array RuntimeOp) (decls : Array Name)
    (rt : RuntimeOp → Option Name) (ext ext' : Name → Option Name)
    (eq : ∀ d ∈ decls.toList, ext d = ext' d) :
    plan2ExtProbe ops decls rt ext = plan2ExtProbe ops decls rt ext' := by
  simp only [plan2ExtProbe, plan2ProbeLocals_congr decls ext ext' (fun d hd _ => eq d hd)]
  congr 1; apply List.map_congr_left; intro ⟨t, i⟩ h
  have ht := mem_fst_of_mem_zipIdx h
  cases t with
  | runtime _ => rfl
  | declaration d =>
    have hd : d ∈ decls.toList := by simpa using ht
    simp only [plan2Block, eq d hd]

theorem plan2ExtProbe_initial (opsAll : Array RuntimeOp) (extDecls : Array Name)
    (rt : RuntimeOp → Option Name) :
    plan2ExtProbe opsAll extDecls rt (fun _ => none) = {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
      body := (opsAll.toList.map CallTarget.runtime ++ extDecls.toList.map CallTarget.declaration).zipIdx.map
        fun p => .block (rlRewriteProbeLabel p.2) [.call (match p.1 with
          | .runtime op => match rt op with | some nm => .declaration nm | none => .runtime op
          | .declaration d => .declaration d)] } := by
  simp only [plan2ExtProbe, plan2ProbeLocals_empty]
  congr 1; apply List.map_congr_left; intro ⟨t, i⟩ _; cases t <;> rfl

theorem collectRuntimeOps_plan2ExtProbe_ext_irrel
    (opsAll : Array RuntimeOp) (extDecls : Array Name)
    (rtLookup : RuntimeOp → Option Name) (ext1 ext2 : Name → Option Name) :
    collectRuntimeOps #[plan2ExtProbe opsAll extDecls rtLookup ext1] =
      collectRuntimeOps #[plan2ExtProbe opsAll extDecls rtLookup ext2] := by
  have go : ∀ (xs : List (CallTarget × Nat)) (acc : Array RuntimeOp × Std.HashSet RuntimeOp),
      (xs.map fun p => Instruction.block (rlRewriteProbeLabel p.2) (plan2Block rtLookup ext1 p.1)).foldl
        collectRuntimeOpsFrom.collectInstruction acc =
      (xs.map fun p => Instruction.block (rlRewriteProbeLabel p.2) (plan2Block rtLookup ext2 p.1)).foldl
        collectRuntimeOpsFrom.collectInstruction acc := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons p tl ih =>
        intro acc; rw [List.map_cons, List.map_cons, List.foldl_cons, List.foldl_cons, ih]
        cases h : p.1 with
        | runtime op => rfl
        | declaration d =>
          simp only [collectRuntimeOpsFrom.collectInstruction]
          rw [collectRuntimeOps_noRuntimeOp_foldl _ _ (plan2Block_decl_nr _ _ _),
              collectRuntimeOps_noRuntimeOp_foldl _ _ (plan2Block_decl_nr _ _ _)]
  unfold collectRuntimeOps collectRuntimeOpsFrom plan2ExtProbe
  simp only [← Array.foldl_toList, List.foldl_cons, List.foldl_nil]
  exact congrArg Prod.fst (go _ _)

/-- Runtime scanning ignores a probe's temporary locals. -/
theorem collectRuntimeOps_of_anyProbe (skeletons helpers : Array Function)
    (probe : Function)
    (hSkelEmpty : ∀ f ∈ skeletons.toList, f.body = [])
    (hHelpNR : ∀ f ∈ helpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x) :
    collectRuntimeOps (skeletons ++ #[probe] ++ helpers) = collectRuntimeOps #[probe] := by
  have eq := collectRuntimeOps_of_probe_and_noRt skeletons helpers probe.body probe.name
    hSkelEmpty hHelpNR
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at eq ⊢
  simp only [Array.size_append, Array.size_singleton] at eq ⊢
  exact eq

/-- External declarations owned by each step of the suite. The arithmetic
step consumes `Nat.mod`. The later dedicated step therefore never has a
remaining import, proved separately in the planning loop. -/
def plan2ExtStepDecls : ResidentLinker.Step → Array Name
  | .natArithmeticAvailable => ResidentNatArithmetic.externalDeclarations
  | .fixedWidthAvailable => ResidentFixedWidth.externalDeclarations
  | .floatAvailable => ResidentFloat.externalDeclarations
  | .arraysTrustedAvailable => ResidentArray.availableExternalDeclarations
  | .byteArraysTrustedAvailable => ResidentByteArray.externalDeclarations
  | .natModAvailable => #[]
  | .natShiftAvailable => #[ResidentNatShift.declaration, ResidentNatShift.log2Declaration]
  | .platformAvailable => #[ResidentPlatform.declaration]
  | .usizeAvailable => ResidentUSize.externalDeclarations
  | .stringOperationsAvailable => ResidentString.availableExternalDeclarations
  | .hashAvailable => ResidentHash.externalDeclarations
  | .nameAvailable => #[ResidentName.declaration]
  | _ => #[]

/-- Pre-float external step slots in `plan2Batch` (Steps 4–5). -/
def plan2PreFloatExtSteps : List ResidentLinker.Step :=
  [.natArithmeticAvailable, .fixedWidthAvailable]

/-- External slots after processing the runtime part of step 6 (steps 6–15). -/
def plan2PostFloatExtSteps : List ResidentLinker.Step :=
  [.floatAvailable, .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
   .natShiftAvailable, .platformAvailable, .usizeAvailable,
   .stringOperationsAvailable, .hashAvailable, .nameAvailable]

/-- All 12 external step slots in `plan2Batch` (in pipeline order). -/
def plan2AllExtSteps : List ResidentLinker.Step :=
  plan2PreFloatExtSteps ++ plan2PostFloatExtSteps

theorem plan2PreFloatExtSteps_nodup : plan2PreFloatExtSteps.Nodup := by
  simp [plan2PreFloatExtSteps]

theorem plan2PostFloatExtSteps_nodup : plan2PostFloatExtSteps.Nodup := by
  simp [plan2PostFloatExtSteps]

theorem plan2Pre_disj_post {s1 s2 : ResidentLinker.Step}
    (h1 : s1 ∈ plan2PreFloatExtSteps) (h2 : s2 ∈ plan2PostFloatExtSteps) : s1 ≠ s2 := by
  intro hEq; subst hEq
  simp only [plan2PreFloatExtSteps, plan2PostFloatExtSteps, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h | h | h | h | h | h | h | h | h | h <;> cases h

/-- Core helpers that later families can request after scalar boxing has run.
ByteArray.mk reads a boxed byte and String.ofList reads a boxed character. -/
def DemandUnbox (f : Function) : Prop :=
  f = ResidentScalarBox.unboxUInt8Function ∨ f = ResidentScalarBox.unboxUInt32Function

theorem DemandUnbox.family {f : Function} (h : DemandUnbox f) :
    coreFamilyOfName f.name = 15 := by
  rcases h with rfl | rfl <;> decide +kernel

theorem DemandUnbox.unique {f g : Function} (hf : DemandUnbox f) (hg : DemandUnbox g)
    (eq : f.name = g.name) : f = g := by
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> first | rfl | exact absurd eq (by decide +kernel)

/-! ### On-demand String support

The String, Hash and Name slots are the only steps allowed to mention a
common provider. The latter two call `ResidentString.ensureHelpers`.
An existing function must come from the real table, and a single installed
internal function certifies installation of the entire internal table.
This is needed because the emitter checks just the validator's name. -/

def StringSlot (s : ResidentLinker.Step) : Prop :=
  s = .stringOperationsAvailable ∨ s = .hashAvailable ∨ s = .nameAvailable

def StringOverlap (s t : ResidentLinker.Step) (n : Name) : Prop :=
  StringSlot s ∧ StringSlot t ∧ ResidentString.helperNames.contains n = true

/-- The order on the two slots which can reuse helpers. -/
def StringOrder (s t : ResidentLinker.Step) : Prop :=
  ((s != .hashAvailable && s != .nameAvailable) ||
    (s == .hashAvailable && t == .nameAvailable)) = true

private theorem StringOverlap.directed {s t : ResidentLinker.Step} {n : Name}
    (h : StringOverlap s t n) (order : StringOrder s t) (ne : s ≠ t) :
    (s = .stringOperationsAvailable ∨ s = .hashAvailable) ∧
    (t = .hashAvailable ∨ t = .nameAvailable) ∧ ResidentString.helperNames.contains n = true := by
  obtain ⟨h, k, hn⟩ := h
  rcases h with rfl | rfl | rfl <;> rcases k with rfl | rfl | rfl <;>
    first | exact (ne rfl).elim | exact absurd order (by unfold StringOrder; decide +kernel) |
      exact ⟨by simp, by simp, hn⟩

theorem StringOverlap.not_pre {s t : ResidentLinker.Step} {n : Name}
    (h : StringOverlap s t n) (hs : s ∈ plan2PreFloatExtSteps) : False := by
  have hh := h.1
  simp [plan2PreFloatExtSteps] at hs
  rcases hs with rfl | rfl <;> simp [StringSlot] at hh

def StringBatch (xs : Array Function) : Prop :=
  ∀ f ∈ xs.toList, ResidentString.helperNames.contains f.name = true →
    f ∈ (ResidentString.internalFunctions ++ ResidentString.externalFunctions).toList ∧
    (f ∈ ResidentString.internalFunctions.toList →
      ∀ g ∈ ResidentString.internalFunctions.toList, g ∈ xs.toList)

structure EarlierString (pre : Array Function) (f : Function) : Prop where
  name : ResidentString.helperNames.contains f.name = true
  member : f ∈ pre.toList
  actual : f ∈ (ResidentString.internalFunctions ++ ResidentString.externalFunctions).toList
  closed : f ∈ ResidentString.internalFunctions.toList →
    ∀ g ∈ ResidentString.internalFunctions.toList, g ∈ pre.toList

theorem EarlierString.append {pre : Array Function} {f : Function} (h : EarlierString pre f)
    (added : Array Function) : EarlierString (pre ++ added) f :=
  ⟨h.name, by rw [Array.toList_append]; exact List.mem_append_left _ h.member, h.actual,
    fun hi g hg => by rw [Array.toList_append]; exact List.mem_append_left _ (h.closed hi g hg)⟩

/-- For ordinary slots, freshness still means literal absence. -/
abbrev SlotClear (s : ResidentLinker.Step) (owned : Bool) (provided : Prop) : Prop :=
  match s with
  | .hashAvailable | .nameAvailable => owned = false ∨ provided
  | _ => owned = false

theorem SlotClear.fresh {s : ResidentLinker.Step} {owned : Bool} {P : Prop}
    (h : owned = false) : SlotClear s owned P := by
  cases s <;> first | exact h | exact .inl h

theorem SlotClear.mono {s : ResidentLinker.Step} {owned : Bool} {P Q : Prop}
    (h : SlotClear s owned P) (f : P → Q) : SlotClear s owned Q := by
  cases s <;> first | exact h | exact Or.imp_right f h

private theorem SlotClear.reuse {s : ResidentLinker.Step} {owned : Bool} {P : Prop}
    (h : s = .hashAvailable ∨ s = .nameAvailable) (p : P) : SlotClear s owned P := by
  rcases h with rfl | rfl <;> exact .inr p

/-- Provenance of helpers subject to a later replacement or reuse. -/
abbrev ProviderOrigin (s : ResidentLinker.Step) (added : Array Function) : Prop :=
  match s with
  | .stringOperationsAvailable | .hashAvailable => StringBatch added
  | _ => s = .arraysTrustedAvailable → ∀ f ∈ added.toList,
      f ∈ (rarrFunctionsFor rarrTrustedCalls).toList

private theorem ProviderOrigin.array {s : ResidentLinker.Step} {added : Array Function}
    (h : ProviderOrigin s added) (hs : s = .arraysTrustedAvailable) :
    ∀ f ∈ added.toList, f ∈ (rarrFunctionsFor rarrTrustedCalls).toList := by
  subst s; exact h rfl

private theorem ProviderOrigin.strings {s : ResidentLinker.Step} {added : Array Function}
    (h : ProviderOrigin s added) (hs : s = .stringOperationsAvailable ∨ s = .hashAvailable) :
    StringBatch added := by
  rcases hs with rfl | rfl <;> exact h

/-- Proof obligations for the helpers of an external step in `plan2Batch`.
Inline steps expand the calls present in the probe and reserve their locals. -/
structure OutOfLineExternalFamily where
  /-- Which `ResidentLinker.Step` in `plan2Batch` installs this family. -/
  step : ResidentLinker.Step
  /-- Predicate selecting the Lean external declarations owned by this family. -/
  ownsDecl : Name → Bool
  /-- Expected lowered Wasm signature for each owned external declaration. -/
  expectedSig : Name → Option Signature
  /-- Resident helper function name that replaces each owned external declaration. -/
  helperNameOf : Name → Name
  /-- Predicate selecting all helper function names (internal + external) that this
  family may install (excluding `DemandUnbox` helpers, which may be
  installed on demand if absent). -/
  ownsHelper : Name → Bool
  /-- Owned declarations are valid Plan 1 external names (`coreFamilyOfName = 0`,
  disjoint from `rlRewriteProbeName` and `getObjTagNatDeclaration`). -/
  declSafe : ∀ d, ownsDecl d = true → SafePlan1ExtName d
  /-- Owned declarations agree with `ResidentLinker.implements` on signature. -/
  sigAgrees : ∀ d sig, ownsDecl d = true → ResidentLinker.implements d sig = true →
    expectedSig d = some sig
  /-- Owned external declarations always take at least one parameter (hence cannot
  be nullary cached lazy initializers). -/
  paramsNonEmpty : ∀ d sig, ownsDecl d = true → expectedSig d = some sig → sig.params ≠ #[]
  /-- Every owned declaration maps to an owned helper name distinct from `d`. -/
  helperOfOwned : ∀ d, ownsDecl d = true →
    ownsHelper (helperNameOf d) = true ∧ helperNameOf d ≠ d
  /-- Every helper name owned by this family is disjoint from core families (`1..19`),
  the rewrite probe, `memory`, fallback helpers, panic-report writers, and
  wire-renamed source definitions. Only the trusted Array step may install
  helpers that the bounds reporter replaces. -/
  helperDisjoint : ∀ nm, ownsHelper nm = true →
    coreFamilyOfName nm = 0 ∧
    nm ≠ rlRewriteProbeName ∧
    nm.toString ≠ "memory" ∧
    nm ∉ ResidentFallback.helperNames.toList ∧
    nm ≠ ResidentPanicReport.appendName ∧
    nm ≠ ResidentPanicReport.appendBoundsName ∧
    nm ≠ ResidentPanicReport.resetName ∧
    (∀ b ∈ (ResidentArray.boundsFunctions none).toList, nm = b.name → step = .arraysTrustedAvailable) ∧
    (∀ b ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, nm = b.name → step = .arraysTrustedAvailable) ∧
    (∀ n, nm ≠ binaryName n) ∧
    isFirSimpleName nm = true
  /-- Execution of `rlApplyStep false step pm` on any post-`.bigNumeric` probe module. -/
  step_ok : ∀ (pm : Fir.Wasm.Module)
      (skeletons : Array Function) (opsAll : Array RuntimeOp) (extDecls : Array Name)
      (rtLookup : RuntimeOp → Option Name) (extLookup : Name → Option Name)
      (preHelpers : Array Function) (remExtImps : Array Fir.Wasm.Import),
      SiteTable.Before step extDecls extLookup →
      pm.functions = skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup extLookup] ++ preHelpers →
      (∀ f ∈ skeletons.toList, f.body = []) →
      (∀ f ∈ preHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x) →
      (∀ f ∈ preHelpers.toList, callsAllFirInstr.callsAllFirList f.body = true) →
      pm.imports = pm.runtimeOperations.mapIdx runtimeImport ++ remExtImps →
      collectRuntimeOps pm.functions = pm.runtimeOperations →
      pm.memory = some ResidentRuntime.residentMemory →
      ValidExtImps remExtImps →
      (∀ imp ∈ remExtImps.toList, ∀ d, imp.declaration? = some d →
        d ∈ extDecls.toList ∧ extLookup d = none ∧
        (ownsDecl d = true → expectedSig d = some imp.signature)) →
      (∀ d ∈ extDecls.toList, ownsDecl d = true →
        extLookup d = none ∧ ∃ imp ∈ remExtImps.toList, imp.declaration? = some d) →
      (∀ f ∈ pm.functions.toList, SlotClear step (ownsHelper f.name) (EarlierString preHelpers f)) →
      (∀ e ∈ pm.exports.toList, SlotClear step (ownsHelper e) (∃ f ∈ preHelpers.toList, f.name = e)) →
      (∀ imp ∈ remExtImps.toList, ∀ d, imp.declaration? = some d → ownsHelper d = false) →
      (∀ imp ∈ remExtImps.toList, imp.declaration? ≠ some `UInt32.decEq ∧
        imp.declaration? ≠ some ResidentScalarBox.unboxUInt8Name) →
      (∀ imp ∈ remExtImps.toList, imp.declaration? ≠ some ResidentScalarBox.unboxUInt32Name) →
      (∀ op ∈ pm.runtimeOperations.toList, op ≠ .unbox .uint8) →
      (∀ op ∈ pm.runtimeOperations.toList, op ≠ .unbox .uint32) →
      (step = .floatAvailable → ∀ op ∈ pm.runtimeOperations.toList, rfRuntimeName? op = none) →
      pm.functions.any (·.name == ResidentAllocator.allocateName) = true →
      pm.functions.any (·.name == ResidentAllocator.recycleName) = true →
      pm.functions.any (·.name == ResidentAllocator.oomTrapName) = true →
      pm.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true →
      pm.functions.any (·.name == ResidentRelease.decrementOnceName) = true →
      (∀ nm ∈ ResidentNumeric.helperNames.toList, pm.functions.any (·.name == nm) = true) →
      (∀ nm ∈ ResidentBigNumeric.helperNames.toList, pm.functions.any (·.name == nm) = true) →
      (∀ u, DemandUnbox u → ∀ f ∈ preHelpers.toList, f.name = u.name → f = u) →
      (∀ u, DemandUnbox u → ∀ f ∈ skeletons.toList, f.name ≠ u.name) →
      (∀ op nm, rtLookup op = some nm → isFirSimpleName nm = true) →
      (∀ d nm, extLookup d = some nm → isFirSimpleName nm = true) →
      (∀ d ∈ extDecls.toList, extLookup d = none → d ≠ `UInt32.decEq) →
      ∃ (pm' : Fir.Wasm.Module) (addedFns : Array Function),
        rlApplyStep false step pm = .ok pm' ∧
        pm'.functions = skeletons ++
          #[plan2ExtProbe opsAll extDecls rtLookup
              (fun d => if ownsDecl d then some (helperNameOf d) else extLookup d)] ++
          preHelpers ++ addedFns ∧
        pm'.runtimeOperations = pm.runtimeOperations ∧
        pm'.imports = pm.runtimeOperations.mapIdx runtimeImport ++
          remExtImps.filter (fun imp => match imp.declaration? with | some d => !ownsDecl d | none => true) ∧
        pm'.memory = some ResidentRuntime.residentMemory ∧
        pm'.globals = pm.globals ∧
        pm'.initializers = pm.initializers ∧
        pm'.closureDispatch = pm.closureDispatch ∧
        pm'.closureDescriptors = pm.closureDescriptors ∧
        pm'.dataSegments = pm.dataSegments ∧
        (pm.exports.toList.Nodup → pm'.exports.toList.Nodup) ∧
        (∀ e ∈ pm.exports.toList, e ∈ pm'.exports.toList) ∧
        (∀ e ∈ pm'.exports.toList, e ∈ pm.exports.toList ∨ e ∈ (addedFns.map (·.name)).toList) ∧
        (addedFns.map (·.name)).toList.Nodup ∧
        (∀ f ∈ addedFns.toList, ∀ g ∈ pm.functions.toList, f.name ≠ g.name) ∧
        (∀ f ∈ addedFns.toList,
          (ownsHelper f.name = true ∨ DemandUnbox f) ∧
          (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
          f.body.all noGlobalAccessBool = true ∧
          callsAllFirInstr.callsAllFirList f.body = true) ∧
        (∀ imp ∈ remExtImps.toList, ∀ d, imp.declaration? = some d → ownsDecl d = true →
          ∃ f ∈ addedFns.toList, f.name = helperNameOf d ∧ f.signature = imp.signature) ∧
        ProviderOrigin step addedFns ∧
        (∀ (mFinal : Fir.Wasm.Module),
          CoreHelpersInModule mFinal →
          (∀ f ∈ mFinal.functions.toList, mFinal.checkIndex.callSignature? (.declaration f.name) = some f.signature) →
          (∀ f ∈ preHelpers.toList, f ∈ mFinal.functions.toList) →
          (∀ f ∈ addedFns.toList, f ∈ mFinal.functions.toList) →
          ∀ f ∈ addedFns.toList, validateFunctionWithIndex mFinal.checkIndex mFinal f = .ok ())

/-- A retained provider with a reporting name must be a real trusted
Array implementation. This also handles the two tables sharing names. -/
def BoundsOrigin (f : Function) : Prop :=
  ∀ b ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList,
    f.name = b.name → f ∈ (rarrFunctionsFor rarrTrustedCalls).toList

theorem boundsOrigin_of_core (f : Function) (hf : 1 ≤ coreFamilyOfName f.name) :
    BoundsOrigin f := by
  intro b hb he
  have zero := beq_iff_eq.mp (List.all_eq_true.mp coreFamilyOfName_zero_specials.2.2.2.2.2.2 b hb)
  rw [he, zero] at hf; omega

/-- An enabled call-site rewrite has to be in the validated registry.
Its helper and the import must have the signature of its cold fallback. -/
def InlineCompatible (fam : OutOfLineExternalFamily) (d : Name)
    (st : ResidentLinker.Step) (r : ResidentCallSite.Rewrite) : Prop :=
  r.target = .declaration d → st = fam.step ∧
    fam.helperNameOf d = InlineProof.fallbackName d ∧
    fam.expectedSig d = some r.signature

/-- A suite of mutually disjoint external families plugged into the
12 external step slots of `plan2Batch`. -/
structure ExtFamilySuite where
  /-- Plugin installed at each external step slot (`none` means unused / no-op). -/
  familyFor : ResidentLinker.Step → Option OutOfLineExternalFamily
  /-- Every registered plugin matches its slot's `step`. -/
  stepMatches : ∀ s fam, familyFor s = some fam → fam.step = s
  /-- Distinct slots own disjoint external declarations. -/
  disjDecls : ∀ s1 s2 fam1 fam2,
    s1 ∈ plan2AllExtSteps → s2 ∈ plan2AllExtSteps → s1 ≠ s2 →
    familyFor s1 = some fam1 → familyFor s2 = some fam2 →
    ∀ d, fam1.ownsDecl d = true → fam2.ownsDecl d = false
  /-- Only String, Hash and Name may share a String provider. -/
  disjHelpers : ∀ s1 s2 fam1 fam2,
    s1 ∈ plan2AllExtSteps → s2 ∈ plan2AllExtSteps → s1 ≠ s2 →
    familyFor s1 = some fam1 → familyFor s2 = some fam2 →
    ∀ nm, fam1.ownsHelper nm = true → fam2.ownsHelper nm = false ∨ StringOverlap s1 s2 nm
  /-- No suite-owned declaration collides with any suite-owned helper name. -/
  declsDisjHelpers : ∀ s1 s2 fam1 fam2,
    s1 ∈ plan2AllExtSteps → s2 ∈ plan2AllExtSteps →
    familyFor s1 = some fam1 → familyFor s2 = some fam2 →
    ∀ d, fam1.ownsDecl d = true → fam2.ownsHelper d = false
  /-- Every suite-owned declaration is disjoint from core/reserved external declarations,
  unplugged step declarations and panic-report names. Every inline site must have a checked implementation. -/
  declClean : ∀ s fam, s ∈ plan2AllExtSteps → familyFor s = some fam →
    ∀ d, fam.ownsDecl d = true →
      d ≠ `UInt32.decEq ∧
      d ≠ `panicCore ∧
      d ≠ ResidentPanicReport.appendName ∧
      d ≠ ResidentPanicReport.appendBoundsName ∧
      d ≠ ResidentPanicReport.resetName ∧
      d ∉ ResidentNumeric.externalDeclarations.toList ∧
      (s = .floatAvailable ∨ d ∉ ResidentFloat.externalDeclarations.toList) ∧
      d ∉ ResidentFallback.externalDeclarations.toList ∧
      (∀ s' ∈ plan2AllExtSteps, familyFor s' = none → d ∉ (plan2ExtStepDecls s').toList) ∧
      (∀ st ∈ plan2Batch.toList, ∀ r ∈ (rlCallSiteRewritesForStep st).toList, InlineCompatible fam d st r)

def ExtFamilySuite.ownsDecl (suite : ExtFamilySuite) (d : Name) : Bool :=
  plan2AllExtSteps.any fun s => match suite.familyFor s with
    | some fam => fam.ownsDecl d
    | none => false

def ExtFamilySuite.ownsHelper (suite : ExtFamilySuite) (nm : Name) : Bool :=
  plan2AllExtSteps.any fun s => match suite.familyFor s with
    | some fam => fam.ownsHelper nm
    | none => false

def ExtFamilySuite.helperNameOf? (suite : ExtFamilySuite) (d : Name) : Option Name :=
  plan2AllExtSteps.findSome? fun s => match suite.familyFor s with
    | some fam => if fam.ownsDecl d then some (fam.helperNameOf d) else none
    | none => none

theorem ExtFamilySuite.ownsDecl_iff (suite : ExtFamilySuite) (d : Name) :
    suite.ownsDecl d = true ↔
      ∃ s ∈ plan2AllExtSteps, ∃ fam, suite.familyFor s = some fam ∧ fam.ownsDecl d = true := by
  unfold ExtFamilySuite.ownsDecl
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    cases hF : suite.familyFor s with
    | none => rw [hF] at h; cases h
    | some fam => rw [hF] at h; exact ⟨s, hs, fam, hF, h⟩
  · rintro ⟨s, hs, fam, hF, hO⟩
    exact ⟨s, hs, by rw [hF]; exact hO⟩

theorem ExtFamilySuite.ownsHelper_iff (suite : ExtFamilySuite) (nm : Name) :
    suite.ownsHelper nm = true ↔
      ∃ s ∈ plan2AllExtSteps, ∃ fam, suite.familyFor s = some fam ∧ fam.ownsHelper nm = true := by
  unfold ExtFamilySuite.ownsHelper
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    cases hF : suite.familyFor s with
    | none => rw [hF] at h; cases h
    | some fam => rw [hF] at h; exact ⟨s, hs, fam, hF, h⟩
  · rintro ⟨s, hs, fam, hF, hO⟩
    exact ⟨s, hs, by rw [hF]; exact hO⟩

theorem ExtFamilySuite.helperNameOf?_eq_some (suite : ExtFamilySuite)
    {s : ResidentLinker.Step} {fam : OutOfLineExternalFamily} {d : Name}
    (hs : s ∈ plan2AllExtSteps) (hF : suite.familyFor s = some fam) (hO : fam.ownsDecl d = true) :
    suite.helperNameOf? d = some (fam.helperNameOf d) := by
  unfold ExtFamilySuite.helperNameOf?
  have hGo : ∀ (xs : List ResidentLinker.Step),
      (∀ x ∈ xs, x ∈ plan2AllExtSteps) → s ∈ xs →
      xs.findSome? (fun st => match suite.familyFor st with
        | some f => if f.ownsDecl d then some (f.helperNameOf d) else none
        | none => none) = some (fam.helperNameOf d) := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
        intro hSub hMem
        simp only [List.findSome?_cons]
        by_cases hEq : hd = s
        · subst hEq; simp [hF, hO]
        · have hTl : s ∈ tl := (List.mem_cons.mp hMem).resolve_left (Ne.symm hEq)
          cases hFHd : suite.familyFor hd with
          | none => exact ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) hTl
          | some fHd =>
              have hFalse := suite.disjDecls s hd fam fHd hs (hSub hd List.mem_cons_self) (Ne.symm hEq) hF hFHd d hO
              simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
              exact ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) hTl
  exact hGo plan2AllExtSteps (fun _ h => h) hs

theorem ExtFamilySuite.declSafe (suite : ExtFamilySuite) {d : Name} (h : suite.ownsDecl d = true) :
    SafePlan1ExtName d := by
  obtain ⟨_, _, fam, _, hO⟩ := (suite.ownsDecl_iff d).mp h
  exact fam.declSafe d hO

theorem ExtFamilySuite.helperDisjoint (suite : ExtFamilySuite) {nm : Name} (h : suite.ownsHelper nm = true) :
    coreFamilyOfName nm = 0 ∧
    nm ≠ rlRewriteProbeName ∧
    nm.toString ≠ "memory" ∧
    nm ∉ ResidentFallback.helperNames.toList ∧
    nm ≠ ResidentPanicReport.appendName ∧
    nm ≠ ResidentPanicReport.appendBoundsName ∧
    nm ≠ ResidentPanicReport.resetName ∧
    (∀ n, nm ≠ binaryName n) ∧
    isFirSimpleName nm = true := by
  obtain ⟨_, _, fam, _, hO⟩ := (suite.ownsHelper_iff nm).mp h
  obtain ⟨a,b,c,d,e,f,g,_,_,h,i⟩ := fam.helperDisjoint nm hO
  exact ⟨a,b,c,d,e,f,g,h,i⟩

/-! ## Section 2: Plan 2 Core-Step Lifting & External Step Runner -/

theorem plan2_ext_step_noop (s : ResidentLinker.Step) (hs : s ∈ plan2AllExtSteps)
    (pm : Fir.Wasm.Module)
    (hMem : pm.memory = some ResidentRuntime.residentMemory)
    (hFloat : s = .floatAvailable → ∀ op ∈ pm.runtimeOperations.toList, rfRuntimeName? op = none)
    (hAbsent : ∀ d ∈ (plan2ExtStepDecls s).toList, pm.imports.any (·.declaration? == some d) = false)
    (hMod : s = .natModAvailable → pm.imports.any (·.declaration? == some ResidentNatMod.declaration) = false)
    (hOps : collectRuntimeOps pm.functions = pm.runtimeOperations)
    (hHasAlloc : pm.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hHasRec : pm.functions.any (·.name == ResidentAllocator.recycleName) = true)
    (hHasOom : pm.functions.any (·.name == ResidentAllocator.oomTrapName) = true)
    (hHasInc : pm.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true)
    (hHasDec : pm.functions.any (·.name == ResidentRelease.decrementOnceName) = true)
    (hHasVN : pm.functions.any (·.name == ResidentNumeric.validateNaturalName) = true)
    (hHasNL : pm.functions.any (·.name == ResidentNumeric.naturalLowName) = true)
    (hHasNH : pm.functions.any (·.name == ResidentNumeric.naturalHighName) = true) :
    rlApplyStep false s pm = .ok pm := by
  have hFiltDecl : (plan2ExtStepDecls s).filter (fun d => pm.imports.any (·.declaration? == some d)) = #[] := by
    rw [Array.filter_eq_empty_iff]; intro d hd
    simp [hAbsent d (Array.mem_toList_iff.mpr hd)]
  have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  have hForInOk : ∀ {α ε : Type} (xs : Array α) (f : α → Except ε (ForInStep PUnit)),
      (∀ x ∈ xs.toList, f x = pure (ForInStep.yield PUnit.unit)) →
      ForIn.forIn (m := Except ε) xs PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
    intro α ε xs f hf
    rw [← Array.forIn_toList]
    have go : ∀ (ls : List α), (∀ x ∈ ls, f x = pure (ForInStep.yield PUnit.unit)) →
        ForIn.forIn (m := Except ε) ls PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hL; rw [List.forIn_cons, hL hd List.mem_cons_self]
          exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    exact go xs.toList hf
  have hForInEmpty : ∀ {α β ε : Type} (init : β) (f : α → β → Except ε (ForInStep β)),
      ForIn.forIn (m := Except ε) (#[] : Array α) init f = .ok init := fun init f => by
    rw [← Array.forIn_toList]; rfl
  have hRcsEmpty : ResidentCallSite.rewriteModuleFunctions #[] pm = .ok pm.functions := by
    unfold ResidentCallSite.rewriteModuleFunctions ResidentCallSite.validateRewrites
    dsimp only
    rw [show (#[] : Array ResidentCallSite.Rewrite).zipIdx = #[] from rfl, hForInEmpty]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [Array.mapM_eq_mapM_toList]
    have go : ∀ (ls : List Function), ls.mapM (rcsRewriteFn #[]) = .ok ls := by
      intro ls; induction ls with
      | nil => rfl
      | cons hd tl ih =>
          have hId : rcsRewriteFn #[] hd = .ok hd := by
            unfold rcsRewriteFn; dsimp only
            rw [refineFunctionLocals_empty_gen hd, rcsReserveLocals_id_of_no_call #[] hd (fun _ h => by cases h)]
            have hRI : ∀ (xs : List Instruction), rcsRewriteInstrs #[] xs = xs := by
              intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
              | _ sz ihX =>
                  subst hSz; cases xs with
                  | nil => unfold rcsRewriteInstrs; rfl
                  | cons a b =>
                      have hSp : rcsRewriteInstrs #[] (a :: b) = rcsRewriteInstr #[] a ++ rcsRewriteInstrs #[] b := by
                        unfold rcsRewriteInstrs; rw [List.flatMap_cons]
                      rw [hSp, ihX (sizeOf b) (by simp +arith) b rfl]
                      have hA : rcsRewriteInstr #[] a = [a] := by
                        cases a with
                        | call _ => unfold rcsRewriteInstr; simp
                        | block _ bs | loop _ bs => unfold rcsRewriteInstr; rw [ihX (sizeOf bs) (by simp +arith) bs rfl]
                        | ifElse t e => unfold rcsRewriteInstr; rw [ihX (sizeOf t) (by simp +arith) t rfl, ihX (sizeOf e) (by simp +arith) e rfl]
                        | _ => unfold rcsRewriteInstr; rfl
                      rw [hA]; rfl
            simp [hRI, Bind.bind, Except.bind, pure, Except.pure]
          simp [hId, ih, Bind.bind, Except.bind, pure, Except.pure]
    rw [go]; rfl
  have hMapCallsId : ∀ (f : Name → Name) (xs : List Instruction),
      xs.map (Instruction.mapCalls (fun n => if (#[] : Array Name).contains n then f n else n) (fun _ => none)) = xs := by
    intro f xs
    have hF : ∀ (g : Name → Name), (∀ n, g n = n) → ∀ (l : List Instruction),
        l.map (Instruction.mapCalls g (fun _ => none)) = l := by
      intro g hg l; induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
      | _ sz ih =>
          subst hSz; cases l with
          | nil => rfl
          | cons hd tl =>
              rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl]; congr 1
              cases hd with
              | call t => cases t <;> simp [Instruction.mapCalls, hg]
              | block _ b | loop _ b =>
                  simp only [Instruction.mapCalls]; congr 1; exact ih (sizeOf b) (by simp +arith) b rfl
              | ifElse t e =>
                  simp only [Instruction.mapCalls]; congr 1
                  · exact ih (sizeOf t) (by simp +arith) t rfl
                  · exact ih (sizeOf e) (by simp +arith) e rfl
              | _ => simp [Instruction.mapCalls]
    exact hF _ (fun _ => by simp) xs
  have hImpKeep : ∀ (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → pm.imports.filter p = pm.imports :=
    fun p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
  simp only [plan2AllExtSteps, plan2PreFloatExtSteps, plan2PostFloatExtSteps, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold rlApplyStep rlTransform ResidentNatArithmetic.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq, show ResidentNatArithmetic.externalDeclarations.filter
      (fun d => pm.imports.any (·.declaration? == some d)) = #[] from hFiltDecl, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentFixedWidth.internalizeAvailable
    simp [show ResidentFixedWidth.externalDeclarations.filter
      (fun d => pm.imports.any (·.declaration? == some d)) = #[] from hFiltDecl, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentFloat.internalizeAvailable
    have hr : (pm.runtimeOperations.any fun op => (rfRuntimeName? op).isSome) = false := by
      rw [Array.any_eq_false]; intro i hi
      simp [hFloat rfl _ (Array.getElem_mem_toList hi)]
    simp only [show ResidentFloat.externalDeclarations.filter
      (fun d => pm.imports.any (·.declaration? == some d)) = #[] from hFiltDecl,
      hr, Array.isEmpty, Array.size_empty, decide_true, Bool.not_false, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentArray.internalizeAvailableTrusted rarrInternalizeSelected
    have hMapId : (pm.functions.map fun f => { f with body := f.body.map (rarrRewriteInstr #[]) }) = pm.functions := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      have hB : pm.functions[i].body.map (rarrRewriteInstr #[]) = pm.functions[i].body := by
        unfold rarrRewriteInstr; exact hMapCallsId _ _
      rw [hB]
    have hFiltEmpty : ∀ (p : ResidentCallSite.Rewrite → Bool), (∀ r, p r = false) → ResidentArray.trustedCallSiteRewrites.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun r _ => by simp [hp r]
    have hSelEmpty : ∀ (arr : Array Function) (p : Function → Bool), (∀ f, p f = false) → arr.filter p = #[] :=
      fun arr p hp => Array.filter_eq_empty_iff.mpr fun f _ => by simp [hp f]
    simp only [show ResidentArray.availableExternalDeclarations.filter
        (fun d => pm.imports.any (·.declaration? == some d)) = #[] from hFiltDecl,
      Bool.false_eq_true, ↓reduceIte, hHasAlloc, hHasRec, hHasOom,
      Bool.and_self, hMem, hMemBeq, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hForInOk #[ResidentNumeric.validateNaturalName, ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName] _
      (fun nm hnm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl | rfl <;> simp [hHasVN, hHasNL, hHasNH, pure, Except.pure])]
    dsimp only
    rw [hForInOk #[ResidentReferenceCount.incrementOnceName, ResidentRelease.decrementOnceName] _
      (fun nm hnm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl <;> simp [hHasInc, hHasDec, pure, Except.pure])]
    simp only [Array.contains_empty, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Array.map_empty,
      hForInEmpty]
    rw [hFiltEmpty _ (fun r => by cases r.target <;> rfl)]
    dsimp only [rarrTrustedCalls]
    rw [hRcsEmpty]
    simp only [hMapId,
      Array.foldl_empty]
    rw [hSelEmpty _ _ (fun _ => rfl), Array.append_empty, hImpKeep _ (fun imp => by cases imp.declaration? <;> rfl), hOps]
    rw [← hMem]
  · unfold rlApplyStep rlTransform ResidentByteArray.internalizeAvailableTrusted
    simp [show ResidentByteArray.externalDeclarations.filter
      (fun d => pm.imports.any (·.declaration? == some d)) = #[] from hFiltDecl, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentNatMod.internalizeAvailable
    have hA := hMod rfl
    simp [hA, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentNatShift.internalizeAvailable
    have hA1 := hAbsent ResidentNatShift.declaration (by simp [plan2ExtStepDecls])
    have hA2 := hAbsent ResidentNatShift.log2Declaration (by simp [plan2ExtStepDecls])
    simp [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq, hA1, hA2, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentPlatform.internalizeAvailable
    have hA := hAbsent ResidentPlatform.declaration (by simp [plan2ExtStepDecls])
    simp [hA, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentUSize.internalizeAvailable
    have hMapId : (pm.functions.map fun f => { f with body := f.body.map (rusizeRewriteInstr #[]) }) = pm.functions := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      have hB : pm.functions[i].body.map (rusizeRewriteInstr #[]) = pm.functions[i].body := by
        unfold rusizeRewriteInstr; exact hMapCallsId _ _
      rw [hB]
    have hFiltEmpty : ∀ (p : ResidentCallSite.Rewrite → Bool), (∀ r, p r = false) → ResidentUSize.callSiteRewrites.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun r _ => by simp [hp r]
    have hSelEmpty : ∀ (p : Function → Bool), (∀ f, p f = false) → ResidentUSize.functions.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun f _ => by simp [hp f]
    simp only [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq,
      show ResidentUSize.externalDeclarations.filter (fun d => pm.imports.any (·.declaration? == some d)) = #[] from hFiltDecl,
      Array.any_empty, Array.contains_empty, hForInEmpty, Array.map_empty,
      Bind.bind, Except.bind, pure, Except.pure]
    rw [hFiltEmpty _ (fun r => by cases r.target <;> rfl), hRcsEmpty]
    simp only [hMapId,
      Array.foldl_empty, Except.mapError]
    rw [hSelEmpty _ (fun _ => rfl), Array.append_empty, hImpKeep _ (fun imp => by cases imp.declaration? <;> rfl), hOps]
    rw [← hMem]
  · unfold rlApplyStep rlTransform ResidentString.internalizeAvailable
    simp [show ResidentString.availableExternalDeclarations.filter
      (fun d => pm.imports.any (·.declaration? == some d)) = #[] from hFiltDecl, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentHash.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq,
      show ResidentHash.externalDeclarations.filter (fun d => pm.imports.any (·.declaration? == some d)) = #[] from hFiltDecl,
      pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentName.internalizeAvailable
    have hA := hAbsent ResidentName.declaration (by simp [plan2ExtStepDecls])
    have hF : pm.imports.filter (·.declaration? == some ResidentName.declaration) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro imp himp
      cases hEq : (imp.declaration? == some ResidentName.declaration) with
      | false => simp
      | true =>
          obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
          have hT : pm.imports.any (·.declaration? == some ResidentName.declaration) = true :=
            Array.any_eq_true.mpr ⟨i, hi, hAt ▸ hEq⟩
          rw [hT] at hA; cases hA
    simp [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq, hF, pure, Except.pure, Except.mapError]

/-- Helper: `collectRuntimeOps` on `plan2ExtProbe` equals the filtered runtime operations
whose `rtLookup` is `none`. -/
theorem collectRuntimeOps_plan2ExtProbe (opsAll : Array RuntimeOp) (extDecls : Array Name)
    (rtLookup : RuntimeOp → Option Name) (extLookup : Name → Option Name)
    (hRtNd : opsAll.toList.Nodup) :
    collectRuntimeOps #[plan2ExtProbe opsAll extDecls rtLookup extLookup] =
      opsAll.filter (fun op => !(rtLookup op).isSome) := by
  rw [collectRuntimeOps_plan2ExtProbe_ext_irrel _ _ _ extLookup (fun _ => none)]
  let items : List (CallTarget × Nat) :=
    (opsAll.toList.map CallTarget.runtime ++ extDecls.toList.map CallTarget.declaration).zipIdx.map
      fun p => (match p.1 with
        | .runtime op => match rtLookup op with | some nm => .declaration nm | none => .runtime op
        | .declaration d => .declaration d, p.2)
  have hFilt : (items.filterMap fun p => match p.1 with | .runtime op => some op | .declaration _ => none) =
      (opsAll.filter (fun op => !(rtLookup op).isSome)).toList := by
    rw [Array.toList_filter]
    have hGo : ∀ (xs : List CallTarget) (off : Nat),
        ((xs.zipIdx off).map fun p => (match p.1 with
          | .runtime op => match rtLookup op with | some nm => CallTarget.declaration nm | none => .runtime op
          | .declaration d => .declaration d, p.2)).filterMap
          (fun p => match p.1 with | .runtime op => some op | .declaration _ => none) =
        xs.filterMap fun t => match t with
          | .runtime op => if !(rtLookup op).isSome then some op else none
          | .declaration _ => none := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a tl ih =>
          intro off
          simp only [List.zipIdx_cons, List.map_cons, List.filterMap_cons]
          cases a with
          | runtime op =>
              cases hR : rtLookup op <;> simp [hR, ih (off + 1)]
          | declaration d =>
              simp [ih (off + 1)]
    rw [show items = _ from rfl, hGo _ 0, List.filterMap_append]
    have hDeclEmpty : (extDecls.toList.map CallTarget.declaration).filterMap (fun t => match t with
        | .runtime op => if !(rtLookup op).isSome then some op else none
        | .declaration _ => none) = [] := by
      induction extDecls.toList with | nil => rfl | cons _ _ _ => simp
    rw [hDeclEmpty, List.append_nil]
    induction opsAll.toList with
    | nil => rfl
    | cons a tl ih =>
        rw [List.map_cons, List.filterMap_cons, List.filter_cons]
        cases hR : rtLookup a <;>
          simp only [hR, Option.isSome_none, Option.isSome_some, Bool.not_false, Bool.not_true,
            ↓reduceIte, Bool.false_eq_true, ih]
  have hP : plan2ExtProbe opsAll extDecls rtLookup (fun _ => none) =
      { name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := items.map fun p => .block (rlRewriteProbeLabel p.2) [.call p.1] } := by
    rw [plan2ExtProbe_initial]; dsimp only [items]; congr 1; rw [List.map_map]; rfl
  rw [hP]
  refine (collectRuntimeOps_probe_blocks rlRewriteProbeName items ?_).trans ?_
  · exact hFilt.symm ▸ (by rw [Array.toList_filter]; exact hRtNd.filter _)
  · rw [← Array.toArray_toList (xs := opsAll.filter (fun op => !(rtLookup op).isSome))]
    exact congrArg List.toArray hFilt

/-- Step 6 (`.floatAvailable`) lifted to modules carrying remaining safe external imports `remExtImps`
and external probe blocks. Reuses `Batch2.plan2_step_float` directly! -/
theorem plan2_step_float_ext
    (pm3 : Fir.Wasm.Module) (skeletons3 preHelpers : Array Function)
    (opsAll : Array RuntimeOp) (extDecls : Array Name) (extLookup : Name → Option Name)
    (remExtImps : Array Fir.Wasm.Import)
    (hRtNdAll : opsAll.toList.Nodup)
    (hFns : pm3.functions = skeletons3 ++ #[plan2ExtProbe opsAll extDecls rsbRuntimeName? extLookup] ++ preHelpers)
    (hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [])
    (hPreNR : ∀ f ∈ preHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x)
    (hRtEq : pm3.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome))
    (hImps : pm3.imports = pm3.runtimeOperations.mapIdx runtimeImport ++ remExtImps)
    (hExtValid : ValidExtImps remExtImps)
    (hExtSafe : ∀ imp ∈ remExtImps.toList, ∀ d, imp.declaration? = some d →
      coreFamilyOfName d = 0)
    (hMem : pm3.memory = some ResidentRuntime.residentMemory)
    (hFamFns : ∀ f ∈ pm3.functions.toList, coreFamilyOfName f.name ≤ 17)
    (hFamExps : ∀ e ∈ pm3.exports.toList, coreFamilyOfName e ≤ 17)
    (hHasAlloc : pm3.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hMaker : pm3.functions.any (·.name == ResidentNumeric.makeNaturalName) = true)
    (hNoSproj : ∀ op ∈ pm3.runtimeOperations.toList, ∀ w o k, op ≠ .scalarProj w o k) :
    let rtLookup4 : RuntimeOp → Option Name := fun op =>
      match rsbRuntimeName? op with | some nm => some nm | none => rfRuntimeName? op
    ∃ (pm4 : Fir.Wasm.Module) (fltFns : Array Function),
      rlApplyStep false .floatAvailable pm3 = rlApplyStep false .floatAvailable pm4 ∧
      pm4.functions = skeletons3 ++ #[plan2ExtProbe opsAll extDecls rtLookup4 extLookup] ++ preHelpers ++ fltFns ∧
      pm4.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) ∧
      pm4.imports = pm4.runtimeOperations.mapIdx runtimeImport ++ remExtImps ∧
      pm4.memory = some ResidentRuntime.residentMemory ∧
      pm4.globals = pm3.globals ∧
      pm4.initializers = pm3.initializers ∧
      pm4.closureDispatch = pm3.closureDispatch ∧
      pm4.closureDescriptors = pm3.closureDescriptors ∧
      pm4.dataSegments = pm3.dataSegments ∧
      pm4.exports = fltFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm3.exports ∧
      (∀ e ∈ pm3.exports.toList, e ∈ pm4.exports.toList) ∧
      (∀ e ∈ pm4.exports.toList, coreFamilyOfName e ≤ 18) ∧
      (fltFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ fltFns.toList, ∃ op ∈ pm3.runtimeOperations.toList,
        rfRuntimeName? op = some f.name ∧ rfRuntimeFn op = .ok f ∧ coreFamilyOfName f.name = 18 ∧
        (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs pm3.cacheGlobalCount f.body) ∧
      (∀ op ∈ pm3.runtimeOperations.toList, ∀ nm, rfRuntimeName? op = some nm →
        ∃ f ∈ fltFns.toList, f.name = nm ∧ f.signature = op.signature) := by
  intro rtLookup4
  let probe3C : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := opsAll.toList.zipIdx.map fun p =>
      .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
        | some nm => .declaration nm | none => .runtime p.1)] }
  let pm3C : Fir.Wasm.Module := {
    pm3 with
    functions := skeletons3 ++ #[probe3C] ++ preHelpers
    imports := pm3.runtimeOperations.mapIdx runtimeImport }
  have hFamFnsC : ∀ f ∈ pm3C.functions.toList, coreFamilyOfName f.name ≤ 17 := by
    intro f hf; simp only [pm3C, Array.toList_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hSk | rfl) | hPre
    · exact hFamFns f (by rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl hSk))
    · show coreFamilyOfName rlRewriteProbeName ≤ 17; decide +kernel
    · exact hFamFns f (by rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inr hPre)
  have hHasAllocC : pm3C.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hHasAlloc
    have hMem : pm3.functions[i] ∈ (skeletons3 ++ #[plan2ExtProbe opsAll extDecls rsbRuntimeName? extLookup] ++ preHelpers).toList := by
      rw [← hFns]; exact Array.getElem_mem_toList hi
    simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hMem
    have hInC : pm3.functions[i] ∈ pm3C.functions.toList := by
      simp only [pm3C, Array.toList_append, List.mem_append, List.mem_singleton]
      rcases hMem with (hSk | hPr) | hPre
      · exact Or.inl (Or.inl hSk)
      · exfalso; have hNm := beq_iff_eq.mp hEq; rw [hPr] at hNm
        have : rlRewriteProbeName ≠ ResidentAllocator.allocateName := by decide +kernel
        exact this hNm
      · exact Or.inr hPre
    obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInC)
    exact Array.any_eq_true.mpr ⟨j, hj, hAt ▸ hEq⟩
  obtain ⟨pm4C, fltFns, hS6C, hFns4C, hRt4C, _, _, _, _, _, _, _, hExpEq4C, hExpSub4C, hExp18_4C, hFltNd, hFltSpec, hFltHas⟩ :=
    plan2_step_float pm3C skeletons3 preHelpers opsAll hRtNdAll rfl hSkelEmpty hPreNR hRtEq rfl hMem hFamFnsC hFamExps hHasAllocC hNoSproj
  -- Lift `rfInternalizeRuntime` fold directly from `pm3C` to `pm3`!
  have hImpNot18 : ∀ nm, coreFamilyOfName nm = 18 → pm3.imports.any (·.declaration? == some nm) = false := by
    intro nm h18
    rw [Array.any_eq_false]; intro i hi hEq
    have hMemI : pm3.imports[i] ∈ (pm3.runtimeOperations.mapIdx runtimeImport ++ remExtImps).toList := by
      rw [← hImps]; exact Array.getElem_mem_toList hi
    rw [Array.toList_append, List.mem_append] at hMemI
    rcases hMemI with hRt | hExt
    · obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
      rw [← hAt] at hEq; simp [runtimeImport, Import.declaration?] at hEq
    · have hZ := hExtSafe _ hExt nm (beq_iff_eq.mp hEq); omega
  -- Commute `rfInternalizeRuntimeOne` fold from `pm3C` to `pm3`!
  let fltOps := pm3.runtimeOperations.filter (fun op => (rfRuntimeName? op).isSome)
  let rtAt (done : List RuntimeOp) (op : RuntimeOp) : Option Name :=
    match rsbRuntimeName? op with
    | some nm => some nm
    | none => if op ∈ done then rfRuntimeName? op else none
  let probeCAt (done : List RuntimeOp) : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := opsAll.toList.zipIdx.map fun p =>
      .block (rlRewriteProbeLabel p.2) [.call (match rtAt done p.1 with | some nm => .declaration nm | none => .runtime p.1)] }
  have hStepOne : ∀ (op : RuntimeOp) (done : List RuntimeOp) (curC cur : Fir.Wasm.Module)
      (accFns : Array Function) (nextC : Fir.Wasm.Module),
      op ∈ pm3.runtimeOperations.toList →
      (rfRuntimeName? op).isSome = true →
      curC.functions = skeletons3 ++ #[probeCAt done] ++ preHelpers ++ accFns →
      cur.functions = skeletons3 ++ #[plan2ExtProbe opsAll extDecls (rtAt done) extLookup] ++ preHelpers ++ accFns →
      (∀ f ∈ accFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x) →
      cur.runtimeOperations = curC.runtimeOperations →
      curC.imports = curC.runtimeOperations.mapIdx runtimeImport →
      cur.imports = cur.runtimeOperations.mapIdx runtimeImport ++ remExtImps →
      cur.exports = curC.exports →
      cur.memory = curC.memory →
      cur.globals = curC.globals →
      cur.initializers = curC.initializers →
      cur.closureDispatch = curC.closureDispatch →
      cur.closureDescriptors = curC.closureDescriptors →
      cur.dataSegments = curC.dataSegments →
      rfInternalizeRuntimeOne curC op = .ok nextC →
      ∃ (fn : Function) (next : Fir.Wasm.Module),
        rfInternalizeRuntimeOne cur op = .ok next ∧
        nextC.functions = skeletons3 ++ #[probeCAt (done ++ [op])] ++ preHelpers ++ accFns.push fn ∧
        next.functions = skeletons3 ++ #[plan2ExtProbe opsAll extDecls (rtAt (done ++ [op])) extLookup] ++ preHelpers ++ accFns.push fn ∧
        (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧
        next.runtimeOperations = nextC.runtimeOperations ∧
        nextC.imports = nextC.runtimeOperations.mapIdx runtimeImport ∧
        next.imports = next.runtimeOperations.mapIdx runtimeImport ++ remExtImps ∧
        next.exports = nextC.exports ∧
        next.memory = nextC.memory ∧
        next.globals = nextC.globals ∧
        next.initializers = nextC.initializers ∧
        next.closureDispatch = nextC.closureDispatch ∧
        next.closureDescriptors = nextC.closureDescriptors ∧
        next.dataSegments = nextC.dataSegments := by
    intro op done curC cur accFns nextC hOpIn hOpRf hFC hFA hAccNR hRtE hIC hIA hExpE hMemE hGE hInE hCDE hCDeE hDSE hOkC
    cases hNm : rfRuntimeName? op with
    | none => rw [hNm] at hOpRf; cases hOpRf
    | some nm =>
        obtain ⟨hFam18, fn0, hFn0Ok, _, _, hFn0NR, _⟩ :=
          rfRuntimeName?_facts pm3.cacheGlobalCount op nm (hNoSproj op hOpIn) hNm
        have hNotImpC : curC.imports.any (·.declaration? == some nm) = false := by
          rw [hIC, Array.any_eq_false]; intro i hi; simp [runtimeImport, Import.declaration?]
        have hNotImpA : cur.imports.any (·.declaration? == some nm) = false := by
          rw [hIA, Array.any_eq_false]; intro i hi hEq
          have hMemI : (cur.runtimeOperations.mapIdx runtimeImport ++ remExtImps)[i] ∈
              (cur.runtimeOperations.mapIdx runtimeImport ++ remExtImps).toList := Array.getElem_mem_toList hi
          rw [Array.toList_append, List.mem_append] at hMemI
          rcases hMemI with hRt | hExt
          · obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
            rw [← hAt] at hEq; simp [runtimeImport, Import.declaration?] at hEq
          · have hZ := hExtSafe _ hExt nm (beq_iff_eq.mp hEq); omega
        have hAnyFnEq : cur.functions.any (·.name == nm) = curC.functions.any (·.name == nm) := by
          rw [hFA, hFC, ← Array.any_toList, ← Array.any_toList]
          simp only [Array.toList_append, List.any_append, List.any_cons, List.any_nil, plan2ExtProbe, probeCAt]
        unfold rfInternalizeRuntimeOne at hOkC ⊢
        simp only [hNm, hNotImpC, hNotImpA, Bool.false_or, hAnyFnEq, hExpE, hFn0Ok,
          Bind.bind, Except.bind, pure, Except.pure] at hOkC ⊢
        cases hRes : (curC.functions.any (·.name == nm) || curC.exports.contains nm) with
        | true => simp_all [throw, throwThe, MonadExceptOf.throw]
        | false =>
            simp only [hRes, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hOkC ⊢
            have hMapNoRt : ∀ (f : Function), (∀ x ∈ f.body, NoRuntimeOpInstr x) → rfRewriteRuntimeFn op nm f = f := by
              intro f hNR; unfold rfRewriteRuntimeFn
              have hB : f.body.map (rfRewriteRuntimeInstr op nm) = f.body :=
                noRuntimeOp_map_runtimeCallMap_id _ _ (instruction_mapCalls_isRuntimeCallMap _) f.body hNR
              cases f; simp [hB]
            have hSkId : skeletons3.map (rfRewriteRuntimeFn op nm) = skeletons3 := by
              apply Array.ext (by simp); intro i _ _
              simp only [Array.getElem_map]
              exact hMapNoRt _ fun x hx => by rw [hSkelEmpty _ (Array.getElem_mem_toList _)] at hx; cases hx
            have hPreId : preHelpers.map (rfRewriteRuntimeFn op nm) = preHelpers := by
              apply Array.ext (by simp); intro i _ _
              simp only [Array.getElem_map]; exact hMapNoRt _ (hPreNR _ (Array.getElem_mem_toList _))
            have hAccId : accFns.map (rfRewriteRuntimeFn op nm) = accFns := by
              apply Array.ext (by simp); intro i _ _
              simp only [Array.getElem_map]; exact hMapNoRt _ (hAccNR _ (Array.getElem_mem_toList _))
            have hTgtStep : ∀ o : RuntimeOp,
                Instruction.mapCalls id (fun o' => if o' == op then some nm else none)
                  (.call (match rtAt done o with | some n => .declaration n | none => .runtime o)) =
                .call (match rtAt (done ++ [op]) o with | some n => .declaration n | none => .runtime o) := by
              intro o; unfold rtAt
              cases rsbRuntimeName? o with
              | some _ => simp [Instruction.mapCalls]
              | none =>
                  by_cases hInD : o ∈ done
                  · have hInDA : o ∈ done ++ [op] := List.mem_append_left _ hInD
                    simp only [hInD, hInDA, ↓reduceIte]
                    cases hRo : rfRuntimeName? o with
                    | some _ => simp [Instruction.mapCalls]
                    | none =>
                        have hNe : o ≠ op := fun hEq => by subst hEq; rw [hNm] at hRo; cases hRo
                        simp [Instruction.mapCalls, beq_false_of_ne hNe]
                  · by_cases hEq : o = op
                    · subst hEq; simp [Instruction.mapCalls, hInD, List.mem_append, hNm]
                    · have hNotDA : o ∉ done ++ [op] := by simp [List.mem_append, hInD, hEq]
                      simp [Instruction.mapCalls, hInD, hNotDA, beq_false_of_ne hEq]
            have hPrCEq : (#[probeCAt done]).map (rfRewriteRuntimeFn op nm) = #[probeCAt (done ++ [op])] := by
              apply Array.ext (by simp); intro i h1 _
              have hi : i = 0 := by simp at h1; omega
              subst hi; simp only [Array.getElem_map, List.getElem_toArray, List.getElem_cons_zero]
              unfold rfRewriteRuntimeFn probeCAt; congr 1; rw [List.map_map]
              apply List.map_congr_left; intro p _
              simp only [Function.comp_def, rfRewriteRuntimeInstr, Instruction.mapCalls, List.map_cons, List.map_nil]
              exact congrArg (Instruction.block (rlRewriteProbeLabel p.2)) (congrArg (· :: []) (hTgtStep p.1))
            have hPrAEq : (#[plan2ExtProbe opsAll extDecls (rtAt done) extLookup]).map (rfRewriteRuntimeFn op nm) =
                #[plan2ExtProbe opsAll extDecls (rtAt (done ++ [op])) extLookup] := by
              apply Array.ext (by simp); intro i h1 _
              have hi : i = 0 := by simp at h1; omega
              subst hi; simp only [Array.getElem_map, List.getElem_toArray, List.getElem_cons_zero]
              unfold rfRewriteRuntimeFn plan2ExtProbe; congr 1; rw [List.map_map]
              apply List.map_congr_left; intro ⟨tgt, idx⟩ _
              cases tgt with
              | declaration d =>
                  simp only [Function.comp_def, rfRewriteRuntimeInstr, Instruction.mapCalls]
                  rw [plan2Block_decl_map]; rfl
              | runtime o =>
                  simp only [Function.comp_def, rfRewriteRuntimeInstr, Instruction.mapCalls, plan2Block, List.map_cons, List.map_nil]
                  exact congrArg (Instruction.block (rlRewriteProbeLabel idx)) (congrArg (· :: []) (hTgtStep o))
            have hFnsC' : (curC.functions.map (rfRewriteRuntimeFn op nm)).push fn0 =
                skeletons3 ++ #[probeCAt (done ++ [op])] ++ preHelpers ++ accFns.push fn0 := by
              rw [hFC]; simp only [Array.map_append, Array.push_append, hSkId, hPreId, hAccId, hPrCEq]
            have hFnsA' : (cur.functions.map (rfRewriteRuntimeFn op nm)).push fn0 =
                skeletons3 ++ #[plan2ExtProbe opsAll extDecls (rtAt (done ++ [op])) extLookup] ++ preHelpers ++ accFns.push fn0 := by
              rw [hFA]; simp only [Array.map_append, Array.push_append, hSkId, hPreId, hAccId, hPrAEq]
            have hAllNR' : ∀ f ∈ (preHelpers ++ accFns.push fn0).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
              intro f hf; simp only [Array.toList_append, Array.toList_push, List.mem_append, List.mem_singleton] at hf
              rcases hf with hP | (hA | rfl)
              · exact hPreNR f hP
              · exact hAccNR f hA
              · exact hFn0NR
            have hColEq : collectRuntimeOps (skeletons3 ++ #[plan2ExtProbe opsAll extDecls (rtAt (done ++ [op])) extLookup] ++ preHelpers ++ accFns.push fn0) =
                collectRuntimeOps (skeletons3 ++ #[probeCAt (done ++ [op])] ++ preHelpers ++ accFns.push fn0) := by
              rw [Array.append_assoc (xs := skeletons3 ++ #[plan2ExtProbe opsAll extDecls (rtAt (done ++ [op])) extLookup]),
                  Array.append_assoc (xs := skeletons3 ++ #[probeCAt (done ++ [op])])]
              dsimp only [plan2ExtProbe, probeCAt]
              rw [collectRuntimeOps_of_anyProbe skeletons3 (preHelpers ++ accFns.push fn0) _ hSkelEmpty hAllNR',
                  collectRuntimeOps_of_anyProbe skeletons3 (preHelpers ++ accFns.push fn0) _ hSkelEmpty hAllNR']
              change collectRuntimeOps #[plan2ExtProbe opsAll extDecls (rtAt (done ++ [op])) extLookup] =
                collectRuntimeOps #[probeCAt (done ++ [op])]
              rw [collectRuntimeOps_plan2ExtProbe opsAll extDecls (rtAt (done ++ [op])) extLookup hRtNdAll]
              have hPCEq : probeCAt (done ++ [op]) = plan2ExtProbe opsAll #[] (rtAt (done ++ [op])) (fun _ => none) := by
                simp only [probeCAt, plan2ExtProbe_initial, List.map_nil, List.append_nil]
                congr 1; rw [List.zipIdx_map, List.map_map]; rfl
              rw [hPCEq, collectRuntimeOps_plan2ExtProbe opsAll #[] (rtAt (done ++ [op])) (fun _ => none) hRtNdAll]
            have hExtC : curC.imports.filter (·.operation?.isNone) = #[] := by
              rw [hIC, Array.filter_eq_empty_iff]; intro imp himp
              obtain ⟨k, _, hAt⟩ := Array.mem_iff_getElem.mp himp
              rw [← hAt]; simp [runtimeImport, Import.operation?]
            have hExtA : cur.imports.filter (·.operation?.isNone) = remExtImps := by
              apply Array.ext'
              rw [Array.toList_filter, hIA, Array.toList_append, List.filter_append]
              have h1 : (cur.runtimeOperations.mapIdx runtimeImport).toList.filter (·.operation?.isNone) = [] := by
                rw [List.filter_eq_nil_iff]; intro imp himp
                obtain ⟨k, _, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
                rw [Array.getElem_mapIdx] at hAt; simp [← hAt, runtimeImport, Import.operation?, Option.isNone]
              have h2 : remExtImps.toList.filter (·.operation?.isNone) = remExtImps.toList :=
                List.filter_eq_self.mpr fun imp himp => by simp [Option.isNone, hExtValid.allOpNone imp himp]
              rw [h1, h2, List.nil_append]
            refine ⟨fn0, _, rfl, ?_, hFnsA', hFn0NR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [← hOkC]; exact hFnsC'
            · rw [← hOkC]; dsimp only; rw [hFnsA', hFnsC', hColEq]
            · rw [← hOkC]; dsimp only; rw [hExtC, Array.append_empty]
            · dsimp only; rw [hExtA]
            · rw [← hOkC]
            · rw [← hOkC]; exact hMemE
            · rw [← hOkC]; exact hGE
            · rw [← hOkC]; exact hInE
            · rw [← hOkC]; exact hCDE
            · rw [← hOkC]; exact hCDeE
            · rw [← hOkC]; exact hDSE
  have hFoldLift : ∀ (rem done : List RuntimeOp) (curC cur : Fir.Wasm.Module)
      (accFns : Array Function) (outC : Fir.Wasm.Module),
      (∀ op ∈ rem, op ∈ pm3.runtimeOperations.toList ∧ (rfRuntimeName? op).isSome = true) →
      curC.functions = skeletons3 ++ #[probeCAt done] ++ preHelpers ++ accFns →
      cur.functions = skeletons3 ++ #[plan2ExtProbe opsAll extDecls (rtAt done) extLookup] ++ preHelpers ++ accFns →
      (∀ f ∈ accFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x) →
      cur.runtimeOperations = curC.runtimeOperations →
      curC.imports = curC.runtimeOperations.mapIdx runtimeImport →
      cur.imports = cur.runtimeOperations.mapIdx runtimeImport ++ remExtImps →
      cur.exports = curC.exports →
      cur.memory = curC.memory →
      cur.globals = curC.globals →
      cur.initializers = curC.initializers →
      cur.closureDispatch = curC.closureDispatch →
      cur.closureDescriptors = curC.closureDescriptors →
      cur.dataSegments = curC.dataSegments →
      rem.foldlM rfInternalizeRuntimeOne curC = .ok outC →
      ∃ (outFns : Array Function) (out : Fir.Wasm.Module),
        rem.foldlM rfInternalizeRuntimeOne cur = .ok out ∧
        outC.functions = skeletons3 ++ #[probeCAt (done ++ rem)] ++ preHelpers ++ outFns ∧
        out.functions = skeletons3 ++ #[plan2ExtProbe opsAll extDecls (rtAt (done ++ rem)) extLookup] ++ preHelpers ++ outFns ∧
        out.runtimeOperations = outC.runtimeOperations ∧
        out.imports = out.runtimeOperations.mapIdx runtimeImport ++ remExtImps ∧
        out.exports = outC.exports ∧
        out.memory = outC.memory ∧
        out.globals = outC.globals ∧
        out.initializers = outC.initializers ∧
        out.closureDispatch = outC.closureDispatch ∧
        out.closureDescriptors = outC.closureDescriptors ∧
        out.dataSegments = outC.dataSegments := by
    intro rem; induction rem with
    | nil =>
        intro done curC cur accFns outC _ hFC hFA _ hRtE _ hIA hExpE hMemE hGE hInE hCDE hCDeE hDSE hOk
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hOk ⊢; subst hOk
        exact ⟨accFns, cur, rfl, by simpa using hFC, by simpa using hFA, hRtE, hIA, hExpE, hMemE, hGE, hInE, hCDE, hCDeE, hDSE⟩
    | cons op tl ih =>
        intro done curC cur accFns outC hSpec hFC hFA hAccNR hRtE hIC hIA hExpE hMemE hGE hInE hCDE hCDeE hDSE hOk
        rw [List.foldlM_cons] at hOk ⊢
        obtain ⟨nextC, hOneC, hTlC⟩ := except_bind_eq_ok hOk
        have hOpS := hSpec op List.mem_cons_self
        obtain ⟨fn, next, hOneA, hNCF, hNAF, hFnNR, hNRt, hNIC, hNIA, hNExp, hNMem, hNG, hNIn, hNCD, hNCDe, hNDS⟩ :=
          hStepOne op done curC cur accFns nextC hOpS.1 hOpS.2 hFC hFA hAccNR hRtE hIC hIA hExpE hMemE hGE hInE hCDE hCDeE hDSE hOneC
        rw [hOneA]; simp only [Bind.bind, Except.bind]
        have hAccNR' : ∀ f ∈ (accFns.push fn).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
          intro f hf; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
          rcases hf with hA | rfl
          · exact hAccNR f hA
          · exact hFnNR
        have hRes := ih (done ++ [op]) nextC next (accFns.push fn) outC
          (fun x hx => hSpec x (List.mem_cons_of_mem _ hx)) hNCF hNAF hAccNR'
          hNRt hNIC hNIA hNExp hNMem hNG hNIn hNCD hNCDe hNDS hTlC
        simpa [List.append_assoc] using hRes
  -- Now extract `rfInternalizeRuntime pm3C = .ok pm4C` from `hS6C` and lift!
  have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  have hForInEmpty : ∀ {α : Type} (f : α → PUnit → Except ResidentFloat.LinkError (ForInStep PUnit)),
      ForIn.forIn (m := Except ResidentFloat.LinkError) (#[] : Array α) PUnit.unit f = .ok PUnit.unit := fun f => by
    rw [← Array.forIn_toList]; rfl
  have hMapExtId : ∀ (fns : Array Function), (fns.map fun f => { f with body := f.body.map (rfRewriteExtInstr #[]) }) = fns := by
    intro fns; apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map]
    have hF : ∀ (xs : List Instruction),
        xs.map (Instruction.mapCalls (fun n => if (#[] : Array Name).contains n then ResidentFloat.externalName n else n) (fun _ => none)) = xs := by
      intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; cases xs with
          | nil => rfl
          | cons hd tl =>
              rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl]; congr 1
              cases hd with
              | call t => cases t <;> simp [Instruction.mapCalls]
              | block _ b | loop _ b => simp only [Instruction.mapCalls]; congr 1; exact ih (sizeOf b) (by simp +arith) b rfl
              | ifElse t e =>
                  simp only [Instruction.mapCalls]; congr 1
                  · exact ih (sizeOf t) (by simp +arith) t rfl
                  · exact ih (sizeOf e) (by simp +arith) e rfl
              | _ => simp [Instruction.mapCalls]
    have hB : fns[i].body.map (rfRewriteExtInstr #[]) = fns[i].body := by unfold rfRewriteExtInstr; exact hF _
    rw [hB]
  have hSelE : ResidentFloat.externalFunctions.filter (fun function => (#[] : Array Name).contains function.name) = #[] :=
    Array.filter_eq_empty_iff.mpr fun _ _ => by simp
  have hImpKeep : ∀ (arr : Array Fir.Wasm.Import) (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → arr.filter p = arr :=
    fun arr p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
  have hIntRtC : rfInternalizeRuntime pm3C = .ok pm4C := by
    unfold rlApplyStep rlTransform ResidentFloat.internalizeAvailable at hS6C
    have hPresC : ResidentFloat.externalDeclarations.filter (fun d => pm3C.imports.any (·.declaration? == some d)) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro d _
      simp only [pm3C, Bool.not_eq_true]; rw [Array.any_eq_false]; intro i hi; simp [runtimeImport, Import.declaration?]
    by_cases hHasRt : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = true
    · simp only [Bool.false_eq_true, ↓reduceIte, hPresC, Array.isEmpty, Array.size_empty,
        show pm3C.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = true from hHasRt,
        Bool.not_true, Bool.and_false, hHasAllocC, show pm3C.memory = some ResidentRuntime.residentMemory from hMem,
        hMemBeq, Array.contains_empty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError] at hS6C
      cases hBox : pm3C.runtimeOperations.contains (.box .float .object) <;> (
        simp only [hBox, Bool.false_eq_true, ↓reduceIte] at hS6C
        rw [hForInEmpty] at hS6C
        simp only at hS6C
        cases hR : rfInternalizeRuntime pm3C with
        | error _ => rw [hR] at hS6C; cases hS6C
        | ok r =>
            rw [hR] at hS6C
            simp only [Array.map_empty, hForInEmpty, hMapExtId, Array.foldl_empty] at hS6C
            rw [hSelE, Array.append_empty] at hS6C
            simp only [Except.ok.injEq] at hS6C
            -- Show `collectRuntimeOps r.functions = r.runtimeOperations` so `r = pm4C`
            have hColR : collectRuntimeOps r.functions = r.runtimeOperations := by
              have hRF : ∀ (ls : List RuntimeOp) (cur out : Fir.Wasm.Module),
                  collectRuntimeOps cur.functions = cur.runtimeOperations →
                  ls.foldlM rfInternalizeRuntimeOne cur = .ok out →
                  collectRuntimeOps out.functions = out.runtimeOperations := by
                intro ls; induction ls with
                | nil => intro cur out hc h; simp [pure, Except.pure] at h; subst h; exact hc
                | cons a tl ih =>
                    intro cur out hc h; rw [List.foldlM_cons] at h
                    obtain ⟨nx, h1, h2⟩ := except_bind_eq_ok h
                    apply ih nx out _ h2
                    unfold rfInternalizeRuntimeOne at h1
                    cases hN : rfRuntimeName? a with
                    | none => simp [hN, throw, throwThe, MonadExceptOf.throw] at h1
                    | some nm =>
                        simp only [hN] at h1
                        split at h1
                        · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h1
                        · cases hFn : rfRuntimeFn a with
                          | error _ => simp [hFn, Bind.bind, Except.bind] at h1
                          | ok fn => simp only [hFn, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h1; rw [← h1]
              have hCol3C : collectRuntimeOps pm3C.functions = pm3C.runtimeOperations := by
                have hP3C : probe3C = plan2ExtProbe opsAll #[] rsbRuntimeName? (fun _ => none) := by
                  simp only [probe3C, plan2ExtProbe_initial, List.map_nil, List.append_nil]
                  congr 1; rw [List.zipIdx_map, List.map_map]; rfl
                simp only [pm3C, hP3C]
                dsimp only [plan2ExtProbe]
                rw [collectRuntimeOps_of_anyProbe skeletons3 preHelpers _ hSkelEmpty hPreNR]
                change collectRuntimeOps #[plan2ExtProbe opsAll #[] rsbRuntimeName? (fun _ => none)] = _
                rw [collectRuntimeOps_plan2ExtProbe opsAll #[] rsbRuntimeName? (fun _ => none) hRtNdAll, hRtEq]
              unfold rfInternalizeRuntime at hR; rw [← Array.foldlM_toList] at hR
              exact hRF _ pm3C r hCol3C hR
            have hReq : r = pm4C := by
              rw [← hS6C]; cases r; simp only [hColR]; congr 1
              exact (Array.filter_eq_self.mpr fun imp _ => by cases imp.declaration? <;> rfl).symm
            rw [hReq])
    · have hHasRtF : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = false := Bool.eq_false_iff.mpr hHasRt
      have hFltEmpty : fltOps = #[] := by
        rw [Array.filter_eq_empty_iff]; intro op hop
        cases hR : (rfRuntimeName? op).isSome with
        | false => simp
        | true =>
            obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hop
            have hA : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = true := Array.any_eq_true.mpr ⟨i, hi, hAt ▸ hR⟩
            rw [hA] at hHasRtF; cases hHasRtF
      simp only [Bool.false_eq_true, ↓reduceIte, hPresC, Array.isEmpty, Array.size_empty,
        show pm3C.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = false from hHasRtF,
        Bool.not_false, Bool.and_true, decide_true, pure, Except.pure, Except.mapError, Except.ok.injEq] at hS6C
      unfold rfInternalizeRuntime; rw [show pm3C.runtimeOperations.filter (fun op => (rfRuntimeName? op).isSome) = #[] from hFltEmpty]
      rw [← hS6C]; rfl
  unfold rfInternalizeRuntime at hIntRtC; rw [← Array.foldlM_toList] at hIntRtC
  have hP3CEq : probe3C = probeCAt [] := by
    simp only [probe3C, probeCAt, rtAt]; congr 1; apply List.map_congr_left; intro p _
    cases rsbRuntimeName? p.1 <;> simp
  have hP3AEq : plan2ExtProbe opsAll extDecls rsbRuntimeName? extLookup = plan2ExtProbe opsAll extDecls (rtAt []) extLookup := by
    simp only [plan2ExtProbe, rtAt]; congr 1; apply List.map_congr_left; intro ⟨t, idx⟩ _
    cases t with | declaration _ => rfl | runtime op => cases hR : rsbRuntimeName? op <;> simp [hR, plan2Block]
  obtain ⟨outFns, pm4, hFoldA, hFC4, hFA4, hRt4E, hImp4A, hExp4E, hMem4E, hG4E, hIn4E, hCD4E, hCDe4E, hDS4E⟩ :=
    hFoldLift fltOps.toList [] pm3C pm3 #[] pm4C
      (fun op hop => by simpa [fltOps, Array.toList_filter] using hop)
      (by simp [pm3C, hP3CEq]) (by rw [hFns, hP3AEq]; simp) (fun _ h => by cases h)
      rfl rfl hImps rfl rfl rfl rfl rfl rfl rfl hIntRtC
  -- Match `outFns = fltFns` and `rtAt ([] ++ fltOps.toList) = rtLookup4` on `opsAll`!
  have hOutFnsEq : outFns = fltFns :=
    array_append_left_cancel (by simp) (hFC4.symm.trans hFns4C)
  subst outFns
  have hProbe4AEq : plan2ExtProbe opsAll extDecls (rtAt ([] ++ fltOps.toList)) extLookup =
      plan2ExtProbe opsAll extDecls rtLookup4 extLookup := by
    simp only [plan2ExtProbe]; congr 1; apply List.map_congr_left; intro ⟨t, idx⟩ hp
    have hIn : t ∈ opsAll.toList.map CallTarget.runtime ++ extDecls.toList.map CallTarget.declaration :=
      mem_fst_of_mem_zipIdx hp
    cases t with
    | declaration _ => rfl
    | runtime op =>
        have hOpIn : op ∈ opsAll.toList := by
          rw [List.mem_append] at hIn
          rcases hIn with hL | hR
          · obtain ⟨o, ho, hEq⟩ := List.mem_map.mp hL; cases hEq; exact ho
          · obtain ⟨d, _, hEq⟩ := List.mem_map.mp hR; cases hEq
        simp only [rtAt, rtLookup4, List.nil_append, plan2Block]
        cases hRsb : rsbRuntimeName? op with
        | some _ => rfl
        | none =>
            cases hRf : rfRuntimeName? op with
            | none => split <;> simp_all
            | some nm =>
                have hMemF : op ∈ fltOps.toList := by
                  simp only [fltOps, hRtEq, Array.toList_filter, List.mem_filter]
                  exact ⟨⟨hOpIn, by simp [hRsb]⟩, by simp [hRf]⟩
                simp [hMemF]
  have hCol4A : collectRuntimeOps pm4.functions = pm4.runtimeOperations := by
    rw [hFA4, hProbe4AEq, hRt4E, hRt4C]
    rw [Array.append_assoc (xs := skeletons3 ++ #[plan2ExtProbe opsAll extDecls rtLookup4 extLookup])]
    dsimp only [plan2ExtProbe]
    rw [collectRuntimeOps_of_anyProbe skeletons3 (preHelpers ++ fltFns) _ hSkelEmpty (fun f hf => by
      rw [Array.toList_append, List.mem_append] at hf
      rcases hf with hP | hF
      · exact hPreNR f hP
      · obtain ⟨_, _, _, _, _, hNR, _⟩ := hFltSpec f hF; exact hNR)]
    change collectRuntimeOps #[plan2ExtProbe opsAll extDecls rtLookup4 extLookup] = _
    rw [collectRuntimeOps_plan2ExtProbe opsAll extDecls rtLookup4 extLookup hRtNdAll]
    apply Array.ext'; rw [Array.toList_filter, Array.toList_filter]
    congr 1; funext op; simp only [rtLookup4]
    cases rsbRuntimeName? op <;> cases rfRuntimeName? op <;> rfl
  -- Match metadata of `pm4C` directly from `plan2_step_float`
  obtain ⟨hMem4C, hG4C, hIn4C, hCD4C, hCDe4C, hDS4C⟩ :
      pm4C.memory = some ResidentRuntime.residentMemory ∧
      pm4C.globals = pm3.globals ∧ pm4C.initializers = pm3.initializers ∧
      pm4C.closureDispatch = pm3.closureDispatch ∧ pm4C.closureDescriptors = pm3.closureDescriptors ∧
      pm4C.dataSegments = pm3.dataSegments := by
    have h4 := plan2_step_float pm3C skeletons3 preHelpers opsAll hRtNdAll rfl hSkelEmpty hPreNR hRtEq rfl hMem hFamFnsC hFamExps hHasAllocC hNoSproj
    obtain ⟨pm4C', _, hS6', _, _, _, hM', hG', hI', hCD', hCDe', hDS', _⟩ := h4
    have hEq : pm4C = pm4C' := Except.ok.inj (hS6C.symm.trans hS6')
    subst hEq; exact ⟨hM', hG', hI', hCD', hCDe', hDS'⟩
  -- The runtime fold preserves declaration imports. Replaying the combined
  -- step on its output therefore performs exactly the external part.
  have hStep6A : rlApplyStep false .floatAvailable pm3 = rlApplyStep false .floatAvailable pm4 := by
    have hIntRtA : rfInternalizeRuntime pm3 = .ok pm4 := by
      unfold rfInternalizeRuntime; rw [← Array.foldlM_toList]; exact hFoldA
    have hMem4 := hMem4E.trans hMem4C
    have hNone4 : ∀ op ∈ pm4.runtimeOperations.toList, (rfRuntimeName? op).isSome = false := by
      rw [hRt4E, hRt4C, Array.toList_filter]
      intro op hop
      simpa only [Bool.and_eq_true, Bool.not_eq_true'] using
        (show (!(rfRuntimeName? op).isSome) = true from
          ((Bool.and_eq_true ..).mp (List.mem_filter.mp hop).2).2)
    have hNoRt4 : (pm4.runtimeOperations.any fun op => (rfRuntimeName? op).isSome) = false := by
      rw [Array.any_eq_false]; intro i hi
      simp only [hNone4 _ (Array.getElem_mem_toList hi), Bool.false_eq_true, not_false_eq_true]
    have hInt4 : rfInternalizeRuntime pm4 = .ok pm4 := by
      have e : pm4.runtimeOperations.filter (fun op => (rfRuntimeName? op).isSome) = #[] := by
        rw [Array.filter_eq_empty_iff]
        intro op ho; simp [hNone4 op (Array.mem_toList_iff.mpr ho)]
      unfold rfInternalizeRuntime; rw [e, ← Array.foldlM_toList]; rfl
    have keep (nm : Name) (h : pm3.functions.any (·.name == nm) = true) :
        pm4.functions.any (·.name == nm) = true := by
      rw [hFns] at h
      rw [hFA4]
      simp only [← Array.any_toList, Array.toList_append, List.any_append, List.any_cons,
        List.any_nil, plan2ExtProbe] at h ⊢
      rw [Bool.or_eq_true]; exact Or.inl h
    have fil (ops : Array RuntimeOp) (d : Name) :
        ((ops.mapIdx runtimeImport) ++ remExtImps).filter (·.declaration? == some d) =
          remExtImps.filter (·.declaration? == some d) := by
      rw [Array.filter_append (by simp)]
      have h : (ops.mapIdx runtimeImport).filter (·.declaration? == some d) = #[] := by
        rw [Array.filter_eq_empty_iff]
        intro imp hi
        obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hi
        simp [runtimeImport, Import.declaration?]
      rw [h, Array.empty_append]
    have same (d : Name) : pm4.imports.filter (·.declaration? == some d) =
        pm3.imports.filter (·.declaration? == some d) := by rw [hImp4A, hImps, fil, fil]
    have sameAny (d : Name) : pm4.imports.any (·.declaration? == some d) =
        pm3.imports.any (·.declaration? == some d) := by
      rw [← Array.any_toList, ← Array.any_toList]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨imp, hi, he⟩
      · have ho : imp ∈ pm4.imports.toList.filter (·.declaration? == some d) := List.mem_filter.mpr ⟨hi, he⟩
        rw [← Array.toList_filter, same, Array.toList_filter] at ho
        exact ⟨imp, List.mem_filter.mp ho⟩
      · have ho : imp ∈ pm3.imports.toList.filter (·.declaration? == some d) := List.mem_filter.mpr ⟨hi, he⟩
        rw [← Array.toList_filter, ← same, Array.toList_filter] at ho
        exact ⟨imp, List.mem_filter.mp ho⟩
    unfold rlApplyStep rlTransform ResidentFloat.internalizeAvailable
    simp only [sameAny, same, Bool.false_eq_true, ↓reduceIte, hNoRt4]
    by_cases hPresEmpty : ResidentFloat.externalDeclarations.filter
        (fun d => pm3.imports.any (·.declaration? == some d)) = #[]
    · simp only [hPresEmpty, Array.isEmpty, Array.size_empty, Bool.not_false, pure, Except.pure, Bind.bind, Except.bind, Except.mapError]
      by_cases hHasRt : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = true
      · simp only [Bool.false_eq_true, ↓reduceIte, hHasRt, Bool.not_true, Bool.and_false, hHasAlloc, hMem, hMemBeq,
          Array.contains_empty, hForInEmpty]
        cases pm3.runtimeOperations.contains (.box .float .object) <;> (
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hForInEmpty, hIntRtA, Array.map_empty,
            hMapExtId, Array.foldl_empty]
          rw [hSelE, Array.append_empty, hCol4A]
          simp only [decide_true, Bool.and_self, ↓reduceIte, Except.ok.injEq]
          cases pm4; congr 1
          exact Array.filter_eq_self.mpr fun imp _ => by cases imp.declaration? <;> rfl)
      · have hHasRtF : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = false := Bool.eq_false_iff.mpr hHasRt
        have hFltEmpty : fltOps = #[] := by
          rw [Array.filter_eq_empty_iff]; intro op hop
          cases hR : (rfRuntimeName? op).isSome with
          | false => simp
          | true =>
              obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hop
              have hA : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = true := Array.any_eq_true.mpr ⟨i, hi, hAt ▸ hR⟩
              rw [hA] at hHasRtF; cases hHasRtF
        have hPm4Eq3 : pm4 = pm3 := by
          rw [hFltEmpty] at hFoldA; simp [List.foldlM_nil, pure, Except.pure] at hFoldA; exact hFoldA.symm
        simp only [↓reduceIte, hHasRtF, Bool.not_false, Bool.and_true, decide_true,
          hPm4Eq3]
    · have hNon := Bool.eq_false_iff.mpr (mt Array.isEmpty_iff.mp hPresEmpty)
      simp only [hNon, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hMem, hMem4, hMemBeq,
        hHasAlloc, keep _ hHasAlloc, hMaker, keep _ hMaker, hIntRtA, hInt4,
        Bind.bind, Except.bind, pure, Except.pure]
      cases pm3.runtimeOperations.contains (.box .float .object) <;>
        cases pm4.runtimeOperations.contains (.box .float .object) <;> rfl
  exact ⟨pm4, fltFns, hStep6A, hProbe4AEq ▸ hFA4, hRt4E.trans hRt4C, hImp4A,
    hMem4E.trans hMem4C, hG4E.trans hG4C, hIn4E.trans hIn4C, hCD4E.trans hCD4C, hCDe4E.trans hCDe4C, hDS4E.trans hDS4C,
    hExp4E.trans hExpEq4C, fun e he => hExp4E.symm ▸ hExpSub4C e he,
    fun e he => hExp18_4C e (hExp4E ▸ he), hFltNd, hFltSpec, hFltHas⟩

/-- Step 16 (`.stringLiterals`) lifted to modules whose probe carries already-resolved
external declaration blocks (`extImps` already empty by Step 16). Reuses `Batch2.plan2_step_stringLiterals`! -/
theorem plan2_step_stringLiterals_ext
    (pm4 : Fir.Wasm.Module) (skeletons3 preHelpers : Array Function)
    (opsAll : Array RuntimeOp) (extDecls : Array Name) (extLookup : Name → Option Name)
    (hRtNdAll : opsAll.toList.Nodup)
    (hFns : pm4.functions = skeletons3 ++ #[plan2ExtProbe opsAll extDecls
      (fun op => match rsbRuntimeName? op with | some nm => some nm | none => rfRuntimeName? op) extLookup] ++ preHelpers)
    (hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [])
    (hPreNR : ∀ f ∈ preHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x)
    (hRtEq : pm4.runtimeOperations = opsAll.filter ResidentLiteral.isStringLiteral)
    (hAllStr : ∀ op ∈ opsAll.toList,
      (rsbRuntimeName? op).isSome = true ∨ (rfRuntimeName? op).isSome = true ∨
      (ResidentLiteral.isStringLiteral op = true ∧ (ResidentLiteral.literalFunction 0 op).isOk = true))
    (hImps : pm4.imports = pm4.runtimeOperations.mapIdx runtimeImport)
    (hMem : pm4.memory = some ResidentRuntime.residentMemory)
    (hFamFns : ∀ f ∈ pm4.functions.toList, coreFamilyOfName f.name ≤ 18)
    (hFamExps : ∀ e ∈ pm4.exports.toList, coreFamilyOfName e ≤ 18)
    (hHasAlloc : pm4.functions.any (·.name == ResidentAllocator.allocateName) = true) :
    ∃ (pm5 : Fir.Wasm.Module) (strFns : Array Function),
      rlApplyStep false .stringLiterals pm4 = .ok pm5 ∧
      pm5.functions = skeletons3 ++ #[plan2ExtProbe opsAll extDecls (plan2Lookup opsAll) extLookup] ++ preHelpers ++ strFns ∧
      pm5.runtimeOperations = #[] ∧
      pm5.imports = #[] ∧
      pm5.memory = some ResidentRuntime.residentMemory ∧
      pm5.globals = pm4.globals ∧
      pm5.initializers = pm4.initializers ∧
      pm5.closureDispatch = pm4.closureDispatch ∧
      pm5.closureDescriptors = pm4.closureDescriptors ∧
      pm5.dataSegments = pm4.dataSegments ∧
      pm5.exports = strFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm4.exports ∧
      (∀ e ∈ pm4.exports.toList, e ∈ pm5.exports.toList) ∧
      (∀ e ∈ pm5.exports.toList, coreFamilyOfName e ≤ 19) ∧
      (strFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ strFns.toList, ∃ ord op, op ∈ pm4.runtimeOperations.toList ∧
        ResidentLiteral.isStringLiteral op = true ∧
        ResidentLiteral.literalFunction ord op = .ok f ∧ f.name = ResidentLiteral.stringName ord ∧
        coreFamilyOfName f.name = 19 ∧ (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
        NoCacheGlobalAccessInInstrs pm4.cacheGlobalCount f.body) ∧
      (∀ op ∈ pm4.runtimeOperations.toList,
        ∃ f ∈ strFns.toList, f.name = ResidentLiteral.stringName (pm4.runtimeOperations.toList.idxOf op) ∧
          f.signature = op.signature) := by
  let probe4C : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := opsAll.toList.zipIdx.map fun p =>
      .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
        | some nm => .declaration nm
        | none => match rfRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1)] }
  let pm4C : Fir.Wasm.Module := { pm4 with functions := skeletons3 ++ #[probe4C] ++ preHelpers }
  have hFamFnsC : ∀ f ∈ pm4C.functions.toList, coreFamilyOfName f.name ≤ 18 := by
    intro f hf; simp only [pm4C, Array.toList_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hSk | rfl) | hPre
    · exact hFamFns f (by rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl hSk))
    · show coreFamilyOfName rlRewriteProbeName ≤ 18; decide +kernel
    · exact hFamFns f (by rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inr hPre)
  have hHasAllocC : pm4C.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hHasAlloc
    have hMem : pm4.functions[i] ∈ (skeletons3 ++ #[plan2ExtProbe opsAll extDecls
        (fun op => match rsbRuntimeName? op with | some nm => some nm | none => rfRuntimeName? op) extLookup] ++ preHelpers).toList := by
      rw [← hFns]; exact Array.getElem_mem_toList hi
    simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hMem
    have hInC : pm4.functions[i] ∈ pm4C.functions.toList := by
      simp only [pm4C, Array.toList_append, List.mem_append, List.mem_singleton]
      rcases hMem with (hSk | hPr) | hPre
      · exact Or.inl (Or.inl hSk)
      · exfalso; have hNm := beq_iff_eq.mp hEq; rw [hPr] at hNm
        have : rlRewriteProbeName ≠ ResidentAllocator.allocateName := by decide +kernel
        exact this hNm
      · exact Or.inr hPre
    obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInC)
    exact Array.any_eq_true.mpr ⟨j, hj, hAt ▸ hEq⟩
  obtain ⟨pm5C, strFns, hS16C, hFns5C, hRt5C, hImp5C, hMem5C, hG5C, hIn5C, hCD5C, hCDe5C, hDS5C,
      hExpEq5C, hExpSub5C, hExp19_5C, hStrNd, hStrSpec, hStrHas⟩ :=
    plan2_step_stringLiterals pm4C skeletons3 preHelpers opsAll hRtNdAll rfl hSkelEmpty hPreNR hRtEq hAllStr hImps hMem hFamFnsC hFamExps hHasAllocC
  have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  -- Unfold `hS16C` to extract `bindings` and transfer `rlitRewriteFn` + `rlitInstallBinding` to `pm4`!
  unfold rlApplyStep rlTransform ResidentLiteral.internalizeStrings at hS16C
  replace hS16C := except_mapError_eq_ok hS16C
  unfold rlitInternalizeMatching at hS16C
  simp only [Bool.false_eq_true, ↓reduceIte, pm4C, hHasAllocC, hMem, hMemBeq] at hS16C
  obtain ⟨bindings, hBsC, hS16C⟩ := except_bind_eq_ok hS16C
  have hAnyNameEq : ∀ nm, (skeletons3 ++ #[plan2ExtProbe opsAll extDecls
      (fun op => match rsbRuntimeName? op with | some nm => some nm | none => rfRuntimeName? op) extLookup] ++ preHelpers).any (·.name == nm) =
      (skeletons3 ++ #[probe4C] ++ preHelpers).any (·.name == nm) := fun nm => by
    rw [← Array.any_toList, ← Array.any_toList]
    simp only [Array.toList_append, List.any_append, List.any_cons, List.any_nil, plan2ExtProbe, probe4C]
  have hOpNameStr : ∀ (ord : Nat) (op : RuntimeOp), ResidentLiteral.isStringLiteral op = true →
      rlitOpName ord op = ResidentLiteral.stringName ord := by
    intro ord op hS; cases op with
    | literal l _ => cases l <;> first | rfl | cases hS
    | _ => cases hS
  have hBsA : Array.mapM (fun x : RuntimeOp × Nat =>
      if (((pm4.imports.any fun x_1 => x_1.declaration? == some (rlitOpName x.2 x.1)) ||
            pm4.functions.any fun x_1 => x_1.name == rlitOpName x.2 x.1) ||
          pm4.exports.contains (rlitOpName x.2 x.1)) = true then do
        throw (ResidentLiteral.LinkError.reservedDeclaration (rlitOpName x.2 x.1))
        let function ← ResidentLiteral.literalFunction x.2 x.1
        pure (rlitBindingMk x.1 (rlitOpName x.2 x.1) function)
      else do
        let function ← ResidentLiteral.literalFunction x.2 x.1
        pure (rlitBindingMk x.1 (rlitOpName x.2 x.1) function))
      (pm4.runtimeOperations.filter ResidentLiteral.isStringLiteral).toList.zipIdx.toArray = .ok bindings := by
    rw [hFns, ← hBsC, Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
    congr 1; apply list_mapM_congr_left; intro x _; rw [hAnyNameEq]
  let namesMap : Std.HashMap RuntimeOp Name :=
    bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
      fun m b => m.insert (rlitBOpProj b) (rlitBNmProj b)
  obtain ⟨fns5C, hInstC, hS16C⟩ := except_bind_eq_ok hS16C
  simp only [pure, Except.pure, Except.ok.injEq] at hS16C
  have hFns5CEq : fns5C = skeletons3 ++ #[{
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := opsAll.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup opsAll p.1 with
          | some nm => .declaration nm | none => .runtime p.1)] }] ++ preHelpers ++ strFns :=
    (congrArg Module.functions hS16C).trans hFns5C
  -- Extract `namesMap.get? op` from `hBsC`
  have hFiltStr : pm4.runtimeOperations.filter ResidentLiteral.isStringLiteral = pm4.runtimeOperations :=
    Array.filter_eq_self.mpr fun op hop => by
      have hM : op ∈ (opsAll.filter ResidentLiteral.isStringLiteral).toList := hRtEq ▸ Array.mem_toList_iff.mpr hop
      rw [Array.toList_filter, List.mem_filter] at hM; exact hM.2
  have hNamesGet : ∀ op, namesMap.get? op =
      if op ∈ pm4.runtimeOperations.toList then some (ResidentLiteral.stringName (pm4.runtimeOperations.toList.idxOf op)) else none := by
    have hMapInv : ∀ (xs : List (RuntimeOp × Nat)) (bs : List rlitBinding),
        (∀ x ∈ xs, ResidentLiteral.isStringLiteral x.1 = true) →
        xs.mapM (fun x : RuntimeOp × Nat =>
          if (((pm4.imports.any fun x_1 => x_1.declaration? == some (rlitOpName x.2 x.1)) ||
                (skeletons3 ++ #[probe4C] ++ preHelpers).any fun x_1 => x_1.name == rlitOpName x.2 x.1) ||
              pm4.exports.contains (rlitOpName x.2 x.1)) = true then do
            throw (ResidentLiteral.LinkError.reservedDeclaration (rlitOpName x.2 x.1))
            let function ← ResidentLiteral.literalFunction x.2 x.1
            pure (rlitBindingMk x.1 (rlitOpName x.2 x.1) function)
          else do
            let function ← ResidentLiteral.literalFunction x.2 x.1
            pure (rlitBindingMk x.1 (rlitOpName x.2 x.1) function)) = .ok bs →
        bs.map (fun b => (rlitBOpProj b, rlitBNmProj b)) = xs.map (fun x => (x.1, ResidentLiteral.stringName x.2)) := by
      intro xs; induction xs with
      | nil => intro bs _ h; simp [pure, Except.pure] at h; subst h; rfl
      | cons a tl ih =>
          intro bs hAllS h; rw [List.mapM_cons] at h
          obtain ⟨b0, hB0, hRest⟩ := except_bind_eq_ok h
          obtain ⟨bs', hTl, hEnd⟩ := except_bind_eq_ok hRest
          simp only [pure, Except.pure, Except.ok.injEq] at hEnd; subst hEnd
          by_cases hRes : (((pm4.imports.any fun x_1 => x_1.declaration? == some (rlitOpName a.2 a.1)) ||
              (skeletons3 ++ #[probe4C] ++ preHelpers).any fun x_1 => x_1.name == rlitOpName a.2 a.1) ||
              pm4.exports.contains (rlitOpName a.2 a.1)) = true
          · simp only [hRes, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hB0; cases hB0
          · simp only [hRes] at hB0
            obtain ⟨fn, hFn, hMk⟩ := except_bind_eq_ok hB0
            simp only [pure, Except.pure, Except.ok.injEq] at hMk; subst hMk
            have hON := hOpNameStr a.2 a.1 (hAllS a List.mem_cons_self)
            simp [ih bs' (fun x hx => hAllS x (List.mem_cons_of_mem _ hx)) hTl, hON]
    have hBsList := array_mapM_eq_ok_toList hBsC
    rw [hFiltStr, List.toList_toArray] at hBsList
    have hPairs := hMapInv _ bindings.toList (fun x hx => by
      have hIn : x.1 ∈ (opsAll.filter ResidentLiteral.isStringLiteral).toList := hRtEq ▸ mem_fst_of_mem_zipIdx hx
      rw [Array.toList_filter, List.mem_filter] at hIn; exact hIn.2) hBsList
    have hFoldMap : ∀ (ls : List (RuntimeOp × Name)) (acc : Std.HashMap RuntimeOp Name),
        (ls.map Prod.fst).Nodup →
        (∀ p ∈ ls, acc.get? p.1 = none) →
        ∀ op, (ls.foldl (fun m p => m.insert p.1 p.2) acc).get? op =
          match ls.find? (·.1 == op) with | some p => some p.2 | none => acc.get? op := by
      intro ls; induction ls with
      | nil => intro acc _ _ _; rfl
      | cons hd tl ih =>
          intro acc hNd hDisj op
          rw [List.map_cons, List.nodup_cons] at hNd
          rw [List.foldl_cons, List.find?_cons]
          rw [ih (acc.insert hd.1 hd.2) hNd.2 (fun p hp => by
            have hNe : hd.1 ≠ p.1 := fun hEq => hNd.1 (hEq ▸ List.mem_map_of_mem hp)
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
            simp [beq_false_of_ne hNe, ← Std.HashMap.get?_eq_getElem?, hDisj p (List.mem_cons_of_mem _ hp)]) op]
          cases hEq : (hd.1 == op) with
          | true =>
              have hOpEq := beq_iff_eq.mp hEq; subst hOpEq
              have hNone : tl.find? (·.1 == hd.1) = none := by
                rw [List.find?_eq_none]; intro p hp hB
                exact hNd.1 (beq_iff_eq.mp hB ▸ List.mem_map_of_mem hp)
              rw [hNone]; simp [Std.HashMap.get?_eq_getElem?]
          | false =>
              cases tl.find? (·.1 == op) with
              | some p => rfl
              | none =>
                  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
                  simp [hEq, ← Std.HashMap.get?_eq_getElem?]
    have hFoldEq : namesMap = (bindings.toList.map (fun b => (rlitBOpProj b, rlitBNmProj b))).foldl (fun m p => m.insert p.1 p.2)
        (Std.HashMap.emptyWithCapacity bindings.size) := by
      dsimp only [namesMap]; rw [← Array.foldl_toList, List.foldl_map]
    rw [hFoldEq, hPairs]
    have hRt4Nd : pm4.runtimeOperations.toList.Nodup := by
      rw [hRtEq, Array.toList_filter]; exact hRtNdAll.filter _
    have hFstNd : ((pm4.runtimeOperations.toList.zipIdx.map fun x => (x.1, ResidentLiteral.stringName x.2)).map Prod.fst).Nodup := by
      rw [List.map_map]; have hEq : (pm4.runtimeOperations.toList.zipIdx.map (Prod.fst ∘ fun x => (x.1, ResidentLiteral.stringName x.2))) = pm4.runtimeOperations.toList := by
        apply List.ext_getElem (by simp); intro i _ _; simp
      rw [hEq]; exact hRt4Nd
    intro op
    rw [hFoldMap _ _ hFstNd (fun _ _ => by simp [Std.HashMap.get?_eq_getElem?]) op]
    by_cases hIn : op ∈ pm4.runtimeOperations.toList
    · simp only [hIn, ↓reduceIte]
      have hIdxLt : pm4.runtimeOperations.toList.idxOf op < pm4.runtimeOperations.toList.length := List.idxOf_lt_length_of_mem hIn
      have hFind : (pm4.runtimeOperations.toList.zipIdx.map fun x => (x.1, ResidentLiteral.stringName x.2)).find? (·.1 == op) =
          some (op, ResidentLiteral.stringName (pm4.runtimeOperations.toList.idxOf op)) := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp, pm4.runtimeOperations.toList.idxOf op, by simpa using hIdxLt,
          by simp [List.getElem_idxOf hIdxLt], fun j hj => ?_⟩
        have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hRt4Nd)
        have hNe := hPw j (pm4.runtimeOperations.toList.idxOf op) (Nat.lt_trans hj hIdxLt) hIdxLt hj
        rw [List.getElem_idxOf hIdxLt] at hNe; simp [beq_false_of_ne (by simpa using hNe)]
      rw [hFind]
    · simp only [hIn, ↓reduceIte]
      have hNone : (pm4.runtimeOperations.toList.zipIdx.map fun x => (x.1, ResidentLiteral.stringName x.2)).find? (·.1 == op) = none := by
        rw [List.find?_eq_none]; intro p hp hB
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact hIn (beq_iff_eq.mp hB ▸ mem_fst_of_mem_zipIdx hx)
      rw [hNone]; simp [Std.HashMap.get?_eq_getElem?]
  -- Rewrite `pm4.functions`
  have hMapNoRt : ∀ (f : Function), (∀ x ∈ f.body, NoRuntimeOpInstr x) → rlitRewriteFn namesMap f = f := by
    intro f hNR; unfold rlitRewriteFn
    have hB : f.body.map (rlitRewriteInstr namesMap) = f.body :=
      noRuntimeOp_map_runtimeCallMap_id _ _ (instruction_mapCalls_isRuntimeCallMap _) f.body hNR
    cases f; simp [hB]
  have hSkId : skeletons3.map (rlitRewriteFn namesMap) = skeletons3 := by
    apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map]; exact hMapNoRt _ fun x hx => by rw [hSkelEmpty _ (Array.getElem_mem_toList _)] at hx; cases hx
  have hPreId : preHelpers.map (rlitRewriteFn namesMap) = preHelpers := by
    apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map]; exact hMapNoRt _ (hPreNR _ (Array.getElem_mem_toList _))
  have hPr5A : (#[plan2ExtProbe opsAll extDecls
      (fun op => match rsbRuntimeName? op with | some nm => some nm | none => rfRuntimeName? op) extLookup]).map (rlitRewriteFn namesMap) =
      #[plan2ExtProbe opsAll extDecls (plan2Lookup opsAll) extLookup] := by
    apply Array.ext (by simp); intro i h1 _
    have hi : i = 0 := by simp at h1; omega
    subst hi; simp only [Array.getElem_map, List.getElem_toArray, List.getElem_cons_zero]
    unfold rlitRewriteFn plan2ExtProbe; congr 1; rw [List.map_map]
    apply List.map_congr_left; intro ⟨tgt, idx⟩ _
    cases tgt with
    | declaration d =>
        simp only [Function.comp_def, rlitRewriteInstr, Instruction.mapCalls]
        rw [plan2Block_decl_map]; rfl
    | runtime op =>
        simp only [Function.comp_def, rlitRewriteInstr, Instruction.mapCalls, List.map_cons, List.map_nil, plan2Lookup, plan2Block]
        cases hRsb : rsbRuntimeName? op with
        | some _ => simp [Instruction.mapCalls]
        | none =>
            cases hRf : rfRuntimeName? op with
            | some _ => simp [Instruction.mapCalls]
            | none =>
                simp only [Instruction.mapCalls, hNamesGet op, hRtEq, Array.toList_filter, List.mem_filter]
                by_cases hInS : op ∈ opsAll.toList ∧ ResidentLiteral.isStringLiteral op = true
                · have hM : op ∈ opsAll ∧ ResidentLiteral.isStringLiteral op = true := ⟨Array.mem_toList_iff.mp hInS.1, hInS.2⟩
                  simp [hInS]
                · have hNM : ¬ (op ∈ opsAll ∧ ResidentLiteral.isStringLiteral op = true) := fun h => hInS ⟨Array.mem_toList_iff.mpr h.1, h.2⟩
                  simp [hNM]
  have hRewA : pm4.functions.map (rlitRewriteFn namesMap) =
      skeletons3 ++ #[plan2ExtProbe opsAll extDecls (plan2Lookup opsAll) extLookup] ++ preHelpers := by
    rw [hFns]; simp only [Array.map_append, hSkId, hPreId, hPr5A]
  -- Transfer `bindings.foldlM rlitInstallBinding`
  have hInstTransfer : ∀ (ls : List rlitBinding) (p1 p2 : Function) (acc : Array Function) (out : Array Function),
      p1.name = p2.name →
      ls.foldlM rlitInstallBinding (skeletons3 ++ #[p1] ++ acc) = .ok out →
      ∃ tail, out = skeletons3 ++ #[p1] ++ tail ∧
        ls.foldlM rlitInstallBinding (skeletons3 ++ #[p2] ++ acc) = .ok (skeletons3 ++ #[p2] ++ tail) := by
    intro ls; induction ls with
    | nil => intro p1 p2 acc out _ h; simp [pure, Except.pure] at h; subst h; exact ⟨acc, rfl, rfl⟩
    | cons b tl ih =>
        intro p1 p2 acc out hPNm h; rw [List.foldlM_cons] at h ⊢
        have hAnyEq : (skeletons3 ++ #[p1] ++ acc).any (·.name == rlitBNm b) =
            (skeletons3 ++ #[p2] ++ acc).any (·.name == rlitBNm b) := by
          rw [← Array.any_toList, ← Array.any_toList]
          simp only [Array.toList_append, List.any_append, List.any_cons, List.any_nil, hPNm]
        obtain ⟨mid1, hStep1, hTl1⟩ := except_bind_eq_ok h
        rcases b with ⟨op, nm, fn⟩
        unfold rlitInstallBinding at hStep1 ⊢
        dsimp only [rlitBNm] at hStep1 hAnyEq ⊢
        rw [hAnyEq] at hStep1
        cases hA : (skeletons3 ++ #[p2] ++ acc).any (·.name == nm) with
        | true => simp only [hA, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hStep1; cases hStep1
        | false =>
            simp only [hA, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hStep1
            subst hStep1
            simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
            have hP1 : (skeletons3 ++ #[p1] ++ acc).push fn = skeletons3 ++ #[p1] ++ acc.push fn := by
              simp only [Array.push_eq_append, Array.append_assoc]
            have hP2 : (skeletons3 ++ #[p2] ++ acc).push fn = skeletons3 ++ #[p2] ++ acc.push fn := by
              simp only [Array.push_eq_append, Array.append_assoc]
            rw [hP1] at hTl1; rw [hP2]
            exact ih p1 p2 (acc.push fn) out hPNm hTl1
  have hPreC : (skeletons3 ++ #[probe4C] ++ preHelpers).map (rlitRewriteFn namesMap) =
      skeletons3 ++ #[rlitRewriteFn namesMap probe4C] ++ preHelpers := by
    simp only [Array.map_append, hSkId, hPreId, Array.map_singleton]
  rw [hPreC, ← Array.foldlM_toList] at hInstC
  obtain ⟨tail5, hOut5, hInstA⟩ := hInstTransfer bindings.toList (rlitRewriteFn namesMap probe4C)
    (plan2ExtProbe opsAll extDecls (plan2Lookup opsAll) extLookup) preHelpers fns5C rfl hInstC
  have hTail5Eq : tail5 = preHelpers ++ strFns := by
    refine array_append_left_cancel ?_ (hOut5.symm.trans (by rw [hFns5CEq, Array.append_assoc]))
    simp only [Array.size_append]; rfl
  subst tail5
  let pm5 : Fir.Wasm.Module := {
    pm5C with
    functions := skeletons3 ++ #[plan2ExtProbe opsAll extDecls (plan2Lookup opsAll) extLookup] ++ preHelpers ++ strFns }
  have hStep16A : rlApplyStep false .stringLiterals pm4 = .ok pm5 := by
    have hRaw : ResidentLiteral.internalizeStrings pm4 false = .ok pm5 := by
      unfold ResidentLiteral.internalizeStrings rlitInternalizeMatching
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hMem, hMemBeq]
      rw [hBsA]; dsimp only [Bind.bind, Except.bind]
      rw [show pm4.functions.map (rlitRewriteFn namesMap) =
          skeletons3 ++ #[plan2ExtProbe opsAll extDecls (plan2Lookup opsAll) extLookup] ++ preHelpers from hRewA]
      have hInstA' : bindings.foldlM rlitInstallBinding
          (skeletons3 ++ #[plan2ExtProbe opsAll extDecls (plan2Lookup opsAll) extLookup] ++ preHelpers) =
          .ok (skeletons3 ++ #[plan2ExtProbe opsAll extDecls (plan2Lookup opsAll) extLookup] ++ preHelpers ++ strFns) := by
        rw [← Array.foldlM_toList]; simpa [Array.append_assoc] using hInstA
      rw [hInstA']; simp only [pure, Except.pure, Except.ok.injEq]
      dsimp only [pm5]; rw [← hS16C]
    simp only [rlApplyStep, rlTransform, hRaw, Except.mapError]
  exact ⟨pm5, strFns, hStep16A, rfl, hRt5C, hImp5C, hMem5C, hG5C, hIn5C, hCD5C, hCDe5C, hDS5C,
    hExpEq5C, hExpSub5C, hExp19_5C, hStrNd, hStrSpec, hStrHas⟩

/-- Run a list of external step slots `steps ⊆ plan2AllExtSteps` across `pm`,
invoking `fam.step_ok` when `suite.familyFor s = some fam` and `plan2_ext_step_noop`
when `suite.familyFor s = none`. -/
theorem plan2_ext_steps_run
    (suite : ExtFamilySuite)
    (steps : List ResidentLinker.Step)
    (hStepsSub : ∀ s ∈ steps, s ∈ plan2AllExtSteps)
    (hStepsNd : steps.Nodup)
    (hOrder : steps.Pairwise StringOrder)
    (hRanks : steps.Pairwise (fun a b => SiteTable.rank a < SiteTable.rank b))
    (skeletons : Array Function) (opsAll : Array RuntimeOp) (extDecls : Array Name)
    (rtLookup : RuntimeOp → Option Name)
    (hSkelEmpty : ∀ f ∈ skeletons.toList, f.body = [])
    (hRtNdAll : opsAll.toList.Nodup)
    (hNoUnbox8 : ∀ op ∈ (opsAll.filter (fun op => !(rtLookup op).isSome)).toList, op ≠ .unbox .uint8)
    (hNoUnbox32 : ∀ op ∈ (opsAll.filter (fun op => !(rtLookup op).isSome)).toList, op ≠ .unbox .uint32)
    (hFloatDone : .floatAvailable ∈ steps →
      ∀ op ∈ (opsAll.filter (fun op => !(rtLookup op).isSome)).toList, rfRuntimeName? op = none)
    (pm0 : Fir.Wasm.Module) (extLookup0 : Name → Option Name)
    (preHelpers0 : Array Function) (remExtImps0 : Array Fir.Wasm.Import)
    (hBefore0 : ∀ s ∈ steps, SiteTable.Before s extDecls extLookup0)
    (hMod0 : .natModAvailable ∈ steps → ∀ imp ∈ remExtImps0.toList,
      imp.declaration? ≠ some ResidentNatMod.declaration)
    (hFns0 : pm0.functions = skeletons ++ #[plan2ExtProbe opsAll extDecls rtLookup extLookup0] ++ preHelpers0)
    (hPreNR0 : ∀ f ∈ preHelpers0.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x)
    (hPreCF0 : ∀ f ∈ preHelpers0.toList, callsAllFirInstr.callsAllFirList f.body = true)
    (hRt0 : pm0.runtimeOperations = opsAll.filter (fun op => !(rtLookup op).isSome))
    (hImps0 : pm0.imports = pm0.runtimeOperations.mapIdx runtimeImport ++ remExtImps0)
    (hMem0 : pm0.memory = some ResidentRuntime.residentMemory)
    (hExtValid0 : ValidExtImps remExtImps0)
    (hRem0Spec : ∀ imp ∈ remExtImps0.toList, ∀ d, imp.declaration? = some d →
      d ∈ extDecls.toList ∧ extLookup0 d = none ∧
      ∃ s ∈ plan2AllExtSteps, ∃ fam, suite.familyFor s = some fam ∧
        fam.ownsDecl d = true ∧ fam.expectedSig d = some imp.signature)
    (hExtDecls0 : ∀ d ∈ extDecls.toList, ∀ s ∈ steps, ∀ fam, suite.familyFor s = some fam →
      fam.ownsDecl d = true →
      extLookup0 d = none ∧ ∃ imp ∈ remExtImps0.toList, imp.declaration? = some d)
    (hNoHelpFn0 : ∀ s ∈ steps, ∀ fam, suite.familyFor s = some fam →
      ∀ f ∈ pm0.functions.toList, SlotClear s (fam.ownsHelper f.name) (EarlierString preHelpers0 f))
    (hNoHelpExp0 : ∀ s ∈ steps, ∀ fam, suite.familyFor s = some fam →
      ∀ e ∈ pm0.exports.toList, SlotClear s (fam.ownsHelper e) (∃ f ∈ preHelpers0.toList, f.name = e))
    (hHasAlloc0 : pm0.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hHasRec0 : pm0.functions.any (·.name == ResidentAllocator.recycleName) = true)
    (hHasOom0 : pm0.functions.any (·.name == ResidentAllocator.oomTrapName) = true)
    (hHasInc0 : pm0.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true)
    (hHasDec0 : pm0.functions.any (·.name == ResidentRelease.decrementOnceName) = true)
    (hHasRnum0 : ∀ nm ∈ ResidentNumeric.helperNames.toList, pm0.functions.any (·.name == nm) = true)
    (hHasRbn0 : ∀ nm ∈ ResidentBigNumeric.helperNames.toList, pm0.functions.any (·.name == nm) = true)
    (hUnbox0 : ∀ u, DemandUnbox u → ∀ f ∈ preHelpers0.toList, f.name = u.name → f = u)
    (hSkelNoUnbox : ∀ u, DemandUnbox u → ∀ f ∈ skeletons.toList, f.name ≠ u.name)
    (hRtFir : ∀ op nm, rtLookup op = some nm → isFirSimpleName nm = true)
    (hExtFir0 : ∀ d nm, extLookup0 d = some nm → isFirSimpleName nm = true)
    (hExtDeclsNoU32 : ∀ d ∈ extDecls.toList, extLookup0 d = none → d ≠ `UInt32.decEq) :
    let ownedBySteps (d : Name) : Bool :=
      steps.any fun s => match suite.familyFor s with | some fam => fam.ownsDecl d | none => false
    let helperOfSteps (d : Name) : Option Name :=
      steps.findSome? fun s => match suite.familyFor s with
        | some fam => if fam.ownsDecl d then some (fam.helperNameOf d) else none
        | none => none
    ∃ (pmOut : Fir.Wasm.Module) (addedAll : Array Function),
      rlApplySteps false steps pm0 = .ok pmOut ∧
      pmOut.functions = skeletons ++
        #[plan2ExtProbe opsAll extDecls rtLookup (fun d => match helperOfSteps d with | some nm => some nm | none => extLookup0 d)] ++
        preHelpers0 ++ addedAll ∧
      pmOut.runtimeOperations = pm0.runtimeOperations ∧
      pmOut.imports = pm0.runtimeOperations.mapIdx runtimeImport ++
        remExtImps0.filter (fun imp => match imp.declaration? with | some d => !ownedBySteps d | none => true) ∧
      pmOut.memory = some ResidentRuntime.residentMemory ∧
      pmOut.globals = pm0.globals ∧
      pmOut.initializers = pm0.initializers ∧
      pmOut.closureDispatch = pm0.closureDispatch ∧
      pmOut.closureDescriptors = pm0.closureDescriptors ∧
      pmOut.dataSegments = pm0.dataSegments ∧
      (pm0.exports.toList.Nodup → pmOut.exports.toList.Nodup) ∧
      (∀ e ∈ pm0.exports.toList, e ∈ pmOut.exports.toList) ∧
      (∀ e ∈ pmOut.exports.toList, e ∈ pm0.exports.toList ∨ e ∈ (addedAll.map (·.name)).toList) ∧
      (addedAll.map (·.name)).toList.Nodup ∧
      (∀ f ∈ addedAll.toList, ∀ g ∈ pm0.functions.toList, f.name ≠ g.name) ∧
      (∀ f ∈ addedAll.toList,
        ((∃ s ∈ steps, ∃ fam, suite.familyFor s = some fam ∧ fam.ownsHelper f.name = true) ∨
          DemandUnbox f) ∧
        (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
        f.body.all noGlobalAccessBool = true ∧
        callsAllFirInstr.callsAllFirList f.body = true ∧ BoundsOrigin f) ∧
      (∀ imp ∈ remExtImps0.toList, ∀ d, imp.declaration? = some d → ownedBySteps d = true →
        ∃ nm, helperOfSteps d = some nm ∧ ∃ f ∈ addedAll.toList, f.name = nm ∧ f.signature = imp.signature) ∧
      (∀ (mFinal : Fir.Wasm.Module),
        CoreHelpersInModule mFinal →
        (∀ f ∈ mFinal.functions.toList, mFinal.checkIndex.callSignature? (.declaration f.name) = some f.signature) →
        (∀ f ∈ preHelpers0.toList, f ∈ mFinal.functions.toList) →
        (∀ f ∈ addedAll.toList, f ∈ mFinal.functions.toList) →
        ∀ f ∈ addedAll.toList, validateFunctionWithIndex mFinal.checkIndex mFinal f = .ok ()) := by
  induction steps generalizing pm0 extLookup0 preHelpers0 remExtImps0 with
  | nil =>
      refine ⟨pm0, #[], rfl, ?_, rfl, ?_, hMem0, rfl, rfl, rfl, rfl, rfl, id, fun _ h => h, fun _ h => Or.inl h,
        by simp, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h⟩
      · simp [hFns0]
      · rw [hImps0]; congr 1
        exact (Array.filter_eq_self.mpr fun imp _ => by cases imp.declaration? <;> rfl).symm
  | cons s tl ih =>
      rw [List.nodup_cons] at hStepsNd
      rw [List.pairwise_cons] at hOrder hRanks
      have hsInAll : s ∈ plan2AllExtSteps := hStepsSub s List.mem_cons_self
      have hCol0 : collectRuntimeOps pm0.functions = pm0.runtimeOperations := by
        rw [hFns0]; dsimp only [plan2ExtProbe]
        rw [collectRuntimeOps_of_anyProbe skeletons preHelpers0 _ hSkelEmpty hPreNR0]
        change collectRuntimeOps #[plan2ExtProbe opsAll extDecls rtLookup extLookup0] = _
        rw [collectRuntimeOps_plan2ExtProbe opsAll extDecls rtLookup extLookup0 hRtNdAll, hRt0]
      have hHasAnyAppend : ∀ (base extra : Array Function) (nm : Name),
          base.any (·.name == nm) = true → (base ++ extra).any (·.name == nm) = true := by
        intro base extra nm hA
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        exact Array.any_eq_true.mpr ⟨i, by simp; omega, by simp [Array.getElem_append_left hi, hEq]⟩
      have hHasAnySwapProbe : ∀ (p1 p2 : Function) (pre extra : Array Function) (nm : Name),
          p1.name = p2.name →
          (skeletons ++ #[p1] ++ pre).any (·.name == nm) = true →
          (skeletons ++ #[p2] ++ pre ++ extra).any (·.name == nm) = true := by
        intro p1 p2 pre extra nm hPNm hA
        rw [← Array.any_toList] at hA ⊢
        simp only [Array.toList_append, List.any_append, List.any_cons, List.any_nil] at hA ⊢
        rw [← hPNm]
        simp only [Bool.or_eq_true] at hA ⊢
        exact Or.inl hA
      cases hFam : suite.familyFor s with
      | none =>
          have hAbsent : ∀ d ∈ (plan2ExtStepDecls s).toList, pm0.imports.any (·.declaration? == some d) = false := by
            intro d hd
            rw [hImps0, Array.any_eq_false]; intro i hi hEq
            have hMemI : (pm0.runtimeOperations.mapIdx runtimeImport ++ remExtImps0)[i] ∈
                (pm0.runtimeOperations.mapIdx runtimeImport ++ remExtImps0).toList := Array.getElem_mem_toList hi
            rw [Array.toList_append, List.mem_append] at hMemI
            rcases hMemI with hRt | hExt
            · obtain ⟨k, _, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRt)
              rw [← hAt] at hEq; simp [runtimeImport, Import.declaration?] at hEq
            · obtain ⟨_, _, s', hs', fam', hF', hO', _⟩ := hRem0Spec _ hExt d (beq_iff_eq.mp hEq)
              exact absurd hd ((suite.declClean s' fam' hs' hF' d hO').2.2.2.2.2.2.2.2.1 s hsInAll hFam)
          have hHasVN : pm0.functions.any (·.name == ResidentNumeric.validateNaturalName) = true :=
            hHasRnum0 _ (by decide +kernel)
          have hHasNL : pm0.functions.any (·.name == ResidentNumeric.naturalLowName) = true :=
            hHasRnum0 _ (by decide +kernel)
          have hHasNH : pm0.functions.any (·.name == ResidentNumeric.naturalHighName) = true :=
            hHasRnum0 _ (by decide +kernel)
          have hNoop : rlApplyStep false s pm0 = .ok pm0 :=
            plan2_ext_step_noop s hsInAll pm0 hMem0
              (fun he op ho => hFloatDone (List.mem_cons.mpr (.inl he.symm)) op (hRt0 ▸ ho)) hAbsent
              (fun he => by
                rw [hImps0, ← Array.any_toList, Array.toList_append, List.any_eq_false]
                intro imp hi eq
                rcases List.mem_append.mp hi with h | h
                · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
                  simp [runtimeImport, Import.declaration?] at eq
                · exact hMod0 (List.mem_cons.mpr (.inl he.symm)) imp h (beq_iff_eq.mp eq)) hCol0
              hHasAlloc0 hHasRec0 hHasOom0 hHasInc0 hHasDec0 hHasVN hHasNL hHasNH
          obtain ⟨pmOut, addedAll, hStepsTl, hFnsO, hRtO, hImpO, hMemO, hGO, hInO, hCDO, hCDeO, hDSO,
              hExpNdO, hExpSubO, hExpOrO, hAddNdO, hAddDisjO, hAddSpecO, hAddCovO, hAddValO⟩ :=
            ih (fun u hu => hStepsSub u (List.mem_cons_of_mem _ hu)) hStepsNd.2 hOrder.2 hRanks.2
              (fun h => hFloatDone (List.mem_cons_of_mem _ h))
              pm0 extLookup0 preHelpers0 remExtImps0
              (fun u hu => hBefore0 u (List.mem_cons_of_mem _ hu))
              (fun h => hMod0 (List.mem_cons_of_mem _ h)) hFns0 hPreNR0 hPreCF0 hRt0 hImps0 hMem0 hExtValid0
              hRem0Spec (fun d hd u hu => hExtDecls0 d hd u (List.mem_cons_of_mem _ hu))
              (fun u hu => hNoHelpFn0 u (List.mem_cons_of_mem _ hu))
              (fun u hu => hNoHelpExp0 u (List.mem_cons_of_mem _ hu))
              hHasAlloc0 hHasRec0 hHasOom0 hHasInc0 hHasDec0 hHasRnum0 hHasRbn0 hUnbox0 hExtFir0 hExtDeclsNoU32
          refine ⟨pmOut, addedAll, ?_, ?_, hRtO, ?_, hMemO, hGO, hInO, hCDO, hCDeO, hDSO,
            hExpNdO, hExpSubO, hExpOrO, hAddNdO, hAddDisjO, ?_, ?_, hAddValO⟩
          · simp only [rlApplySteps, hNoop, Bind.bind, Except.bind]; exact hStepsTl
          · simpa [hFam] using hFnsO
          · simpa [hFam] using hImpO
          · intro f hf
            obtain ⟨hKind, hNR, hNG, hCF⟩ := hAddSpecO f hf
            refine ⟨?_, hNR, hNG, hCF⟩
            rcases hKind with ⟨u, hu, fam, hFu, hHu⟩ | hU
            · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, fam, hFu, hHu⟩
            · exact Or.inr hU
          · intro imp himp d hD hOwn
            simp only [List.any_cons, hFam, Bool.false_or] at hOwn
            obtain ⟨nm, hH, hEx⟩ := hAddCovO imp himp d hD hOwn
            exact ⟨nm, by simpa [hFam] using hH, hEx⟩
      | some fam =>
          have hStepEq : fam.step = s := suite.stepMatches s fam hFam
          have hFamStep := fam.step_ok pm0 skeletons opsAll extDecls rtLookup extLookup0 preHelpers0 remExtImps0
            (by rw [hStepEq]; exact hBefore0 s List.mem_cons_self) hFns0 hSkelEmpty hPreNR0 hPreCF0 hImps0 hCol0 hMem0 hExtValid0
            (fun imp himp d hD => by
              obtain ⟨hInD, hLook0, s', hs', fam', hF', hO', hSig'⟩ := hRem0Spec imp himp d hD
              refine ⟨hInD, hLook0, fun hO => ?_⟩
              by_cases hEqS : s' = s
              · subst hEqS
                have hEqF : fam' = fam := Option.some.inj (hF'.symm.trans hFam)
                subst hEqF; exact hSig'
              · have hFalse := suite.disjDecls s' s fam' fam hs' hsInAll hEqS hF' hFam d hO'
                rw [hFalse] at hO; cases hO)
            (fun d hd hO => hExtDecls0 d hd s List.mem_cons_self fam hFam hO)
            (by rw [hStepEq]; exact hNoHelpFn0 s List.mem_cons_self fam hFam)
            (by rw [hStepEq]; exact hNoHelpExp0 s List.mem_cons_self fam hFam)
            (fun imp himp d hD => by
              obtain ⟨_, _, s', hs', fam', hF', hO', _⟩ := hRem0Spec imp himp d hD
              exact suite.declsDisjHelpers s' s fam' fam hs' hsInAll hF' hFam d hO')
            (fun imp himp => by
              obtain ⟨d, _, hK, _, _, _⟩ := hExtValid0.allExternal imp himp
              have hD : imp.declaration? = some d := by simp [Import.declaration?, hK]
              obtain ⟨_, _, s', hs', fam', hF', hO', _⟩ := hRem0Spec imp himp d hD
              have hClean := suite.declClean s' fam' hs' hF' d hO'
              have hSafe := (fam'.declSafe d hO').1
              have h15 : coreFamilyOfName ResidentScalarBox.unboxUInt8Name = 15 := by decide +kernel
              refine ⟨by rw [hD]; exact fun h => hClean.1 (Option.some.inj h),
                by rw [hD]; intro h; have hEq := Option.some.inj h; rw [hEq, h15] at hSafe; omega⟩)
            (fun imp himp he => by
              obtain ⟨_, _, _, _, fam', _, ho, _⟩ := hRem0Spec imp himp _ he
              exact absurd (fam'.declSafe _ ho).1 (by decide +kernel))
            (fun op hop => hNoUnbox8 op (hRt0 ▸ hop))
            (fun op hop => hNoUnbox32 op (hRt0 ▸ hop))
            (fun he op ho => hFloatDone (List.mem_cons.mpr (.inl (he.symm.trans hStepEq))) op (hRt0 ▸ ho))
            hHasAlloc0 hHasRec0 hHasOom0 hHasInc0 hHasDec0 hHasRnum0 hHasRbn0 hUnbox0 hSkelNoUnbox hRtFir hExtFir0 hExtDeclsNoU32
          obtain ⟨pm1, added1, hStep1, hFns1, hRt1, hImp1, hMem1, hG1, hIn1, hCD1, hCDe1, hDS1,
              hExpNd1, hExpSub1, hExpOr1, hAdd1Nd, hAdd1Disj, hAdd1Spec, hAdd1Cov, hOrigin1, hAdd1Val⟩ := hFamStep
          let extLookup1 : Name → Option Name := fun d => if fam.ownsDecl d then some (fam.helperNameOf d) else extLookup0 d
          let remExtImps1 := remExtImps0.filter (fun imp => match imp.declaration? with | some d => !fam.ownsDecl d | none => true)
          have hPreNR1 : ∀ f ∈ (preHelpers0 ++ added1).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
            intro f hf; rw [Array.toList_append, List.mem_append] at hf
            rcases hf with hP | hA
            · exact hPreNR0 f hP
            · exact (hAdd1Spec f hA).2.1
          have hPreCF1 : ∀ f ∈ (preHelpers0 ++ added1).toList, callsAllFirInstr.callsAllFirList f.body = true := by
            intro f hf; rw [Array.toList_append, List.mem_append] at hf
            rcases hf with hP | hA
            · exact hPreCF0 f hP
            · exact (hAdd1Spec f hA).2.2.2
          have hHasIn1 : ∀ nm, pm0.functions.any (·.name == nm) = true → pm1.functions.any (·.name == nm) = true := by
            intro nm hA; rw [hFns1]; rw [hFns0] at hA
            exact hHasAnySwapProbe (plan2ExtProbe opsAll extDecls rtLookup extLookup0)
              (plan2ExtProbe opsAll extDecls rtLookup extLookup1) preHelpers0 added1 nm rfl hA
          have hUnbox1 : ∀ u, DemandUnbox u → ∀ f ∈ (preHelpers0 ++ added1).toList,
              f.name = u.name → f = u := by
            intro u hu f hf hNm
            rw [Array.toList_append, List.mem_append] at hf
            rcases hf with hP | hA
            · exact hUnbox0 u hu f hP hNm
            · rcases (hAdd1Spec f hA).1 with hO | hU
              · have hZ := (fam.helperDisjoint f.name hO).1
                rw [hNm, hu.family] at hZ
                cases hZ
              · exact hU.unique hu hNm
          have clearAdded (u : ResidentLinker.Step) (hu : u ∈ tl) (famU : OutOfLineExternalFamily)
              (hFU : suite.familyFor u = some famU) (f : Function) (hf : f ∈ added1.toList) :
              SlotClear u (famU.ownsHelper f.name) (EarlierString (preHelpers0 ++ added1) f) := by
            have ne : s ≠ u := fun h => hStepsNd.1 (h.symm ▸ hu)
            rcases (hAdd1Spec f hf).1 with hO | hU
            · rcases suite.disjHelpers s u fam famU hsInAll (hStepsSub u (List.mem_cons_of_mem _ hu))
                ne hFam hFU f.name hO with absent | both
              · exact SlotClear.fresh absent
              obtain ⟨src, dst, name⟩ := both.directed (hOrder.1 _ hu) ne
              have batch := ProviderOrigin.strings hOrigin1 (by rw [hStepEq]; exact src)
              obtain ⟨actual, closed⟩ := batch f hf name
              refine SlotClear.reuse dst ⟨name, ?_, actual, ?_⟩
              · rw [Array.toList_append]; exact List.mem_append_right _ hf
              · intro hi g hg; rw [Array.toList_append]
                exact List.mem_append_right _ (closed hi g hg)
            · apply SlotClear.fresh
              apply Bool.eq_false_iff.mpr
              intro hB
              have hZ := (famU.helperDisjoint _ hB).1
              rw [hU.family] at hZ
              cases hZ
          obtain ⟨pmOut, addedTl, hStepsTl, hFnsO, hRtO, hImpO, hMemO, hGO, hInO, hCDO, hCDeO, hDSO,
              hExpNdO, hExpSubO, hExpOrO, hAddTlNd, hAddTlDisj, hAddTlSpec, hAddTlCov, hAddTlVal⟩ :=
            ih (fun u hu => hStepsSub u (List.mem_cons_of_mem _ hu)) hStepsNd.2 hOrder.2 hRanks.2
              (fun h => hFloatDone (List.mem_cons_of_mem _ h))
              pm1 extLookup1 (preHelpers0 ++ added1) remExtImps1
              (fun u hu => (hBefore0 s List.mem_cons_self).forward (hRanks.1 u hu)
                fam.ownsDecl fam.helperNameOf (fun t ht r hr d he ho => by
                  exact ((suite.declClean s fam hsInAll hFam d ho).2.2.2.2.2.2.2.2.2
                    t (SiteTable.stages_sub ht) r hr he).1.trans hStepEq))
              (fun h imp hi => by
                simp only [remExtImps1, Array.toList_filter, List.mem_filter] at hi
                exact hMod0 (List.mem_cons_of_mem _ h) imp hi.1)
              (by rw [hFns1, Array.append_assoc]) hPreNR1 hPreCF1 (hRt1.trans hRt0) (hRt1.symm ▸ hImp1) hMem1
              (hExtValid0.filter_subset _)
              (fun imp himp d hD => by
                simp only [remExtImps1, Array.toList_filter, List.mem_filter, hD] at himp
                obtain ⟨hInD, hL0, hRest⟩ := hRem0Spec imp himp.1 d hD
                have hNotO : fam.ownsDecl d = false := Bool.not_eq_true _ |>.mp (by simpa using himp.2)
                exact ⟨hInD, by simp [extLookup1, hNotO, hL0], hRest⟩)
              (fun d hd u hu famU hFU hOU => by
                have hNe : u ≠ s := fun hEq => hStepsNd.1 (hEq ▸ hu)
                have hNotO : fam.ownsDecl d = false :=
                  suite.disjDecls u s famU fam (hStepsSub u (List.mem_cons_of_mem _ hu)) hsInAll hNe hFU hFam d hOU
                obtain ⟨hL0, imp, himp, hD⟩ := hExtDecls0 d hd u (List.mem_cons_of_mem _ hu) famU hFU hOU
                refine ⟨by simp [extLookup1, hNotO, hL0], imp, ?_, hD⟩
                simp only [remExtImps1, Array.toList_filter, List.mem_filter, hD, hNotO]; exact ⟨himp, rfl⟩)
              (fun u hu famU hFU f hf => by
                have old (g : Function) (hg : g ∈ pm0.functions.toList) :=
                  SlotClear.mono (hNoHelpFn0 u (List.mem_cons_of_mem _ hu) famU hFU g hg)
                    (fun h => h.append added1)
                rw [hFns1] at hf
                simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hf
                rcases hf with ((hSk | rfl) | hPre) | hAdd
                · exact old f (by rw [hFns0]; simp only [Array.toList_append, List.mem_append]
                                  exact Or.inl (Or.inl hSk))
                · apply SlotClear.fresh
                  simp only [plan2ExtProbe]
                  cases hB : famU.ownsHelper rlRewriteProbeName with
                  | false => rfl
                  | true => exact absurd rfl (famU.helperDisjoint _ hB).2.1
                · exact old f (by rw [hFns0]; simp only [Array.toList_append, List.mem_append]
                                  exact Or.inr hPre)
                · exact clearAdded u hu famU hFU f hAdd)
              (fun u hu famU hFU e he => by
                rcases hExpOr1 e he with hOld | hNew
                · apply SlotClear.mono (hNoHelpExp0 u (List.mem_cons_of_mem _ hu) famU hFU e hOld)
                  rintro ⟨f, hf, he⟩
                  exact ⟨f, by rw [Array.toList_append]; exact List.mem_append_left _ hf, he⟩
                · rw [Array.toList_map] at hNew
                  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hNew
                  exact SlotClear.mono (clearAdded u hu famU hFU f hf) (fun h => ⟨f, h.member, rfl⟩))
              (hHasIn1 _ hHasAlloc0) (hHasIn1 _ hHasRec0) (hHasIn1 _ hHasOom0)
              (hHasIn1 _ hHasInc0) (hHasIn1 _ hHasDec0)
              (fun nm hnm => hHasIn1 _ (hHasRnum0 nm hnm))
              (fun nm hnm => hHasIn1 _ (hHasRbn0 nm hnm)) hUnbox1
              (fun d nm hL => by
                dsimp only [extLookup1] at hL
                cases hO : fam.ownsDecl d with
                | true =>
                    simp only [hO, ↓reduceIte, Option.some.injEq] at hL; subst hL
                    exact (fam.helperDisjoint _ (fam.helperOfOwned d hO).1).2.2.2.2.2.2.2.2.2.2
                | false => simp only [hO, Bool.false_eq_true, ↓reduceIte] at hL; exact hExtFir0 d nm hL)
              (fun d hd he => hExtDeclsNoU32 d hd (by
                unfold extLookup1 at he
                split at he
                · contradiction
                · exact he))
          -- Combine `added1 ++ addedTl`!
          have hStepS : rlApplyStep false s pm0 = .ok pm1 := hStepEq ▸ hStep1
          have hProbeMatch : (fun d => match tl.findSome? (fun st => match suite.familyFor st with
              | some f => if f.ownsDecl d then some (f.helperNameOf d) else none | none => none) with
              | some nm => some nm | none => extLookup1 d) =
            (fun d => match (s :: tl).findSome? (fun st => match suite.familyFor st with
              | some f => if f.ownsDecl d then some (f.helperNameOf d) else none | none => none) with
              | some nm => some nm | none => extLookup0 d) := by
            funext d; simp only [List.findSome?_cons, hFam, extLookup1]
            cases hO : fam.ownsDecl d with
            | false => simp
            | true =>
                have hNoneTl : tl.findSome? (fun st => match suite.familyFor st with
                    | some f => if f.ownsDecl d then some (f.helperNameOf d) else none | none => none) = none := by
                  rw [List.findSome?_eq_none_iff]; intro u hu
                  cases hFU : suite.familyFor u with
                  | none => rfl
                  | some fU =>
                      have hNe : s ≠ u := fun hEq => hStepsNd.1 (hEq ▸ hu)
                      have hF := suite.disjDecls s u fam fU hsInAll (hStepsSub u (List.mem_cons_of_mem _ hu)) hNe hFam hFU d hO
                      simp [hF]
                simp [hNoneTl]
          have hFiltMatch : remExtImps1.filter (fun imp => match imp.declaration? with
                | some d => !(tl.any fun st => match suite.familyFor st with | some f => f.ownsDecl d | none => false)
                | none => true) =
              remExtImps0.filter (fun imp => match imp.declaration? with
                | some d => !((s :: tl).any fun st => match suite.familyFor st with | some f => f.ownsDecl d | none => false)
                | none => true) := by
            dsimp only [remExtImps1]; apply Array.ext'
            simp only [Array.toList_filter, List.filter_filter]
            congr 1; funext imp
            cases imp.declaration? with
            | none => rfl
            | some d => simp [List.any_cons, hFam, Bool.not_or, Bool.and_comm]
          refine ⟨pmOut, added1 ++ addedTl, ?_, ?_, hRtO.trans hRt1, ?_,
            hMemO, hGO.trans hG1, hInO.trans hIn1, hCDO.trans hCD1, hCDeO.trans hCDe1, hDSO.trans hDS1,
            fun hNd => hExpNdO (hExpNd1 hNd),
            fun e he => hExpSubO e (hExpSub1 e he),
            fun e he => by
              rcases hExpOrO e he with h1 | hTl
              · rcases hExpOr1 e h1 with h0 | hA1
                · exact Or.inl h0
                · exact Or.inr (by rw [Array.map_append, Array.toList_append, List.mem_append]; exact Or.inl hA1)
              · exact Or.inr (by rw [Array.map_append, Array.toList_append, List.mem_append]; exact Or.inr hTl),
            ?_, ?_, ?_, ?_, ?_⟩
          · simp only [rlApplySteps, hStepS, Bind.bind, Except.bind]; exact hStepsTl
          · rw [hFnsO, hProbeMatch]; simp only [Array.append_assoc]
          · rw [hImpO, hRt1, hFiltMatch]
          · rw [Array.map_append, Array.toList_append, List.nodup_append]
            refine ⟨hAdd1Nd, hAddTlNd, fun x hx y hy hEq => ?_⟩
            rw [Array.toList_map] at hx hy
            obtain ⟨f1, hf1, rfl⟩ := List.mem_map.mp hx
            obtain ⟨f2, hf2, rfl⟩ := List.mem_map.mp hy
            exact hAddTlDisj f2 hf2 f1 (by rw [hFns1]; simp only [Array.toList_append, List.mem_append]; exact Or.inr hf1) hEq.symm
          · intro f hf g hg hEq
            rw [Array.toList_append, List.mem_append] at hf
            rcases hf with h1 | hTl
            · exact hAdd1Disj f h1 g hg hEq
            · apply hAddTlDisj f hTl g _ hEq
              rw [hFns0] at hg; rw [hFns1]
              simp only [Array.toList_append, List.mem_append, List.mem_singleton] at hg ⊢
              rcases hg with (hSk | rfl) | hPre
              · exact Or.inl (Or.inl (Or.inl hSk))
              · exfalso
                have hP := hAddTlDisj f hTl (plan2ExtProbe opsAll extDecls rtLookup extLookup1)
                  (by rw [hFns1]; simp only [Array.toList_append, List.mem_append, List.mem_singleton]; exact Or.inl (Or.inl (Or.inr rfl)))
                exact hP hEq
              · exact Or.inl (Or.inr hPre)
          · intro f hf
            rw [Array.toList_append, List.mem_append] at hf
            rcases hf with h1 | hTl
            · obtain ⟨hK, hNR, hNG, hCF⟩ := hAdd1Spec f h1
              have hBounds : BoundsOrigin f := by
                intro b hb he
                rcases hK with hO | hU
                · exact ProviderOrigin.array hOrigin1 ((fam.helperDisjoint f.name hO).2.2.2.2.2.2.2.2.1 b hb he) f h1
                · exact boundsOrigin_of_core f (by rw [hU.family]; decide) b hb he
              refine ⟨?_, hNR, hNG, hCF, hBounds⟩
              rcases hK with hO | hU
              · exact Or.inl ⟨s, List.mem_cons_self, fam, hFam, hO⟩
              · exact Or.inr hU
            · obtain ⟨hK, hNR, hNG, hCF⟩ := hAddTlSpec f hTl
              refine ⟨?_, hNR, hNG, hCF⟩
              rcases hK with ⟨u, hu, fU, hFU, hOU⟩ | hU
              · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, fU, hFU, hOU⟩
              · exact Or.inr hU
          · intro imp himp d hD hOwn
            simp only [List.any_cons, hFam, Bool.or_eq_true] at hOwn
            rcases hOwn with hO1 | hOTl
            · obtain ⟨f, hf, hNm, hSig⟩ := hAdd1Cov imp himp d hD hO1
              refine ⟨fam.helperNameOf d, by simp [hFam, hO1], f,
                by rw [Array.toList_append, List.mem_append]; exact Or.inl hf, hNm, hSig⟩
            · have hNot1 : fam.ownsDecl d = false := by
                rw [List.any_eq_true] at hOTl
                obtain ⟨u, hu, hU⟩ := hOTl
                cases hFU : suite.familyFor u with
                | none => rw [hFU] at hU; cases hU
                | some fU =>
                    rw [hFU] at hU
                    have hNe : u ≠ s := fun hEq => hStepsNd.1 (hEq ▸ hu)
                    exact suite.disjDecls u s fU fam (hStepsSub u (List.mem_cons_of_mem _ hu)) hsInAll hNe hFU hFam d hU
              have himp1 : imp ∈ remExtImps1.toList := by
                simp only [remExtImps1, Array.toList_filter, List.mem_filter, hD, hNot1]; exact ⟨himp, rfl⟩
              obtain ⟨nm, hH, f, hf, hNm, hSig⟩ := hAddTlCov imp himp1 d hD hOTl
              refine ⟨nm, by simp [hFam, hNot1, hH], f,
                by rw [Array.toList_append, List.mem_append]; exact Or.inr hf, hNm, hSig⟩
          · intro mFinal hCore hIdxF hPreIn hAddIn f hf
            rw [Array.toList_append, List.mem_append] at hf
            rcases hf with h1 | hTl
            · exact hAdd1Val mFinal hCore hIdxF hPreIn
                (fun g hg => hAddIn g (by rw [Array.toList_append, List.mem_append]; exact Or.inl hg)) f h1
            · exact hAddTlVal mFinal hCore hIdxF
                (fun g hg => by
                  rw [Array.toList_append, List.mem_append] at hg
                  rcases hg with hP | hA1
                  · exact hPreIn g hP
                  · exact hAddIn g (by rw [Array.toList_append, List.mem_append]; exact Or.inl hA1))
                (fun g hg => hAddIn g (by rw [Array.toList_append, List.mem_append]; exact Or.inr hg)) f hTl

/-! ## Section 3: Call-Map Validation/Cache Preservation and `plan2_ok_of_ext_suite` -/

theorem collectLabels_map_callMap (declMap : Name → Name) (rtMap : RuntimeOp → Option Name) :
    ∀ xs : List Instruction, collectLabels (xs.map (Instruction.mapCalls declMap rtMap)) = collectLabels xs := by
  intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons hd tl =>
          rw [List.map_cons, collectLabels_cons, collectLabels_cons, ih (sizeOf tl) (by simp +arith) tl rfl]; congr 1
          cases hd with
          | call t => cases t with | declaration _ => simp [Instruction.mapCalls, collectLabelsInstruction] | runtime op => cases hR : rtMap op <;> simp [Instruction.mapCalls, hR, collectLabelsInstruction]
          | block l b => simp only [Instruction.mapCalls, collectLabelsInstruction]; rw [ih (sizeOf b) (by simp +arith) b rfl]
          | loop l b => simp only [Instruction.mapCalls, collectLabelsInstruction]; rw [ih (sizeOf b) (by simp +arith) b rfl]
          | ifElse t e =>
              simp only [Instruction.mapCalls, collectLabelsInstruction]
              rw [ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]
          | _ => simp [Instruction.mapCalls]

theorem checkInstructions_callMap
    (declMap : Name → Name) (rtMap : RuntimeOp → Option Name)
    (ctx1 ctx2 : CheckContext)
    (hName : ctx1.function.name = ctx2.function.name)
    (hRes : ctx1.function.results = ctx2.function.results)
    (hLocs : ∀ v, ctx1.localKind? v = ctx2.localKind? v)
    (hLab : ctx1.labels = ctx2.labels)
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind), ctx1.globalKinds[idx]? = some k → ctx2.globalKinds[idx]? = some k)
    (hDecl : ∀ c s, ctx1.callSignature? (.declaration c) = some s →
      ctx2.callSignature? (.declaration (declMap c)) = some s)
    (xs : List Instruction)
    (hRtKeep : ∀ op s, (∃ i ∈ xs, HasRuntimeOpInstr op i) → rtMap op = none →
      ctx1.callSignature? (.runtime op) = some s → ctx2.callSignature? (.runtime op) = some s)
    (hRtMap : ∀ op nm s, (∃ i ∈ xs, HasRuntimeOpInstr op i) → rtMap op = some nm →
      ctx1.callSignature? (.runtime op) = some s → ctx2.callSignature? (.declaration nm) = some s)
    (st : Option OperandStack) (fl : Flow)
    (hCk : checkInstructions ctx1 st xs = .ok fl) :
    checkInstructions ctx2 st (xs.map (Instruction.mapCalls declMap rtMap)) = .ok fl := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs ctx1 ctx2 st fl with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => exact hCk
      | cons i rest =>
          rw [List.map_cons, checkInstructions_cons]
          rw [checkInstructions_cons] at hCk
          cases h1 : checkInstruction ctx1 st i with
          | error _ => simp [h1, Bind.bind, Except.bind] at hCk
          | ok f1 =>
              simp only [h1, Bind.bind, Except.bind] at hCk
              cases h2 : checkInstructions ctx1 f1.fallthrough rest with
              | error _ => simp [h2] at hCk
              | ok f2 =>
                  simp only [h2, pure, Except.pure, Except.ok.injEq] at hCk
                  have hOne : checkInstruction ctx2 st (Instruction.mapCalls declMap rtMap i) = .ok f1 := by
                    have hNormEq : ∀ (op : Instruction),
                        checkInstruction ctx2 st (normRemapInstr id op) = checkInstruction ctx2 st op := by
                      intro op
                      have hL := checkInstructions_norm_id ctx2 st [op]
                      simp only [normRemapInstrs, checkInstructions_cons, checkInstructions_nil,
                        Bind.bind, Except.bind, pure, Except.pure] at hL
                      cases hA : checkInstruction ctx2 st (normRemapInstr id op) with
                      | error e =>
                          rw [hA] at hL
                          cases hB : checkInstruction ctx2 st op with
                          | error _ => rw [hB] at hL; exact hL
                          | ok _ => rw [hB] at hL; cases hL
                      | ok fa =>
                          rw [hA] at hL
                          cases hB : checkInstruction ctx2 st op with
                          | error _ => rw [hB] at hL; cases hL
                          | ok fb =>
                              rw [hB] at hL; simp only [List.append_nil, Except.ok.injEq] at hL
                              cases fa; cases fb; simp only [Flow.mk.injEq] at hL; simp [hL]
                    cases i with
                    | call t =>
                        cases t with
                        | declaration c =>
                            simp only [Instruction.mapCalls, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                            cases hS : ctx1.callSignature? (.declaration c) with
                            | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
                            | some sig => rw [hS] at h1; rw [hDecl c sig hS]; simpa [hName] using h1
                        | runtime op =>
                            simp only [Instruction.mapCalls]
                            have hIn : ∃ j ∈ Instruction.call (.runtime op) :: rest, HasRuntimeOpInstr op j :=
                              ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                            cases hL : rtMap op with
                            | none =>
                                simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                                cases hS : ctx1.callSignature? (.runtime op) with
                                | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
                                | some sig => rw [hS] at h1; rw [hRtKeep op sig hIn hL hS]; simpa [hName] using h1
                            | some nm =>
                                simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                                cases hS : ctx1.callSignature? (.runtime op) with
                                | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
                                | some sig => rw [hS] at h1; rw [hRtMap op nm sig hIn hL hS]; simpa [hName] using h1
                    | block l b =>
                        simp only [Instruction.mapCalls, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hB : checkInstructions { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels } st b with
                        | error _ => rw [hB] at h1; cases h1
                        | ok bf =>
                            rw [hB] at h1
                            have hB2 := ih (sizeOf b) (by simp +arith)
                              { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels }
                              { ctx2 with labels := { fvarId := l, stack? := st } :: ctx2.labels }
                              hName hRes hLocs (by simp [hLab]) hMem hGlobs hDecl b
                              (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              st bf hB rfl
                            rw [hB2]; simpa [hName] using h1
                    | loop l b =>
                        simp only [Instruction.mapCalls, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hB : checkInstructions { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels } st b with
                        | error _ => rw [hB] at h1; cases h1
                        | ok bf =>
                            rw [hB] at h1
                            have hB2 := ih (sizeOf b) (by simp +arith)
                              { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels }
                              { ctx2 with labels := { fvarId := l, stack? := st } :: ctx2.labels }
                              hName hRes hLocs (by simp [hLab]) hMem hGlobs hDecl b
                              (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              st bf hB rfl
                            rw [hB2]; simpa [hName] using h1
                    | ifElse t e =>
                        simp only [Instruction.mapCalls, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hP : st.mapM (fun s => popKinds ctx1.function.name s [.uint32]) with
                        | error _ => rw [hP] at h1; cases h1
                        | ok bIn =>
                            rw [hP] at h1; dsimp only at h1
                            have hP2 : st.mapM (fun s => popKinds ctx2.function.name s [.uint32]) = .ok bIn := by
                              rw [← hName]; exact hP
                            rw [hP2]; dsimp only
                            cases ht : checkInstructions ctx1 bIn t with
                            | error _ => rw [ht] at h1; cases h1
                            | ok tf =>
                                rw [ht] at h1; dsimp only at h1
                                rw [ih (sizeOf t) (by simp +arith) ctx1 ctx2 hName hRes hLocs hLab hMem hGlobs hDecl t
                                  (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩)
                                  (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩)
                                  bIn tf ht rfl]
                                dsimp only
                                cases he : checkInstructions ctx1 bIn e with
                                | error _ => rw [he] at h1; cases h1
                                | ok ef =>
                                    rw [he] at h1; dsimp only at h1
                                    rw [ih (sizeOf e) (by simp +arith) ctx1 ctx2 hName hRes hLocs hLab hMem hGlobs hDecl e
                                      (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩)
                                      (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩)
                                      bIn ef he rfl]
                                    simpa [hName] using h1
                    | i32Const _ _ | i64Const _ _ | br _ | ret | i32Eq =>
                        simp only [Instruction.mapCalls, checkInstruction, CheckContext.findLabel?, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        simpa [hName, hRes, hLab] using h1
                    | localGet v | localGetObject v | localSet v =>
                        simp only [Instruction.mapCalls, checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        rw [← hLocs v]; simpa [hName] using h1
                    | globalGet idx _ | globalSet idx _ =>
                        simp only [Instruction.mapCalls, checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        cases hG : ctx1.globalKinds[idx]? with
                        | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at h1
                        | some kg => rw [hG] at h1; rw [hGlobs idx kg hG]; simpa [hName] using h1
                    | memorySize | memoryGrow =>
                        simp only [Instruction.mapCalls, checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        cases hM1 : ctx1.module.memory.isSome with
                        | false => simp [hM1, throw, throwThe, MonadExceptOf.throw] at h1
                        | true => rw [hM1] at h1; rw [hMem hM1]; simpa [hName] using h1
                    | _ =>
                        simp only [Instruction.mapCalls]
                        rw [← hNormEq]
                        exact checkInstruction_normRemap_num id hMem h1
                          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                          (fun _ h => by cases h) (fun _ h => by cases h)
                          (fun _ h => by cases h) (fun _ _ h => by cases h)
                          (fun _ _ h => by cases h) (fun _ h => by cases h)
                          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                          (fun _ _ h => by cases h) (fun _ h => by cases h)
                          (fun h => by cases h) (fun h => by cases h)
                          (fun h => by cases h) (fun h => by cases h)
                  rw [hOne]; dsimp only [Bind.bind, Except.bind]
                  rw [ih (sizeOf rest) (by simp +arith) ctx1 ctx2 hName hRes hLocs hLab hMem hGlobs hDecl rest
                    (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
                    (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
                    f1.fallthrough f2 h2 rfl]
                  simp [hCk, pure, Except.pure]

theorem validateFunction_callMap
    (declMap : Name → Name) (rtMap : RuntimeOp → Option Name)
    (res1 res2 : Fir.Wasm.Module) (fn : Function)
    (hMem : res1.memory.isSome = true → res2.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind), res1.globalKinds[idx]? = some k → res2.globalKinds[idx]? = some k)
    (hDecl : ∀ c s, res1.checkIndex.callSignature? (.declaration c) = some s →
      res2.checkIndex.callSignature? (.declaration (declMap c)) = some s)
    (hRtKeep : ∀ op s, (∃ i ∈ fn.body, HasRuntimeOpInstr op i) → rtMap op = none →
      res1.checkIndex.callSignature? (.runtime op) = some s →
      res2.checkIndex.callSignature? (.runtime op) = some s)
    (hRtMap : ∀ op nm s, (∃ i ∈ fn.body, HasRuntimeOpInstr op i) → rtMap op = some nm →
      res1.checkIndex.callSignature? (.runtime op) = some s →
      res2.checkIndex.callSignature? (.declaration nm) = some s)
    (hVal : validateFunctionWithIndex res1.checkIndex res1 fn = .ok ()) :
    validateFunctionWithIndex res2.checkIndex res2
      { fn with body := fn.body.map (Instruction.mapCalls declMap rtMap) } = .ok () := by
  unfold validateFunctionWithIndex at hVal ⊢
  simp only [Bind.bind, Except.bind] at hVal ⊢
  cases hLD : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
  | some _ => rw [hLD] at hVal; simp [throw, throwThe, MonadExceptOf.throw] at hVal
  | none =>
      rw [hLD] at hVal; dsimp only at hVal ⊢
      rw [collectLabels_map_callMap declMap rtMap fn.body]
      cases hLab : firstDuplicateIndexed? (collectLabels fn.body).toArray with
      | some _ => simp [hLab, throw, throwThe, MonadExceptOf.throw] at hVal
      | none =>
          rw [hLab] at hVal; dsimp only at hVal ⊢
          cases hCk : checkInstructions (validationContext res1.checkIndex res1 fn) (some []) fn.body with
          | error _ => simp [hCk] at hVal
          | ok fl =>
              rw [hCk] at hVal
              have hCk2 := checkInstructions_callMap declMap rtMap
                (validationContext res1.checkIndex res1 fn)
                (validationContext res2.checkIndex res2 { fn with body := fn.body.map (Instruction.mapCalls declMap rtMap) })
                rfl rfl (fun _ => rfl) rfl hMem
                (fun idx k hg => by simpa [validationContext, CheckContext.globalKinds, Module.checkIndex] using hGlobs idx k hg)
                (fun c s hc => by simpa [validationContext, CheckContext.callSignature?] using hDecl c s hc)
                fn.body
                (fun op s hIn hN hc => by simpa [validationContext, CheckContext.callSignature?] using hRtKeep op s hIn hN hc)
                (fun op nm s hIn hS hc => by simpa [validationContext, CheckContext.callSignature?] using hRtMap op nm s hIn hS hc)
                (some []) fl hCk
              rw [hCk2]; exact hVal

theorem mem_foldl_instructionCalls_of_callMap
    (declMap : Name → Name) (rtMap : RuntimeOp → Option Name)
    (xs : List Instruction) (c : Name) (hFixed : declMap c = c) :
    ∀ acc1 acc2, (c ∈ acc1 → c ∈ acc2) →
    c ∈ xs.foldl instructionCalls acc1 →
    c ∈ (xs.map (Instruction.mapCalls declMap rtMap)).foldl instructionCalls acc2 := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro acc1 acc2 hSub hIn
      cases xs with
      | nil => exact hSub hIn
      | cons hd tl =>
          rw [List.foldl_cons] at hIn; rw [List.map_cons, List.foldl_cons]
          apply ih (sizeOf tl) (by simp +arith) tl rfl _ _ _ hIn
          intro hInHd
          cases hd with
          | call t =>
              cases t with
              | declaration d =>
                  simp only [Instruction.mapCalls, instructionCalls, List.mem_cons] at hInHd ⊢
                  rcases hInHd with rfl | hA
                  · exact Or.inl hFixed.symm
                  · exact Or.inr (hSub hA)
              | runtime op =>
                  simp only [instructionCalls] at hInHd
                  simp only [Instruction.mapCalls]
                  cases rtMap op with
                  | none => simp only [instructionCalls]; exact hSub hInHd
                  | some nm => simp only [instructionCalls]; exact List.mem_cons_of_mem _ (hSub hInHd)
          | block _ b | loop _ b =>
              simp only [Instruction.mapCalls, instructionCalls] at hInHd ⊢
              exact ih (sizeOf b) (by simp +arith) b rfl acc1 acc2 hSub hInHd
          | ifElse t e =>
              simp only [Instruction.mapCalls, instructionCalls] at hInHd ⊢
              exact ih (sizeOf e) (by simp +arith) e rfl _ _
                (fun hT => ih (sizeOf t) (by simp +arith) t rfl acc1 acc2 hSub hT) hInHd
          | _ => simp only [Instruction.mapCalls, instructionCalls] at hInHd ⊢; exact hSub hInHd

theorem cacheGlobalBacked_map_callMap
    (declMap : Name → Name) (rtMap : RuntimeOp → Option Name)
    (m1 m2 : Fir.Wasm.Module) (fnName : Name) (calls1 calls2 : List Name) (xs : List Instruction)
    (hInits : m2.initializers = m1.initializers)
    (hCalls : ∀ c, c ∈ m1.initializers.toList → c ∈ calls1 → c ∈ calls2)
    (hB : CacheGlobalIndicesBackedInInstrs m1 fnName calls1 xs) :
    CacheGlobalIndicesBackedInInstrs m2 fnName calls2 (xs.map (Instruction.mapCalls declMap rtMap)) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => simp [CacheGlobalIndicesBackedInInstrs]
      | cons hd tl =>
          rw [List.map_cons]
          unfold CacheGlobalIndicesBackedInInstrs at hB ⊢
          refine ⟨?_, ih (sizeOf tl) (by simp +arith) tl hB.2 rfl⟩
          cases hd with
          | globalGet g k =>
              simp only [Instruction.mapCalls] at hB ⊢
              intro hg
              have hCGC : m2.cacheGlobalCount = m1.cacheGlobalCount := by simp [Module.cacheGlobalCount, hInits]
              obtain ⟨nm, hAt, hOr⟩ := hB.1 (hCGC ▸ hg)
              have hNmIn : nm ∈ m1.initializers.toList := by
                have hLt : g / 2 < m1.initializers.size := by
                  by_cases hL : g / 2 < m1.initializers.size; · exact hL
                  · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hL)] at hAt
                have hEq : m1.initializers[g / 2]'hLt = nm := by simpa [Array.getElem?_eq_getElem hLt] using hAt
                rw [← hEq]; exact Array.getElem_mem_toList hLt
              exact ⟨nm, hInits ▸ hAt, hOr.imp id (hCalls nm hNmIn)⟩
          | globalSet g k =>
              simp only [Instruction.mapCalls] at hB ⊢
              intro hg
              have hCGC : m2.cacheGlobalCount = m1.cacheGlobalCount := by simp [Module.cacheGlobalCount, hInits]
              obtain ⟨nm, hAt, hOr⟩ := hB.1 (hCGC ▸ hg)
              have hNmIn : nm ∈ m1.initializers.toList := by
                have hLt : g / 2 < m1.initializers.size := by
                  by_cases hL : g / 2 < m1.initializers.size; · exact hL
                  · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hL)] at hAt
                have hEq : m1.initializers[g / 2]'hLt = nm := by simpa [Array.getElem?_eq_getElem hLt] using hAt
                rw [← hEq]; exact Array.getElem_mem_toList hLt
              exact ⟨nm, hInits ▸ hAt, hOr.imp id (hCalls nm hNmIn)⟩
          | call t => cases t with | declaration _ => simp [Instruction.mapCalls] | runtime op => cases hR : rtMap op <;> simp [Instruction.mapCalls, hR]
          | block _ b => simp only [Instruction.mapCalls] at hB ⊢; exact ih (sizeOf b) (by simp +arith) b hB.1 rfl
          | loop _ b => simp only [Instruction.mapCalls] at hB ⊢; exact ih (sizeOf b) (by simp +arith) b hB.1 rfl
          | ifElse t e => simp only [Instruction.mapCalls] at hB ⊢; exact ⟨ih (sizeOf t) (by simp +arith) t hB.1.1 rfl, ih (sizeOf e) (by simp +arith) e hB.1.2 rfl⟩
          | _ => simp [Instruction.mapCalls]

theorem noRuntimeOp_mapCalls_decl_rt
    (declMap : Name → Name) (rtMap : RuntimeOp → Option Name)
    (xs : List Instruction) :
    (∀ op, (∃ x ∈ xs, HasRuntimeOpInstr op x) → (rtMap op).isSome = true) →
    ∀ y ∈ xs.map (Instruction.mapCalls declMap rtMap), NoRuntimeOpInstr y := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hCov y hy; cases xs with
      | nil => cases hy
      | cons hd tl =>
          rw [List.map_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · cases hd with
            | call t =>
                cases t with
                | declaration _ => simp [Instruction.mapCalls, NoRuntimeOpInstr]
                | runtime op =>
                    have hS := hCov op ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                    cases hL : rtMap op with
                    | none => rw [hL] at hS; cases hS
                    | some _ => simp [Instruction.mapCalls, hL, NoRuntimeOpInstr]
            | block lbl b =>
                simp only [Instruction.mapCalls, NoRuntimeOpInstr]
                exact ih (sizeOf b) (by simp +arith) b rfl
                  (fun op ⟨x, hx, hX⟩ => hCov op ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩)
            | loop lbl b =>
                simp only [Instruction.mapCalls, NoRuntimeOpInstr]
                exact ih (sizeOf b) (by simp +arith) b rfl
                  (fun op ⟨x, hx, hX⟩ => hCov op ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩)
            | ifElse t e =>
                simp only [Instruction.mapCalls, NoRuntimeOpInstr]
                exact ⟨ih (sizeOf t) (by simp +arith) t rfl
                    (fun op ⟨x, hx, hX⟩ => hCov op ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨x, hx, hX⟩⟩),
                  ih (sizeOf e) (by simp +arith) e rfl
                    (fun op ⟨x, hx, hX⟩ => hCov op ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨x, hx, hX⟩⟩)⟩
            | _ => simp [Instruction.mapCalls, NoRuntimeOpInstr]
          · exact ih (sizeOf tl) (by simp +arith) tl rfl
              (fun op ⟨x, hx, hX⟩ => hCov op ⟨x, List.mem_cons_of_mem _ hx, hX⟩) y hy

end Fir.Compiler.LinkCoverageGeneral

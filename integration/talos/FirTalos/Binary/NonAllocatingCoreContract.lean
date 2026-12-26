import FirTalos.Binary.ReadWriteOpsPlaced
import FirTalos.Binary.OperationHit
import FirTalos.Binary.ReleaseInstalled
import FirTalos.Binary.RuntimeHeadroom
import FirTalos.Binary.RuntimeDecrementBridge

/-!
# Unconditional 3-clause binary contract for all 11 non-allocating core ops

Bridges `ReadWriteOpsPlaced` (linker op-to-code + helper placement for all 11
non-allocating core `RuntimeOp`s) into `RuntimeOperations.CoreOpSpec` and
Astra's `RuntimeHeadroom.binaryMeetsContract_regular_core`, yielding a full
3-clause `MeetsContract binaryModel artifact src tgt` with ZERO `Layout`,
ZERO `CoreOpSpec`, and ZERO `ResidentOperations` hypotheses.

Structure:
1. **Recycled `.delete` under ordered linker steps (`link_code_ordered`):**
   Extends `OperationCode.link_code` with `Named m ResidentAllocator.recycleName`
   when `.allocator` precedes `.releases` (as in `compileBinaryArtifact`), so
   `.delete` resolves unconditionally to `deleteWrapper ordinal true` (`recycle = true`),
   matching `CoreOpSpec.delete` without touching `OperationCode.lean` or
   `ReadWriteOpsPlaced.lean`. `KnownRecycled.or` composes directly with future
   allocating-op placement (`AllocOpsPlaced`).
2. **`.getTag` inline scratch-local bounds (`getTag_inline_of_hit`):**
   Maps `getTagInlineCode` through `LinkerGetTag.getTagCallSiteBody_adapted` to
   `CoreOpSpec.getTagInline`, deriving `z.own ≤ objIdx < z.own + z.extra` and
   `z.own ≤ resIdx < z.own + z.extra` from `Placed.locals` and
   `NoReservedGetTagLocals`. Also proves `reserveLocals_getTag_disjoint` showing
   `ResidentCallSite.reserveLocals` enforces disjointness on every function
   actually calling `.getTag`.
3. **Reusable 11-op `CoreOpSpec` bridge (`coreOpSpec_of_nonAllocating_hit`):**
   Dispatches all 11 non-allocating core ops (`.getTag` inline, `.isShared`,
   `.objectProj`, `.scalarProj` runtime & float, `.unbox` all 7 kinds,
   `.objectSet`, `.scalarSet`, `.setTag`, `.inc`, `.delete`, `.dec 1`) onto
   `RuntimeOperations.CoreOpSpec`, designed to combine in a few lines with
   allocating ops via `Resolved.pick`.
4. **End-to-end 3-clause `MeetsContract` theorems:**
   - `binaryMeetsContract_regular_nonAllocating`
   - `binaryMeetsContract_regular_nonAllocating_noCheckedDec`
   - `binaryMeetsContract_regular_nonAllocating_noGetTag`
-/

set_option autoImplicit false

open private operation from Fir.Wasm.Emit.BinaryNames in
private abbrev bnOperation := operation
open private rewrite from Fir.Wasm.Emit.BinaryNames in
private abbrev bnRewrite := rewrite
open private instructions from Fir.Wasm.Emit.BinaryNames in
private theorem noCheckedDec_bnInstructions (ren : Lean.Name → Lean.Name) :
    ∀ p : List Fir.Wasm.Instruction, FirTalos.Linker.NoCheckedDec p →
      FirTalos.Linker.NoCheckedDec (instructions ren p)
  | [], _ => by rw [instructions, FirTalos.Linker.NoCheckedDec.eq_def]; trivial
  | i :: is, h => by
    rw [FirTalos.Linker.NoCheckedDec.eq_def] at h
    cases i with
    | call t =>
      cases t with
      | declaration n =>
        rw [instructions, FirTalos.Linker.NoCheckedDec.eq_def]
        exact ⟨by rw [FirTalos.Linker.NoCheckedDecInst.eq_def]; trivial,
          noCheckedDec_bnInstructions ren is h.2⟩
      | runtime op =>
        rw [instructions, FirTalos.Linker.NoCheckedDec.eq_def]
        refine ⟨?_, noCheckedDec_bnInstructions ren is h.2⟩
        cases op with
        | dec a c k =>
          cases c
          · rw [FirTalos.Linker.NoCheckedDecInst.eq_def]; trivial
          · exact h.1
        | cacheSet _ _ | partialApply _ _ _ _ _ | closureMatches _ _ _ | closureProj _ _ _ _ _ =>
          rw [FirTalos.Linker.NoCheckedDecInst.eq_def]; trivial
        | _ => exact h.1
    | block l b =>
      simp only [instructions, FirTalos.Linker.NoCheckedDec, FirTalos.Linker.NoCheckedDecInst] at h ⊢
      exact ⟨noCheckedDec_bnInstructions ren b h.1, noCheckedDec_bnInstructions ren is h.2⟩
    | loop l b =>
      simp only [instructions, FirTalos.Linker.NoCheckedDec, FirTalos.Linker.NoCheckedDecInst] at h ⊢
      exact ⟨noCheckedDec_bnInstructions ren b h.1, noCheckedDec_bnInstructions ren is h.2⟩
    | ifElse a b =>
      simp only [instructions, FirTalos.Linker.NoCheckedDec, FirTalos.Linker.NoCheckedDecInst] at h ⊢
      exact ⟨⟨noCheckedDec_bnInstructions ren a h.1.1, noCheckedDec_bnInstructions ren b h.1.2⟩,
             noCheckedDec_bnInstructions ren is h.2⟩
    | _ =>
      simp only [instructions, FirTalos.Linker.NoCheckedDec] at h ⊢
      exact ⟨h.1, noCheckedDec_bnInstructions ren is h.2⟩
termination_by p => sizeOf p

namespace FirTalos.Binary.NonAllocatingCoreContract

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm (CallTarget Function Instruction RuntimeOp AbiKind validateModule)
open Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentRuntime (getTagName getTagFunction isSharedName isSharedFunction)
open Fir.Wasm.Emit.ResidentRelease (releaseName releaseHeaderName releaseHeaderFunction
  decrementOnceName decrementOnceFunction internalizeReleases
  specializeCheckedDecrements specializeCheckedDecrementFunction)
open Fir.Wasm.Emit.ResidentAllocator (recycleName recycleFunction setFrontierName setFrontierFunction)
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.HelperStays
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code Free Placed Front Falls Layout Rows bind_ok regl reglOne slots
  find_name defined_target planCode PlanResult persistentPlan planTargets probeModule
  steps_keep last_moves shape_moves reserveRange_names reserveRange_keeps
  installBounds_names installBounds_keeps)
open FirTalos.Linking

open private applyStep applySteps applyPersistentPlan applyStepsPlanned helperTailCalls
  isTailCallStep requiresMaterializedBodies RewritePlan rewriteProbeName rewriteProbeLabel
  availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private inlineGetTagObjectLocal inlineGetTagResultLocal getTagCallSiteBody
  getTagCallSiteRewrite rewriteRuntimeInstruction
  objectProjectionFunction scalarProjectionFunction from Fir.Wasm.Emit.ResidentRuntime
open private deleteWrapper decrementWrapper operationFunction rewriteInstruction
  rewriteFunction specializeCheckedDecrementInstructions from Fir.Wasm.Emit.ResidentRelease
open private instructionCalls from Fir.Wasm.Emit.ResidentCallSite
open private rewrite from Fir.Wasm.Emit.BinaryNames

/-! ## 1. Recycled `.delete` under ordered linker steps (`link_code_ordered`) -/

section OrderedRecycled

/-- The code for `.delete` calls `deleteWrapper ordinal true` (with allocator recycling). -/
def DeletesRecycled : Maker := fun op p f =>
  ∃ ordinal, op = .delete ∧
    f = deleteWrapper ordinal true ∧
    p = [.call (.declaration f.name)]

/-- Combined `Maker` for all 9 read/setter/tagSetter/unbox/delete ops with recycled `.delete`. -/
def ReadWriteDelete9RecycledMaker : Maker :=
  GetTags.or (IsShareds.or (ObjectProjs.or (ScalarProjs.or (Unboxes.or
    (ObjectSets.or (ScalarSets.or (SetTags.or DeletesRecycled)))))))

/-- Combined `Maker` for all 11 non-allocating core ops with recycled `.delete`. -/
def NonAllocatingRecycledMaker : Maker :=
  ReadWriteDelete9RecycledMaker.or (Increments.or Decrements)

/-- `Does` for `.releases` when `ResidentAllocator.recycleName` is already present. -/
def DoesRecycled (G : Maker) (op : RuntimeOp) : Prop :=
  ∀ (m out : Fir.Wasm.Module), Named m recycleName →
    applyStep false .releases m = .ok out → ∃ p, Stands G out.functions op p ∧
      ∀ (i : Nat) f, m.functions[i]? = some f → Cells f → ∃ g, out.functions[i]? = some g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l [.call (.runtime op)]) → g.body[j]? = some (.block l p)

theorem Does.toRecycled {G : Maker} {op : RuntimeOp} (d : Does G op .releases) :
    DoesRecycled G op :=
  fun m out _ ok => d m out ok

theorem DoesRecycled.mono {G H : Maker} {op : RuntimeOp}
    (sub : ∀ p f, G op p f → H op p f) (d : DoesRecycled G op) : DoesRecycled H op := by
  intro m out named ok
  obtain ⟨p, stands, blocks⟩ := d m out named ok
  refine ⟨p, ?_, blocks⟩
  rcases stands with same | ⟨f, made, rest⟩
  · exact .inl same
  · exact .inr ⟨f, sub _ _ made, rest⟩

/-- `Known` for all steps other than `.cacheSets` and `.releases`, plus `DoesRecycled` for `.releases`. -/
structure KnownRecycled (G : Maker) (D : RuntimeOp → Prop) : Prop where
  other : ∀ s, s ≠ .cacheSets → s ≠ .releases → Known G D s
  releases : ∀ op, D op → DoesRecycled G op

theorem KnownRecycled.of_known {G : Maker} {D : RuntimeOp → Prop}
    (k : ∀ s, s ≠ .cacheSets → Known G D s) : KnownRecycled G D where
  other s nc _ := k s nc
  releases op hOp := Does.toRecycled (k .releases (by rintro h; cases h) rfl op hOp)

theorem KnownRecycled.or {G H : Maker} {D E : RuntimeOp → Prop}
    (a : KnownRecycled G D) (b : KnownRecycled H E) :
    KnownRecycled (G.or H) (fun op => D op ∨ E op) where
  other s nc nr := (a.other s nc nr).or (b.other s nc nr)
  releases op hOp := by
    rcases hOp with h | h
    · exact (a.releases op h).mono fun _ _ => .inl
    · exact (b.releases op h).mono fun _ _ => .inr

/-- When `Named m recycleName` holds, `internalizeReleases m false` ALWAYS runs with `recycle = true`. -/
private theorem releases_form_of_named {m out : Fir.Wasm.Module}
    (named : Named m recycleName) (ok : internalizeReleases m false = .ok out) :
    ∃ (ops : Array RuntimeOp) (df : Function) (ws : List Function),
      decrementOnceFunction m.closureDescriptors true = .ok df ∧
      ops.toList.zipIdx.mapM (fun x => operationFunction x.2 x.1 true) = .ok ws ∧
      out.functions = (specializeCheckedDecrements m).functions.map
        (rewriteFunction (ops.toList.zipIdx.map fun x => (x.1, releaseName x.2))) ++
        #[releaseHeaderFunction, df] ++ ws.toArray := by
  have there : (specializeCheckedDecrements m).functions.any (·.name == recycleName) = true := by
    obtain ⟨f, mem, name, _⟩ := named
    simp only [specializeCheckedDecrements, Array.any_map, Array.any_eq_true']
    exact ⟨f, mem, by simp [specializeCheckedDecrementFunction, name]⟩
  revert out
  change Post (fun out : Fir.Wasm.Module => _) _
  unfold internalizeReleases
  simp only [Bool.false_eq_true, ite_false, there]
  post
  exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩

/-- Under `Named m recycleName`, `.releases` installs `deleteWrapper k true` (`recycle = true`). -/
theorem delete_recycled_does : DoesRecycled DeletesRecycled .delete := by
  intro m out named ok
  unfold applyStep at ok
  replace ok := FirTalos.Binary.CompiledAbi.transform_ok ok
  obtain ⟨ops, df, ws, _, wrappers, form⟩ := releases_form_of_named named ok
  generalize rs : (ops.toList.zipIdx.map fun x => (x.1, releaseName x.2)) = table at form
  refine ⟨[rewriteInstruction table (.call (.runtime .delete))], ?_, fun i f at_ cells => ?_⟩
  · rw [rewriteInstruction]
    split
    · next op' name found =>
      refine .inr ?_
      have same := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      rw [← rs] at mem
      obtain ⟨⟨op, k⟩, inside, eq⟩ := List.mem_map.mp mem
      cases eq
      cases beq_iff_eq.mp same
      obtain ⟨f, there, made⟩ := list_mapM_image wrappers _ inside
      simp only [operationFunction, pure, Except.pure, Except.ok.injEq] at made
      subst f
      have hCallsIn : Calls (fun n => ∃ g ∈ out.functions, g.name = n)
          (deleteWrapper k true).body := by
        refine (delete_calls k true).imp (fun n hn => ?_) _
        rcases hn with rfl | ⟨_, rfl⟩
        · exact ⟨releaseHeaderFunction, by
            rw [form]; exact Array.mem_append_left _ (Array.mem_append_right _ (by simp)), rfl⟩
        · obtain ⟨g0, hMem0, hName0, _⟩ := named
          refine ⟨rewriteFunction table (specializeCheckedDecrementFunction g0), ?_, hName0⟩
          rw [form]
          refine Array.mem_append_left _ (Array.mem_append_left _ ?_)
          exact Array.mem_map_of_mem (Array.mem_map_of_mem hMem0)
      refine ⟨deleteWrapper k true, ⟨k, rfl, rfl, rfl⟩,
        ⟨⟨deleteWrapper k true, by rw [form]; exact Array.mem_append_right _ (by simpa using there),
          .refl _⟩,
         delete_settled k true, hCallsIn, release_helper k, delete_real k true⟩,
        by rw [Calls, CallsOne, Calls]; exact ⟨rfl, trivial⟩⟩
    · exact .inl rfl
  · refine ⟨rewriteFunction table (specializeCheckedDecrementFunction f), ?_, fun j l block => ?_⟩
    · have here : ((specializeCheckedDecrements m).functions.map (rewriteFunction table))[i]? =
          some (rewriteFunction table (specializeCheckedDecrementFunction f)) := by
        simp [specializeCheckedDecrements, at_]
      obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp here
      rw [form, Array.append_assoc, Array.getElem?_append_left lt]; exact here
    · show (List.map (rewriteInstruction table) (specializeCheckedDecrementInstructions _ f.body))[j]? = _
      rw [specialize_blocks _ _ cells.blocks, List.getElem?_map, List.getElem?_map, block]
      simp only [Option.map_some]
      rw [specializeCheckedDecrementInstructions, specializeCheckedDecrementInstructions]
      · have one : ∀ b, rewriteInstruction table (.block l b) = .block l (b.map (rewriteInstruction table)) := by
          intro b; rw [rewriteInstruction]
        exact congrArg some (one _)
      all_goals simp

theorem deleteRecycled_knownRecycled : KnownRecycled DeletesRecycled IsDelete where
  other s _ nr := by
    intro plain op hOp
    subst hOp
    refine .other plain ?_
    cases s <;> first | rfl | exact absurd rfl nr
  releases op hOp := by
    subst hOp
    exact delete_recycled_does

theorem nonAllocatingRecycled_knownRecycled :
    KnownRecycled NonAllocatingRecycledMaker NonAllocatingOps :=
  ((KnownRecycled.of_known fun s _ => getTag_known s).or
    ((KnownRecycled.of_known fun s _ => isShared_known s).or
      ((KnownRecycled.of_known fun s _ => objectProj_known s).or
        ((KnownRecycled.of_known fun s _ => scalarProj_known s).or
          ((KnownRecycled.of_known fun s _ => unbox_known s).or
            ((KnownRecycled.of_known fun s _ => objectSet_known s).or
              ((KnownRecycled.of_known fun s _ => scalarSet_known s).or
                ((KnownRecycled.of_known fun s _ => setTag_known s).or
                  deleteRecycled_knownRecycled)))))))).or
    ((KnownRecycled.of_known fun s _ => increments_known s).or
      (KnownRecycled.of_known fun s _ => decrements_known s))

theorem nonAllocatingRecycled_free :
    ∀ op p f, NonAllocatingOps op → NonAllocatingRecycledMaker op p f → Free f.name := by
  intro op p f _ hM
  rcases hM with (⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, hFn, _⟩ | ⟨_, _, _, _, hFn, _⟩ |
      ⟨k, _, rfl, _⟩ | ⟨_, _, _, _, hFn, _⟩ | ⟨_, _, _, _, _, hFn, _⟩ |
      ⟨_, _, _, hFn, _⟩ | ⟨ord, _, rfl, _⟩) |
    ⟨_, _, _, _, hFn, _⟩ | ⟨ord, _, _, _, hFn, _⟩
  · exact getTag_free
  · exact isShared_free
  · exact (objectProj_facts hFn).2.1
  · rcases hFn with hSc | ⟨_, hFl⟩
    · exact (scalarProj_facts hSc).2.1
    · exact (floatScalarProj_facts hFl).2.1
  · exact unbox_free k
  · exact (objectSet_facts hFn).2.2.1
  · exact (scalarSet_facts hFn).2.2.1
  · exact (tagSetter_facts hFn).2.2.1
  · exact release_free ord
  · exact increment_free hFn
  · rw [wrapper_name hFn]; exact release_free ord

theorem nonAllocatingRecycled_still {op : RuntimeOp} {p : List Instruction} {f : Function}
    (hM : NonAllocatingRecycledMaker op p f) : Still f.body := by
  rcases hM with (⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, hFn, _⟩ | ⟨_, _, _, _, hFn, _⟩ |
      ⟨k, _, rfl, _⟩ | ⟨_, _, _, _, hFn, _⟩ | ⟨_, _, _, _, _, hFn, _⟩ |
      ⟨_, _, _, hFn, _⟩ | ⟨ord, _, rfl, _⟩) |
    ⟨_, _, _, _, hFn, _⟩ | ⟨_, _, _, _, hFn, _⟩
  · exact getTag_still
  · exact isShared_still
  · exact (objectProj_facts hFn).2.2.2.2.1
  · rcases hFn with hSc | ⟨_, hFl⟩
    · exact (scalarProj_facts hSc).2.2.2.2.1
    · exact (floatScalarProj_facts hFl).2.2.2.2.1
  · exact unbox_still k
  · exact (objectSet_facts hFn).2.2.2.2.2.1
  · exact (scalarSet_facts hFn).2.2.2.2.2.1
  · exact (tagSetter_facts hFn).2.2.2.2.2.1
  · exact delete_still ord true
  · exact increment_still_body hFn
  · exact decrement_still hFn

theorem nonAllocatingRecycled_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ)
    {op : RuntimeOp} (hOp : NonAllocatingOps op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, hM, _⟩
  · rw [same]; simp [Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]
  · rcases hM with (⟨_, _, call⟩ | ⟨_, _, call⟩ | ⟨_, _, _, _, call⟩ | ⟨_, _, _, _, _, call⟩ |
        ⟨_, _, _, call⟩ | ⟨_, _, _, _, _, call⟩ | ⟨_, _, _, _, _, _, call⟩ |
        ⟨_, _, _, _, call⟩ | ⟨_, _, _, call⟩) |
      ⟨_, _, _, _, _, call⟩ | ⟨_, _, _, _, _, call⟩
    · rw [call]; exact getTagInlineCode_falls
    all_goals rw [call]; simp [Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]

/-- Steps have `.allocator` and no `.releases` before `.allocator`. -/
abbrev OrderedNoPreRelease (xs : Array ResidentLinker.Step) : Prop :=
  ∃ pre mid, xs.toList = pre ++ .allocator :: mid ∧ .releases ∉ pre

theorem available_order_noPreRelease (m : Fir.Wasm.Module) :
    OrderedNoPreRelease (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps) := by
  have eq : ResidentLinker.commonSteps.toList =
      [.getTag, .isShared, .getObjTagNatAvailable, .readProjections] ++ .allocator ::
      [.closureProjections, .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets, .scalarBoxesAvailable] := rfl
  have core : ∀ p : ResidentLinker.Step → Bool, p .allocator = true →
      OrderedNoPreRelease (ResidentLinker.commonSteps.filter p ++ ResidentLinker.closedApplicationFamilySteps) := by
    intro p one
    refine ⟨_, _, by rw [Array.toList_append, Array.toList_filter, eq, List.filter_append,
      List.filter_cons_of_pos one, List.append_assoc, List.cons_append], ?_⟩
    intro hMem
    have hIn := (List.mem_filter.mp hMem).1
    simp at hIn
  exact core _ rfl

/-- `steps_stand` when `Named m recycleName` already holds (so `.releases` uses `DoesRecycled`). -/
private theorem steps_stand_recycled {G : Maker} {op : RuntimeOp} :
    ∀ (xs : List ResidentLinker.Step),
      (∀ s ∈ xs, isTailCallStep s = false ∧ (s ≠ .releases → Does G op s)) →
      DoesRecycled G op →
      ∀ (m out : Fir.Wasm.Module), Named m recycleName →
        applySteps false xs m = .ok out → ∀ p, Stands G m.functions op p →
        ∃ q, Stands G out.functions op q ∧
          ∀ (i : Nat) f, m.functions[i]? = some f → Cells f → ∃ g, out.functions[i]? = some g ∧
            ∀ (j : Nat) l, f.body[j]? = some (.block l p) → g.body[j]? = some (.block l q)
  | [], _, _, m, out, _, ok, p, stands => by
    rw [applySteps] at ok; cases ok
    exact ⟨p, stands, fun i f at_ _ => ⟨f, at_, fun _ _ h => h⟩⟩
  | s :: xs, all, dRec, m, out, named, ok, p, stands => by
    rw [applySteps] at ok
    obtain ⟨a, first, ok⟩ := bind_ok ok
    have one := all s (by simp)
    have track := step_track (W := fun _ => False) one.1 (fun _ h => h.elim) m a first
    have hNamedA : Named a recycleName := named.stay (HelperStays.step s m a first)
    have more : ∃ q, Stands G a.functions op q ∧ ∀ (i : Nat) f, m.functions[i]? = some f → Cells f →
        ∃ g, a.functions[i]? = some g ∧ Cells g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l p) → g.body[j]? = some (.block l q) := by
      rcases stands with rfl | ⟨f, made, rooted, calls⟩
      · have hStep : ∃ q, Stands G a.functions op q ∧
            ∀ (i : Nat) f, m.functions[i]? = some f → Cells f → ∃ g, a.functions[i]? = some g ∧
              ∀ (j : Nat) l, f.body[j]? = some (.block l [.call (.runtime op)]) → g.body[j]? = some (.block l q) := by
          by_cases hRel : s = .releases
          · subst hRel; exact dRec m a named first
          · exact one.2 hRel m a first
        obtain ⟨q, stands, does⟩ := hStep
        refine ⟨q, stands, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, blocks⟩ := does i f at_ cells
        obtain ⟨g', there', link⟩ := track i f at_
        cases there.symm.trans there'
        exact ⟨g, there, (link.cells cells).cells, blocks⟩
      · refine ⟨p, .inr ⟨f, made, rooted.next track.stay track.names, calls⟩, fun i h at_ cells => ?_⟩
        obtain ⟨g, there, link⟩ := track i h at_
        exact ⟨g, there, (link.cells cells).cells, fun j l block => (link.cells cells).stays j l _ block
          (calls.imp (fun n e => by rw [e]; exact rooted.helper) _)⟩
    obtain ⟨q, stands, blocks⟩ := more
    obtain ⟨r, last, rest⟩ := steps_stand_recycled xs (fun s mem => all s (by simp [mem])) dRec a out hNamedA ok q stands
    refine ⟨r, last, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, cells, one⟩ := blocks i f at_ cells
    obtain ⟨h, there, two⟩ := rest i g there cells
    exact ⟨h, there, fun j l block => two j l (one j l block)⟩

/-- `steps_stand` across `pre ++ .allocator :: mid` when `.releases ∉ pre`. -/
private theorem steps_stand_allocator {G : Maker} {op : RuntimeOp}
    (pre mid : List ResidentLinker.Step)
    (noPre : .releases ∉ pre)
    (all : ∀ s ∈ pre ++ .allocator :: mid, isTailCallStep s = false ∧ (s ≠ .releases → Does G op s))
    (dRec : DoesRecycled G op)
    {m out : Fir.Wasm.Module} (ok : applySteps false (pre ++ .allocator :: mid) m = .ok out)
    (p : List Instruction) (stands : Stands G m.functions op p) :
    ∃ q, Stands G out.functions op q ∧
      ∀ (i : Nat) f, m.functions[i]? = some f → Cells f → ∃ g, out.functions[i]? = some g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l p) → g.body[j]? = some (.block l q) := by
  have hSplit : ∀ (xs ys : List ResidentLinker.Step) (a c : Fir.Wasm.Module),
      applySteps false (xs ++ ys) a = .ok c →
      ∃ b, applySteps false xs a = .ok b ∧ applySteps false ys b = .ok c := by
    intro xs
    induction xs with
    | nil => intro ys a c h; exact ⟨a, rfl, h⟩
    | cons x xs ih =>
      intro ys a c h
      rw [List.cons_append, applySteps] at h
      obtain ⟨a1, h1, h2⟩ := bind_ok h
      obtain ⟨b, hb1, hb2⟩ := ih ys a1 c h2
      exact ⟨b, by rw [applySteps, h1]; exact hb1, hb2⟩
  obtain ⟨m1, hPre, hRest⟩ := hSplit pre (.allocator :: mid) m out ok
  have hAllPre : ∀ s ∈ pre, isTailCallStep s = false ∧ Does G op s := fun s hs =>
    let h := all s (List.mem_append_left _ hs)
    ⟨h.1, h.2 (fun e => noPre (e ▸ hs))⟩
  obtain ⟨q1, stands1, blocks1⟩ := steps_stand pre hAllPre m m1 hPre p stands
  rw [applySteps] at hRest
  obtain ⟨m2, hAlloc, hMid⟩ := bind_ok hRest
  obtain ⟨g, hMemAlloc⟩ := alloc_step hAlloc
  have hNamed2 : Named m2 recycleName := recycle_named (has_two hMemAlloc)
  have hAllocDo : Does G op .allocator := (all .allocator (by simp)).2 (by rintro h; cases h)
  have hTrackA := step_track (W := fun _ => False) (step := .allocator) rfl (fun _ h => h.elim) m1 m2 hAlloc
  have hAfterA : ∃ q2, Stands G m2.functions op q2 ∧
      ∀ (i : Nat) f, m1.functions[i]? = some f → Cells f → ∃ g, m2.functions[i]? = some g ∧ Cells g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l q1) → g.body[j]? = some (.block l q2) := by
    rcases stands1 with rfl | ⟨f, made, rooted, calls⟩
    · obtain ⟨q2, stands2, does2⟩ := hAllocDo m1 m2 hAlloc
      refine ⟨q2, stands2, fun i f at_ cells => ?_⟩
      obtain ⟨g2, there2, blks2⟩ := does2 i f at_ cells
      obtain ⟨g2', there2', link2⟩ := hTrackA i f at_
      cases there2.symm.trans there2'
      exact ⟨g2, there2, (link2.cells cells).cells, blks2⟩
    · refine ⟨q1, .inr ⟨f, made, rooted.next hTrackA.stay hTrackA.names, calls⟩, fun i f at_ cells => ?_⟩
      obtain ⟨g2, there2, link2⟩ := hTrackA i f at_
      exact ⟨g2, there2, (link2.cells cells).cells, fun j l block =>
        (link2.cells cells).stays j l _ block (calls.imp (fun n e => by rw [e]; exact rooted.helper) _)⟩
  obtain ⟨q2, stands2, blocks2⟩ := hAfterA
  have hAllMid : ∀ s ∈ mid, isTailCallStep s = false ∧ (s ≠ .releases → Does G op s) :=
    fun s hs => all s (by simp [hs])
  obtain ⟨q3, stands3, blocks3⟩ := steps_stand_recycled mid hAllMid dRec m2 out hNamed2 hMid q2 stands2
  refine ⟨q3, stands3, fun i f at_ cells => ?_⟩
  obtain ⟨g1, at1, blks1⟩ := blocks1 i f at_ cells
  have hTrackPre := steps_track (W := fun _ => False) pre (fun s hs => ⟨(hAllPre s hs).1, fun _ h => h.elim⟩) m m1 hPre
  obtain ⟨g1', at1', link1⟩ := hTrackPre i f at_
  cases at1.symm.trans at1'
  obtain ⟨g2, at2, cells2, blks2⟩ := blocks2 i g1 at1 (link1.cells cells).cells
  obtain ⟨g3, at3, blks3⟩ := blocks3 i g2 at2 cells2
  exact ⟨g3, at3, fun j l block => blks3 j l (blks2 j l (blks1 j l block))⟩

/-- Shared `plan_stage` builder from a per-op `steps_stand` proof on `(probeModule m)`. -/
private theorem plan_stage_of_stands {G : Maker} {D : RuntimeOp → Prop} {xs : Array ResidentLinker.Step}
    (plain : ∀ s ∈ xs, isTailCallStep s = false)
    {m out : Fir.Wasm.Module} (ok : applyPersistentPlan xs m = .ok out) (n : Nat)
    (hStands : ∀ (p : Fir.Wasm.Module) (plan : RewritePlan), PlanResult xs m out p plan →
      ∀ op, D op → ∃ q, Stands G p.functions op q ∧
        ∀ (i : Nat) f, (probeModule m).functions[i]? = some f → Cells f → ∃ g, p.functions[i]? = some g ∧
          ∀ (j : Nat) l, f.body[j]? = some (.block l [.call (.runtime op)]) → g.body[j]? = some (.block l q)) :
    ∃ c, Stage G D n m.functions out.functions c := by
  rcases persistentPlan xs m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact ⟨_, .refl _ _⟩
  have names : Names m.functions out.functions := by
    obtain ⟨fs, mapped, eq⟩ := r.functions
    intro f mem
    obtain ⟨g, at_, one⟩ := mapM_image mapped f mem
    exact ⟨g, by rw [eq]; exact Array.mem_append_left _ at_, (FirTalos.Linker.rewriteFunctionBatch_keeps (plan_stays r mem) one).name⟩
  have track := steps_track (W := fun _ => False) xs.toList (fun s mem => ⟨plain s (by simpa using mem), fun _ h => h.elim⟩) (probeModule m) p r.steps
  have probed : ∀ {nm : Name}, isHelper nm = true → (∃ g ∈ p.functions, g.name = nm) → ∃ g ∈ out.functions, g.name = nm := by
    intro nm helper ⟨g, mem, name⟩
    obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp mem
    obtain ⟨fs, _, eq⟩ := r.functions
    rcases Nat.lt_trichotomy i m.functions.size with small | rfl | big
    · obtain ⟨g', there, link⟩ := track i { m.functions[i] with body := [] } (by
        simp only [probeModule]; rw [Array.getElem?_push_lt (by simpa using small)]; simp)
      rw [Array.getElem?_eq_getElem lt] at there
      cases there
      obtain ⟨k, mem, same⟩ := names _ (Array.getElem_mem small)
      exact ⟨k, mem, same.trans (link.name.symm.trans name)⟩
    · have := r.probe
      rw [getElem!_pos p.functions _ lt, name] at this
      rw [this] at helper
      exact absurd helper (by decide +kernel)
    · refine ⟨_, ?_, name⟩
      rw [eq]
      refine Array.mem_append_right _ (Array.mem_iff_getElem.mpr ⟨i - (m.functions.size + 1), by simp; omega, ?_⟩)
      rw [Array.getElem_extract]
      congr 1; omega
  refine ⟨planCode plan, (plan_keep r).first n, fun op inside => ?_, names, fun f h => ?_, fun f mem => plan_stays r mem⟩
  · rcases r.code (.runtime op) with stays | ⟨i, l, target, block⟩
    · exact .inl stays
    obtain ⟨q, stands, blocks⟩ := hStands p plan r op inside
    let probe : Function := { name := rewriteProbeName, params := #[], results := #[], locals := #[]
                              body := (planTargets m).toList.zipIdx.map fun (t, i) => Instruction.block (rewriteProbeLabel i) [.call t] }
    have at_ : (probeModule m).functions[m.functions.size]? = some probe := by
      simp only [probeModule]
      rw [Array.getElem?_push, ite_eq_left (by simp)]
    have cells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide +kernel, fun i mem => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem; exact ⟨_, _, rfl⟩⟩
    obtain ⟨g, there, put⟩ := blocks _ _ at_ cells
    have here : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call (.runtime op)]) := by
      show (List.map _ _)[i]? = _
      rw [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, target]; simp
    have := put i _ here
    obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp there
    rw [getElem!_pos p.functions _ lt, eq, this] at block
    cases block
    rcases stands with same | ⟨f, made, rooted, calls⟩
    · exact .inl same
    · refine .inr ⟨f, made, ⟨?_, rooted.settled, ?_, rooted.helper, rooted.real⟩, calls⟩
      · obtain ⟨g, mem, same⟩ := plan_new r (fs := [f]) (fun k mem => by rw [List.mem_singleton.mp mem]; exact rooted.here)
          (fun k mem => by rw [List.mem_singleton.mp mem]; exact ⟨rooted.real, rooted.helper⟩) f (by simp)
        exact ⟨g, mem, same⟩
      · exact (rooted.settled.calls.and _ rooted.calls).imp (fun n h => probed h.1 h.2) _
  · exact ⟨plan_helper r h, h.settled, h.calls.imp (fun n ⟨g, mem, name⟩ => let ⟨k, mem, more⟩ := names g mem; ⟨k, mem, more.trans name⟩) _, h.helper, h.real⟩

private theorem plan_stage_recycled {G : Maker} {D : RuntimeOp → Prop} {xs : Array ResidentLinker.Step}
    (kr : KnownRecycled G D) (plain : ∀ s ∈ xs, isTailCallStep s = false ∧ s ≠ .cacheSets)
    {m out : Fir.Wasm.Module} {g : Nat}
    (has : Has m.functions [recycleFunction g, setFrontierFunction g])
    (ok : applyPersistentPlan xs m = .ok out) (n : Nat) :
    ∃ c, Stage G D n m.functions out.functions c := by
  refine plan_stage_of_stands (fun s hs => (plain s hs).1) ok n fun p plan r op inside => ?_
  have named : Named (probeModule m) recycleName := by
    obtain ⟨f, at_, same⟩ := has _ (List.mem_cons_self ..)
    refine ⟨{ f with body := [] }, ?_, same.name, ⟨(same.settled (recycle_settled g)).name, by rw [Calls]; trivial, Fine.nil.2⟩⟩
    exact Array.mem_push_of_mem _ (Array.mem_map.mpr ⟨f, at_, rfl⟩)
  exact steps_stand_recycled xs.toList
    (fun s hs =>
      let hp := plain s (by simpa using hs)
      ⟨hp.1, fun nr => kr.other s hp.2 nr hp.1 op inside⟩)
    (kr.releases op inside) (probeModule m) p named r.steps _ (.inl rfl)

private theorem plan_stage_allocator {G : Maker} {D : RuntimeOp → Prop} {xs : Array ResidentLinker.Step}
    (kr : KnownRecycled G D) (plain : ∀ s ∈ xs, isTailCallStep s = false ∧ s ≠ .cacheSets)
    {pre mid : List ResidentLinker.Step} (eq : xs.toList = pre ++ .allocator :: mid)
    (noPre : .releases ∉ pre)
    {m out : Fir.Wasm.Module} (ok : applyPersistentPlan xs m = .ok out) (n : Nat) :
    ∃ c, Stage G D n m.functions out.functions c := by
  refine plan_stage_of_stands (fun s hs => (plain s hs).1) ok n fun p plan r op inside => ?_
  exact steps_stand_allocator pre mid noPre
    (fun s hs =>
      let hp := plain s (by rw [← Array.mem_toList_iff, eq]; exact hs)
      ⟨hp.1, fun nr => kr.other s hp.2 nr hp.1 op inside⟩)
    (kr.releases op inside) (eq ▸ r.steps) _ (.inl rfl)

private theorem planned_stage_recycled {G : Maker} {D : RuntimeOp → Prop} (own : Caches G D)
    (kr : KnownRecycled G D) (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step), (∀ s ∈ pending, isTailCallStep s = false ∧ s ≠ .cacheSets) →
      ∀ (m out : Fir.Wasm.Module) (g : Nat), Has m.functions [recycleFunction g, setFrontierFunction g] →
      applyStepsPlanned n steps_ pending m = .ok out → ∃ c, Stage G D n m.functions out.functions c := by
  induction steps_ with
  | nil =>
    intro pending hP m out g has ok
    rw [applyStepsPlanned] at ok
    exact plan_stage_recycled kr hP has ok n
  | cons s xs ih =>
    intro pending hP m out g has ok
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨c, one⟩ := plan_stage_recycled kr hP has first n
      have has' := (plan_keeps first (recycle_group g) has).stay (recycle_group g) (tails_stay n a)
      obtain ⟨d, two⟩ := ih #[] (by simp) _ _ g has' run
      exact ⟨_, (one.trans (tails_stage n a)).trans two⟩
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      obtain ⟨c, one⟩ := plan_stage_recycled kr hP has first n
      have cache : s = .cacheSets := by
        cases s <;> simp only [requiresMaterializedBodies, isTailCallStep] at materialized plain <;>
          first | rfl | exact absurd trivial plain | cases materialized
      subst cache
      obtain ⟨d, two⟩ := cache_stage own second n
      have has' := (plan_keeps first (recycle_group g) has).stay (recycle_group g) (HelperStays.step .cacheSets a b second)
      obtain ⟨e, three⟩ := ih #[] (by simp) _ _ g has' run
      exact ⟨_, (one.trans two).trans three⟩
    · refine ih _ (fun t mem => ?_) m out g has ok
      rcases Array.mem_push.mp mem with mem | rfl
      · exact hP t mem
      · rename_i light
        exact ⟨by simpa using plain, fun e => light (by rw [e]; rfl)⟩

private theorem planned_stage_ordered {G : Maker} {D : RuntimeOp → Prop} (own : Caches G D)
    (kr : KnownRecycled G D) (n : Nat) (steps_ : List ResidentLinker.Step) :
    ∀ (pending : Array ResidentLinker.Step), (∀ s ∈ pending, isTailCallStep s = false ∧ s ≠ .cacheSets) →
      ∀ (m out : Fir.Wasm.Module) (pre mid : List ResidentLinker.Step),
      pending.toList ++ steps_ = pre ++ .allocator :: mid → .releases ∉ pre →
      applyStepsPlanned n steps_ pending m = .ok out → ∃ c, Stage G D n m.functions out.functions c := by
  induction steps_ with
  | nil =>
    intro pending hP m out pre mid eq noPre ok
    rw [applyStepsPlanned] at ok
    exact plan_stage_allocator kr hP (by simpa using eq) noPre ok n
  | cons s xs ih =>
    intro pending hP m out pre mid eq noPre ok
    have parts : s ≠ .allocator →
        (∃ c, pending.toList = pre ++ .allocator :: c ∧ mid = c ++ s :: xs) ∨
        (∃ a, xs = a ++ .allocator :: mid ∧ pre = pending.toList ++ s :: a) := by
      intro other
      rcases List.append_eq_append_iff.mp eq with ⟨a, hPre, h⟩ | ⟨c, h, h'⟩
      · cases a with
        | nil => injection h with h _; exact absurd h other
        | cons x a =>
          injection h with hX hRest
          subst hX
          exact .inr ⟨a, hRest, hPre⟩
      · cases c with
        | nil => injection h' with h' _; exact absurd h'.symm other
        | cons x c =>
          injection h' with hX hRest
          subst hX
          exact .inl ⟨c, h, hRest⟩
    rw [applyStepsPlanned] at ok
    split at ok
    · next tail =>
      obtain ⟨a, first, run⟩ := bind_ok ok
      rcases parts (by rintro rfl; cases tail) with ⟨c, eqP, _⟩ | ⟨a', eqXs, eqPre⟩
      · obtain ⟨c1, one⟩ := plan_stage_allocator kr hP eqP noPre first n
        obtain ⟨g, has, _⟩ := plan_allocator eqP first
        have has' := has.stay (recycle_group g) (tails_stay n a)
        obtain ⟨c2, two⟩ := planned_stage_recycled own kr n xs #[] (by simp) _ _ g has' run
        exact ⟨_, (one.trans (tails_stage n a)).trans two⟩
      · have hNoRelP : ∀ t ∈ pending, t ≠ .releases := fun t ht e =>
          noPre (by rw [eqPre]; exact List.mem_append_left _ (e ▸ Array.mem_toList_iff.mpr ht))
        have hNoRelA : .releases ∉ a' := fun h =>
          noPre (by rw [eqPre]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
        obtain ⟨c1, one⟩ := plan_stage (fun t ht =>
          let hp := hP t ht
          ⟨hp.1, kr.other t hp.2 (hNoRelP t ht) hp.1⟩) first n
        obtain ⟨c2, two⟩ := ih #[] (by simp) _ _ a' mid (by simpa using eqXs) hNoRelA run
        exact ⟨_, (one.trans (tails_stage n a)).trans two⟩
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      have cache : s = .cacheSets := by
        cases s <;> simp only [requiresMaterializedBodies, isTailCallStep] at materialized plain <;>
          first | rfl | exact absurd trivial plain | cases materialized
      subst cache
      rcases parts (by rintro h; cases h) with ⟨c, eqP, _⟩ | ⟨a', eqXs, eqPre⟩
      · obtain ⟨c1, one⟩ := plan_stage_allocator kr hP eqP noPre first n
        obtain ⟨g, has, _⟩ := plan_allocator eqP first
        obtain ⟨c2, two⟩ := cache_stage own second n
        have has' := has.stay (recycle_group g) (HelperStays.step .cacheSets a b second)
        obtain ⟨c3, three⟩ := planned_stage_recycled own kr n xs #[] (by simp) _ _ g has' run
        exact ⟨_, (one.trans two).trans three⟩
      · have hNoRelP : ∀ t ∈ pending, t ≠ .releases := fun t ht e =>
          noPre (by rw [eqPre]; exact List.mem_append_left _ (e ▸ Array.mem_toList_iff.mpr ht))
        have hNoRelA : .releases ∉ a' := fun h =>
          noPre (by rw [eqPre]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
        obtain ⟨c1, one⟩ := plan_stage (fun t ht =>
          let hp := hP t ht
          ⟨hp.1, kr.other t hp.2 (hNoRelP t ht) hp.1⟩) first n
        obtain ⟨c2, two⟩ := cache_stage own second n
        obtain ⟨c3, three⟩ := ih #[] (by simp) _ _ a' mid (by simpa using eqXs) hNoRelA run
        exact ⟨_, (one.trans two).trans three⟩
    · refine ih _ (fun t mem => ?_) m out pre mid (by simpa using eq) noPre ok
      rcases Array.mem_push.mp mem with mem | rfl
      · exact hP t mem
      · rename_i light
        exact ⟨by simpa using plain, fun e => light (by rw [e]; rfl)⟩

/-- Generalization of `OperationCode.link_code` for policies where `.allocator` precedes
`.releases` (`OrderedNoPreRelease policy.steps`), giving `.releases` the `Named m recycleName`
invariant (`KnownRecycled`) so `.delete` unconditionally resolves with `recycle = true`. -/
theorem link_code_ordered {G : Maker} {D : RuntimeOp → Prop} (own : Caches G D)
    (named : ∀ op p f, D op → G op p f → Free f.name)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false)
    (order : OrderedNoPreRelease policy.steps)
    (kr : KnownRecycled G D)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
      Resolved G D out c ρ := by
  obtain ⟨pre, mid, hOrd, hNoPre⟩ := order
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have linked : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert linked
    cases ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨s, x, front, steps, ending⟩ := FirTalos.Linker.linkModule_runs (by exact planned) linked
  obtain ⟨c, stage⟩ := planned_stage_ordered own kr _ _ #[] (by simp) _ _ pre mid (by simpa using hOrd) hNoPre steps
  obtain ⟨ρ, moves⟩ := last_moves ending
  have shape := shape_moves stage.keeps moves
  have back : ∀ {n : Name}, Free n → (∃ g ∈ out.functions, g.name = n) → ∃ g ∈ l.functions, g.name = n := by
    intro n free ⟨g, memG, same⟩
    obtain ⟨h, memH, eq⟩ := reserveRange_names last memG
    rcases installBounds_names memH with bad | ⟨k, memK, eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) free.2.1
    · exact ⟨k, memK, eq'.trans (eq.trans same)⟩
  have forth : ∀ {g : Function}, Free g.name → g ∈ l.functions → g ∈ out.functions := fun free mem =>
    reserveRange_keeps last (installBounds_keeps _ _ mem free) free.1
  refine ⟨p, s, first, front, c, ρ, fun f mem free => ⟨(shape f mem free.1).1, fun there => ?_⟩, fun op inside => ?_⟩
  · obtain ⟨g, at_, placed⟩ := (shape f mem free.1).2 (back free there)
    exact ⟨g, forth (placed.name ▸ free) at_, placed⟩
  · rcases stage.code op inside with same | ⟨f, made, rooted, calls⟩
    · exact .inl same
    · refine .inr ⟨f, made, calls, fun there => ?_⟩
      have free := named op _ f inside made
      obtain ⟨g, mem, same⟩ := rooted.here
      obtain ⟨h, memH, eq⟩ := back free there
      have at_ := moves g mem ⟨h, memH, eq.trans same.name.symm⟩
      exact ⟨_, forth (by show Free g.name; rw [same.name]; exact free) at_,
        same.name, same.params, same.results, same.locals, by dsimp only; rw [same.body]⟩

/-- `link_shape` with exact call-site code and helper placement for all **11** non-allocating
core ops, with `.delete` unconditionally using `deleteWrapper ordinal true` (`recycle = true`). -/
theorem link_nonAllocating_recycled
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (planned : policy.validateEachStep = false)
    (order : OrderedNoPreRelease policy.steps)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
      Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ :=
  link_code_ordered (.none nonAllocating_not_cacheSet) nonAllocatingRecycled_free
    planned order nonAllocatingRecycled_knownRecycled ok

end OrderedRecycled

/-! ## 2. `.getTag` inline scratch-local bounds & `NoReservedGetTagLocals` -/

section GetTagInlineBridge

/-- The module's user functions do not already use the two internal scratch local
names reserved by `ResidentRuntime.getTagCallSiteRewrite` whenever `.getTag` is
imported. Vacuous whenever `.getTag` is not imported. -/
def NoReservedGetTagLocals (m : Fir.Wasm.Module) : Prop :=
  (∃ i ∈ m.imports, i.key = .runtime .getTag) →
    ∀ f ∈ m.functions,
      (∀ e ∈ f.params, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal) ∧
      (∀ e ∈ f.locals, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal)

theorem noReservedGetTagLocals_of_no_getTag {m : Fir.Wasm.Module}
    (hNo : ∀ i ∈ m.imports, i.key ≠ .runtime .getTag) : NoReservedGetTagLocals m :=
  fun ⟨i, hi, hKey⟩ => absurd hKey (hNo i hi)

theorem noReservedGetTagLocals_prepare {m : Fir.Wasm.Module}
    (h : NoReservedGetTagLocals m) : NoReservedGetTagLocals (prepare m) := by
  intro hImp f memF
  unfold prepare at hImp memF
  dsimp only at hImp memF
  split at memF
  · rename_i hEmpty
    simp only [hEmpty, ↓reduceIte] at hImp
    exact h hImp f memF
  · rename_i hNonEmpty
    simp only [hNonEmpty] at hImp
    obtain ⟨imp, memImp, hKey⟩ := hImp
    simp only [rewrite] at memImp memF
    obtain ⟨imp0, memImp0, rfl⟩ := Array.mem_map.mp memImp
    obtain ⟨f0, memF0, rfl⟩ := Array.mem_map.mp memF
    have hImp0 : ∃ i ∈ m.imports, i.key = .runtime .getTag := by
      refine ⟨imp0, memImp0, ?_⟩
      cases hK0 : imp0.key with
      | external _ => simp [hK0] at hKey
      | runtime op0 =>
        simp only [hK0, Fir.Wasm.ImportKey.runtime.injEq] at hKey
        cases op0 <;> first | rfl | cases hKey
    exact h hImp0 f0 memF0

private theorem findFVar_bounds {α : Type} :
    ∀ (xs : List (FVarId × α)) (v : FVarId) (idx : Nat),
      FirTalos.findFVar? xs v = some idx → idx < xs.length
  | [], _, _, h => by simp [FirTalos.findFVar?] at h
  | (x, _) :: xs, v, idx, h => by
    rw [FirTalos.findFVar?] at h
    split at h
    · cases h; simp
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      have := findFVar_bounds xs v j hj
      simp; omega

private theorem findFVar_ge_of_not_mem_prefix {α β : Type} :
    ∀ (xs : List (FVarId × α)) (ys : List (FVarId × β)) (zs : List FVarId) (v : FVarId) (idx : Nat),
      ys.map (·.1) = xs.map (·.1) ++ zs →
      (∀ e ∈ xs, e.1 ≠ v) →
      FirTalos.findFVar? ys v = some idx →
      xs.length ≤ idx
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | (x, a) :: xs, [], _, _, _, eq, _, _ => by simp at eq
  | (x, a) :: xs, (y, b) :: ys, zs, v, idx, eq, hDisj, hFind => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl, eqRest⟩ := eq
    have hNe : (y.name == v.name) = false := by
      rw [beq_eq_false_iff_ne]
      intro hName
      exact hDisj (y, a) (by simp) (by cases y; cases v; simp_all)
    rw [FirTalos.findFVar?, hNe] at hFind
    simp only [Bool.false_eq_true, ↓reduceIte] at hFind
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hFind
    have ih := findFVar_ge_of_not_mem_prefix xs ys zs v j eqRest
      (fun e he => hDisj e (by simp [he])) hj
    simp; omega

/-- `ResidentCallSite.reserveLocals` guarantees that whenever a function `f` actually calls
`.getTag`, neither `inlineGetTagObjectLocal` nor `inlineGetTagResultLocal` appears in
`f.params` or `f.locals`. -/
theorem reserveLocals_getTag_disjoint {f g : Function}
    (hRes : ResidentCallSite.reserveLocals ResidentRuntime.callSiteRewrites f = .ok g)
    (hCalls : f.body.any (instructionCalls (.runtime .getTag)) = true) :
    (∀ e ∈ f.params, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal) ∧
    (∀ e ∈ f.locals, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal) := by
  unfold ResidentCallSite.reserveLocals at hRes
  simp only [ResidentRuntime.callSiteRewrites, getTagCallSiteRewrite,
    List.forIn_toArray, List.forIn_cons, List.forIn_nil, hCalls, ↓reduceIte,
    pure, Except.pure, Bind.bind, Except.bind] at hRes
  by_cases h1 : (f.params.any (·.1 == inlineGetTagObjectLocal) ||
      f.locals.any (·.1 == inlineGetTagObjectLocal)) = true
  · simp [h1, throw, throwThe, MonadExceptOf.throw] at hRes
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Array.find?_empty] at hRes
    by_cases h2 : (f.params.any (·.1 == inlineGetTagResultLocal) ||
        f.locals.any (·.1 == inlineGetTagResultLocal)) = true
    · simp [h2, throw, throwThe, MonadExceptOf.throw] at hRes
    · rw [Bool.or_eq_true, not_or] at h1 h2
      have hNotIn : ∀ (xs : Array (FVarId × AbiKind)) (v : FVarId),
          ¬(xs.any (·.1 == v) = true) → ∀ e ∈ xs, e.1 ≠ v := by
        intro xs v hA e he hEq
        exact hA (Array.any_eq_true'.mpr ⟨e, he, by
          rw [hEq]; cases v with | mk nm => exact beq_self_eq_true nm⟩)
      exact ⟨fun e he => ⟨hNotIn _ _ h1.1 e he, hNotIn _ _ h2.1 e he⟩,
             fun e he => ⟨hNotIn _ _ h1.2 e he, hNotIn _ _ h2.2 e he⟩⟩

private theorem getTagInlineCode_eq_linkerGetTag :
    getTagInlineCode =
      (getTagCallSiteBody.map fun inst => match inst with
        | .ifElse t e =>
            .ifElse t (e.map fun inst' => match inst' with
              | .ifElse t' e' =>
                  .ifElse t' (e'.map fun inst'' => match inst'' with
                    | .call (.runtime .getTag) => .call (.declaration getTagName)
                    | x => x)
              | x => x)
        | x => x) := by
  simp [getTagInlineCode, getTagCallSiteBody, rewriteRuntimeInstruction]

private theorem getTagInlineCode_still (ρ : Nat → Nat) :
    regl ρ getTagInlineCode = getTagInlineCode := by
  simp [getTagInlineCode, getTagCallSiteBody, rewriteRuntimeInstruction, regl, reglOne]

private theorem instructions_getTagInline_decode {out : Fir.Wasm.Module} {g : Function}
    {L : FirTalos.LabelContext} {q : Wasm.Program}
    (hCode : FirTalos.instructions out g L getTagInlineCode = .ok q) :
    ∃ objIdx resIdx i,
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineGetTagObjectLocal = some objIdx ∧
      FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineGetTagResultLocal = some resIdx ∧
      FirTalos.callIndex? out (.declaration getTagName) = some i ∧
      q = getTagInlineProgram objIdx resIdx i := by
  have hCopy := hCode
  unfold getTagInlineCode getTagCallSiteBody at hCopy
  simp only [List.map_cons, List.map_nil, rewriteRuntimeInstruction, beq_self_eq_true, ↓reduceIte] at hCopy
  obtain ⟨_, rest1, hSetObj, hCopy, _⟩ := FirTalos.Linker.instructions_cons hCopy
  have hObj : ∃ objIdx, FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineGetTagObjectLocal = some objIdx := by
    rw [FirTalos.instruction] at hSetObj
    dsimp only at hSetObj
    cases hF : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineGetTagObjectLocal with
    | none => rw [hF] at hSetObj; cases hSetObj
    | some idx => exact ⟨idx, rfl⟩
  obtain ⟨_, rest2, _, hCopy, _⟩ := FirTalos.Linker.instructions_cons hCopy
  obtain ⟨_, rest3, _, hCopy, _⟩ := FirTalos.Linker.instructions_cons hCopy
  obtain ⟨_, rest4, _, hCopy, _⟩ := FirTalos.Linker.instructions_cons hCopy
  obtain ⟨_, rest5, hIf1, hCopy, _⟩ := FirTalos.Linker.instructions_cons hCopy
  obtain ⟨_, rest6, hGetRes, _, _⟩ := FirTalos.Linker.instructions_cons hCopy
  have hRes : ∃ resIdx, FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineGetTagResultLocal = some resIdx := by
    rw [FirTalos.instruction] at hGetRes
    dsimp only at hGetRes
    cases hF : FirTalos.findFVar? (g.params.toList ++ g.locals.toList) inlineGetTagResultLocal with
    | none => rw [hF] at hGetRes; cases hGetRes
    | some idx => exact ⟨idx, rfl⟩
  have hCall : ∃ i, FirTalos.callIndex? out (.declaration getTagName) = some i := by
    rw [FirTalos.instruction] at hIf1
    obtain ⟨_, _, hIf1⟩ := bind_ok hIf1
    obtain ⟨_, hElse1, _⟩ := bind_ok hIf1
    obtain ⟨_, _, _, hElse1, _⟩ := FirTalos.Linker.instructions_cons hElse1
    obtain ⟨_, _, _, hElse1, _⟩ := FirTalos.Linker.instructions_cons hElse1
    obtain ⟨_, _, _, hElse1, _⟩ := FirTalos.Linker.instructions_cons hElse1
    obtain ⟨_, _, _, hElse1, _⟩ := FirTalos.Linker.instructions_cons hElse1
    obtain ⟨_, _, hIf2, _, _⟩ := FirTalos.Linker.instructions_cons hElse1
    rw [FirTalos.instruction] at hIf2
    obtain ⟨_, _, hIf2⟩ := bind_ok hIf2
    obtain ⟨_, hElse2, _⟩ := bind_ok hIf2
    obtain ⟨_, _, _, hElse2, _⟩ := FirTalos.Linker.instructions_cons hElse2
    obtain ⟨_, _, hCallI, _, _⟩ := FirTalos.Linker.instructions_cons hElse2
    rw [FirTalos.instruction] at hCallI
    cases hC : FirTalos.callIndex? out (.declaration getTagName) with
    | none => rw [hC] at hCallI; cases hCallI
    | some idx => exact ⟨idx, rfl⟩
  obtain ⟨objIdx, hObj⟩ := hObj
  obtain ⟨resIdx, hRes⟩ := hRes
  obtain ⟨i, hCall⟩ := hCall
  have hEq := getTagCallSiteBody_adapted (sm := out) (fn := g) (labels := L) hObj hRes hCall
  rw [getTagInlineCode_eq_linkerGetTag] at hCode
  exact ⟨objIdx, resIdx, i, hObj, hRes, hCall, Except.ok.inj (hCode.symm.trans hEq)⟩

/-- Bridge a `.getTag` table hit into `CoreOpSpec.getTagInline`. -/
theorem getTag_inline_of_hit {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {s : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat} {j l : Nat} {q : Wasm.Program}
    (d : Decoded art.linked art.bytes rows decoded)
    (resolved : Resolved GetTags IsGetTag art.linked c ρ)
    (target : FirTalos.callIndex? s (.runtime .getTag) = some l)
    (hit : (FirTalos.Linker.table s art.linked c ρ).code j l q)
    (hClean : ∀ f, s.functions[j - s.imports.size]? = some f →
      (∀ e ∈ f.params, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal) ∧
      (∀ e ∈ f.locals, e.1 ≠ inlineGetTagObjectLocal ∧ e.1 ≠ inlineGetTagResultLocal)) :
    CoreOpSpec art ((FirTalos.Linker.table s art.linked c ρ).shape j) .getTag q := by
  obtain ⟨f, g, t, L, atF, memG, placed, hCallS, _, hCode⟩ := hit
  cases target_operation target hCallS
  rcases resolved .getTag rfl with same | ⟨hf, ⟨_, rfl, hInline⟩, _, hThere⟩
  · rw [same] at hCode
    simp only [regl, reglOne] at hCode
    obtain ⟨_, _, hOne, _, _⟩ := FirTalos.Linker.instructions_cons hCode
    rw [FirTalos.instruction] at hOne
    split at hOne
    · next found =>
      simp [FirTalos.callIndex?, FirTalos.findImportTarget?, d.closed] at found
    · cases hOne
  · rw [hInline, getTagInlineCode_still] at hCode
    obtain ⟨objIdx, resIdx, i, hObj, hRes, hCallIdx, rfl⟩ := instructions_getTagInline_decode hCode
    obtain ⟨kIdx, hLtK, hNameEq, hIdxEq⟩ := defined_target hCallIdx (by simp [d.closed])
    rw [d.closed] at hIdxEq
    have hEqIdx : i = kIdx := by simpa using hIdxEq
    subst hEqIdx
    injection hNameEq with hNameK
    obtain ⟨hk, hMemHK, hMoved⟩ := hThere ⟨_, Array.getElem_mem hLtK, hNameK.symm⟩
    have hSame : Same getTagFunction hk := moved_same_of_still hMoved getTag_still
    have hHelperAt : HelperAt art.linked getTagFunction i :=
      HelperAt.of_mem_callIndex d.valid d.closed hMemHK hSame hCallIdx
    obtain ⟨_, _, _, hFindG⟩ := find_name d.valid memG
    rw [placed.name] at hFindG
    have hShape : (FirTalos.Linker.table s art.linked c ρ).shape j =
        ⟨f.params.size + f.locals.size, g.locals.size - f.locals.size⟩ := by
      simp [FirTalos.Linker.table, atF, hFindG]
    obtain ⟨extra, hExtra⟩ := placed.locals
    have hLocGe : f.locals.size ≤ g.locals.size := by
      have hLen := congrArg List.length hExtra
      simp only [slots, List.length_map, List.length_append, Array.length_toList] at hLen
      omega
    have hPrefixEq : (g.params.toList ++ g.locals.toList).map (·.1) =
        (f.params.toList ++ f.locals.toList).map (·.1) ++ extra.map (·.1) := by
      have hMap := congrArg (List.map (·.1)) hExtra
      simp only [slots, List.map_append, List.map_map, Function.comp_def] at hMap
      rw [List.map_append, List.map_append, placed.params, hMap, List.append_assoc]
    have hCleanF := hClean f atF
    have hNoObj : ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ inlineGetTagObjectLocal := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact (hCleanF.1 e (Array.mem_toList_iff.mp h)).1
      · exact (hCleanF.2 e (Array.mem_toList_iff.mp h)).1
    have hNoRes : ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ inlineGetTagResultLocal := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact (hCleanF.1 e (Array.mem_toList_iff.mp h)).2
      · exact (hCleanF.2 e (Array.mem_toList_iff.mp h)).2
    have hObjGe : f.params.size + f.locals.size ≤ objIdx := by
      have := findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq hNoObj hObj
      simpa using this
    have hResGe : f.params.size + f.locals.size ≤ resIdx := by
      have := findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq hNoRes hRes
      simpa using this
    have hObjLt : objIdx < f.params.size + g.locals.size := by
      have := findFVar_bounds _ _ _ hObj
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this
      exact this
    have hResLt : resIdx < f.params.size + g.locals.size := by
      have := findFVar_bounds _ _ _ hRes
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this
      exact this
    rw [hShape]
    exact CoreOpSpec.getTagInline hHelperAt hObjGe (by dsimp only; omega) hResGe (by dsimp only; omega)

end GetTagInlineBridge

/-! ## 3. Reusable 11-op `CoreOpSpec` bridge (`coreOpSpec_of_nonAllocating_hit`) -/

section CoreOpSpecBridge

/-- `BinaryNames.operation` fixes every operation in `NonAllocatingOps`. -/
theorem nonAllocating_operation_fixed (ren : Name → Name) {op : RuntimeOp}
    (hOp : NonAllocatingOps op) : bnOperation ren op = op := by
  rcases hOp with (rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | rfl) | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- From a `Linker.table (prepare art.source) ...` hit at import slot `l` for a
non-allocating core op, extract `callIndex? (prepare art.source) (.runtime op) = some l`. -/
theorem prepare_runtime_callIndex_of_hit {art : BinaryArtifact}
    {c : Code} {ρ : Nat → Nat} {j l : Nat} {srcImp : Fir.Wasm.Import}
    {op : RuntimeOp} {q : Wasm.Program}
    (rt : RuntimeOnly art.source)
    (hit : (FirTalos.Linker.table (prepare art.source) art.linked c ρ).code j l q)
    (hSrc : art.source.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime op)
    (hOp : NonAllocatingOps op) :
    FirTalos.callIndex? (prepare art.source) (.runtime op) = some l := by
  obtain ⟨_, _, t, _, _, _, _, hCallIdx, _⟩ := hit
  have hPrepImp : ∃ pImp, (prepare art.source).imports[l]? = some pImp ∧ pImp.key = .runtime op := by
    unfold prepare
    dsimp only
    split
    · exact ⟨srcImp, hSrc, hKey⟩
    · simp only [rewrite, Array.getElem?_map, hSrc, Option.map_some]
      exact ⟨_, rfl, by simp [hKey, nonAllocating_operation_fixed _ hOp]⟩
  obtain ⟨pImp, hPrepAt, hPrepKey⟩ := hPrepImp
  have hLt : l < (prepare art.source).imports.size := (Array.getElem?_eq_some_iff.mp hPrepAt).1
  have rtPrep : RuntimeOnly (prepare art.source) := FirTalos.Linker.prepare_runtimeOnly rt
  cases t with
  | declaration n =>
    exact False.elim (Nat.not_le_of_gt hLt
      (FirTalos.Linker.callIndex_declaration_ge_of_runtimeOnly rtPrep hCallIdx))
  | runtime op' =>
    simp only [FirTalos.callIndex?, FirTalos.findImportTarget?] at hCallIdx
    obtain ⟨_, hPred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hCallIdx
    have hEqImp : (prepare art.source).imports[l] = pImp :=
      (Array.getElem?_eq_some_iff.mp hPrepAt).2
    rw [hEqImp] at hPred
    simp only [Fir.Wasm.Import.operation?, hPrepKey, beq_iff_eq, Option.some.injEq] at hPred
    subst hPred
    simpa [FirTalos.callIndex?, FirTalos.findImportTarget?] using hCallIdx

private theorem helperAt_of_moved_still {linked : Fir.Wasm.Module} {ρ : Nat → Nat}
    {f h : Function} {i : Nat}
    (hAt : linked.functions[i]? = some h)
    (hMoved : Moved ρ f h)
    (hStill : Still f.body) :
    HelperAt linked f i :=
  ⟨h, hAt, moved_same_of_still hMoved hStill⟩

/-- Reusable 11-op bridge from `Resolved NonAllocatingRecycledMaker NonAllocatingOps`
(from `link_nonAllocating_recycled`, or picked via `Resolved.pick` from a combined
15-op `Resolved` including Astra's `AllocOpsPlaced`) directly into `RuntimeOperations.CoreOpSpec`! -/
theorem coreOpSpec_of_nonAllocating_hit
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Code} {ρ : Nat → Nat} {j l : Nat} {srcImp : Fir.Wasm.Import}
    {op : RuntimeOp} {q : Wasm.Program}
    (d : Decoded art.linked art.bytes rows decoded)
    (rt : RuntimeOnly art.source)
    (resolved : Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked c ρ)
    (hit : (FirTalos.Linker.table (prepare art.source) art.linked c ρ).code j l q)
    (hSrc : art.source.imports[l]? = some srcImp)
    (hKey : srcImp.key = .runtime op)
    (hOp : NonAllocatingOps op)
    (hGetTagClean : NoReservedGetTagLocals art.source) :
    CoreOpSpec art ((FirTalos.Linker.table (prepare art.source) art.linked c ρ).shape j) op q := by
  have hTarget := prepare_runtime_callIndex_of_hit rt hit hSrc hKey hOp
  have r : Rows art.linked (FirTalos.Binary.CompiledTransport.translated art.linked rows) :=
    decoded_rows d
  have hCleanPrep := noReservedGetTagLocals_prepare hGetTagClean
  have singleHit : ∀ {G : Maker} {D : RuntimeOp → Prop},
      Resolved G D art.linked c ρ → D op →
      (∀ p f, G op p f → p = [.call (.declaration f.name)]) →
      ∃ i f h, q = [.call i] ∧ G op [.call (.declaration f.name)] f ∧
        art.linked.functions[i]? = some h ∧ Moved ρ f h :=
    fun hR hD hCalls => operation_hit r d.closed hR hD hCalls hTarget hit
  rcases hOp with (rfl | rfl | ⟨idx, res, rfl⟩ | ⟨w, off, k, rfl⟩ | ⟨k, rfl⟩ |
    ⟨idx, fld, rfl⟩ | ⟨w, off, fld, rfl⟩ | ⟨tag, rfl⟩ | rfl) | ⟨amt, chk, rfl⟩ | ⟨chk, kn, rfl⟩
  · -- 1. `.getTag` (inline call-site rewrite)
    have hGetTagRes : Resolved GetTags IsGetTag art.linked c ρ :=
      resolved.pick (fun o ho => .inl (.inl ho)) fun o p f ho hM => by
        subst ho
        rcases hM with (h | ⟨eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, eq, _⟩ |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩) |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩
        · exact h
        all_goals cases eq
    refine getTag_inline_of_hit d hGetTagRes hTarget hit fun f atF => ?_
    have hImpPrep : ∃ i ∈ (prepare art.source).imports, i.key = .runtime .getTag := by
      unfold prepare; dsimp only; split
      · exact ⟨srcImp, Array.mem_of_getElem? hSrc, hKey⟩
      · exact ⟨_, Array.mem_map_of_mem (Array.mem_of_getElem? hSrc), by simp [hKey]; rfl⟩
    exact hCleanPrep hImpPrep f (Array.mem_of_getElem? atF)
  · -- 2. `.isShared`
    have hRes : Resolved IsShareds IsShared art.linked c ρ :=
      resolved.pick (fun o ho => .inl (.inr (.inl ho))) fun o p f ho hM => by
        subst ho
        rcases hM with (⟨eq, _⟩ | h | ⟨_, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, eq, _⟩ |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩) |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩
        · cases eq
        · exact h
        all_goals cases eq
    obtain ⟨i, f, h, rfl, ⟨_, rfl, _⟩, hAt, hMov⟩ :=
      singleHit hRes rfl (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)
    exact CoreOpSpec.isShared (helperAt_of_moved_still hAt hMov isShared_still)
  · -- 3. `.objectProj`
    have hRes : Resolved ObjectProjs IsObjectProj art.linked c ρ :=
      resolved.pick (fun o ho => .inl (.inr (.inr (.inl ho)))) fun o p f ho hM => by
        obtain ⟨_, _, rfl⟩ := ho
        rcases hM with (⟨eq, _⟩ | ⟨eq, _⟩ | h | ⟨_, _, _, eq, _⟩ | ⟨_, eq, _⟩ |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩) |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩
        · cases eq
        · cases eq
        · exact h
        all_goals cases eq
    obtain ⟨i, f, h, rfl, ⟨idx', res', hEq, hFn, _⟩, hAt, hMov⟩ :=
      singleHit hRes ⟨idx, res, rfl⟩ (by rintro _ _ ⟨_, _, _, _, rfl⟩; rfl)
    cases hEq
    exact CoreOpSpec.objectProj hFn
      (helperAt_of_moved_still hAt hMov (objectProj_facts hFn).2.2.2.2.1)
  · -- 4. `.scalarProj` (runtime + float)
    have hRes : Resolved ScalarProjs IsScalarProj art.linked c ρ :=
      resolved.pick (fun o ho => .inl (.inr (.inr (.inr (.inl ho))))) fun o p f ho hM => by
        obtain ⟨_, _, _, rfl⟩ := ho
        rcases hM with (⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, _, eq, _⟩ | h | ⟨_, eq, _⟩ |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩) |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩
        · cases eq
        · cases eq
        · cases eq
        · exact h
        all_goals cases eq
    obtain ⟨i, f, h, rfl, ⟨w', off', k', hEq, hFn, _⟩, hAt, hMov⟩ :=
      singleHit hRes ⟨w, off, k, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, rfl⟩; rfl)
    cases hEq
    rcases hFn with hSc | ⟨rfl, hFl⟩
    · exact CoreOpSpec.scalarProj hSc
        (helperAt_of_moved_still hAt hMov (scalarProj_facts hSc).2.2.2.2.1)
    · exact CoreOpSpec.floatScalarProj hFl
        (helperAt_of_moved_still hAt hMov (floatScalarProj_facts hFl).2.2.2.2.1)
  · -- 5. `.unbox` (all 7 `BoxedScalarKind`s)
    have hRes : Resolved Unboxes IsUnbox art.linked c ρ :=
      resolved.pick (fun o ho => .inl (.inr (.inr (.inr (.inr (.inl ho)))))) fun o p f ho hM => by
        obtain ⟨_, rfl⟩ := ho
        rcases hM with (⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | h |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩) |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · exact h
        all_goals cases eq
    obtain ⟨i, f, h, rfl, ⟨bk, hEq, rfl, _⟩, hAt, hMov⟩ :=
      singleHit hRes ⟨k, rfl⟩ (by rintro _ _ ⟨_, _, _, rfl⟩; rfl)
    cases hEq
    exact CoreOpSpec.unbox (helperAt_of_moved_still hAt hMov (unbox_still bk))
  · -- 6. `.objectSet`
    have hRes : Resolved ObjectSets IsObjectSet art.linked c ρ :=
      resolved.pick (fun o ho => .inl (.inr (.inr (.inr (.inr (.inr (.inl ho))))))) fun o p f ho hM => by
        obtain ⟨_, _, rfl⟩ := ho
        rcases hM with (⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, eq, _⟩ |
          h | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩) |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · exact h
        all_goals cases eq
    obtain ⟨i, f, h, rfl, ⟨ord, idx', fld', hEq, hFn, _⟩, hAt, hMov⟩ :=
      singleHit hRes ⟨idx, fld, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, rfl⟩; rfl)
    cases hEq
    exact CoreOpSpec.objectSet hFn
      (helperAt_of_moved_still hAt hMov (objectSet_facts hFn).2.2.2.2.2.1)
  · -- 7. `.scalarSet`
    have hRes : Resolved ScalarSets IsScalarSet art.linked c ρ :=
      resolved.pick (fun o ho => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ho)))))))) fun o p f ho hM => by
        obtain ⟨_, _, _, rfl⟩ := ho
        rcases hM with (⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, eq, _⟩ |
          ⟨_, _, _, eq, _⟩ | h | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩) |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · exact h
        all_goals cases eq
    obtain ⟨i, f, h, rfl, ⟨ord, w', off', fld', hEq, hFn, _⟩, hAt, hMov⟩ :=
      singleHit hRes ⟨w, off, fld, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, _, rfl⟩; rfl)
    cases hEq
    exact CoreOpSpec.scalarSet hFn
      (helperAt_of_moved_still hAt hMov (scalarSet_facts hFn).2.2.2.2.2.1)
  · -- 8. `.setTag`
    have hRes : Resolved SetTags IsSetTag art.linked c ρ :=
      resolved.pick (fun o ho => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ho))))))))) fun o p f ho hM => by
        obtain ⟨_, rfl⟩ := ho
        rcases hM with (⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, eq, _⟩ |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | h | ⟨_, eq, _⟩) |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · exact h
        all_goals cases eq
    obtain ⟨i, f, h, rfl, ⟨ord, tag', hEq, hFn, _⟩, hAt, hMov⟩ :=
      singleHit hRes ⟨tag, rfl⟩ (by rintro _ _ ⟨_, _, _, _, rfl⟩; rfl)
    cases hEq
    exact CoreOpSpec.setTag hFn
      (helperAt_of_moved_still hAt hMov (tagSetter_facts hFn).2.2.2.2.2.1)
  · -- 9. `.delete` (unconditionally `recycle = true`!)
    have hRes : Resolved DeletesRecycled IsDelete art.linked c ρ :=
      resolved.pick (fun o ho => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ho))))))))) fun o p f ho hM => by
        subst ho
        rcases hM with (⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, eq, _⟩ |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ | h) |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · exact h
        all_goals cases eq
    obtain ⟨i, f, h, rfl, ⟨ord, _, rfl, _⟩, hAt, hMov⟩ :=
      singleHit hRes rfl (by rintro _ _ ⟨_, _, _, rfl⟩; rfl)
    exact CoreOpSpec.delete (helperAt_of_moved_still hAt hMov (delete_still ord true))
  · -- 10. `.inc`
    have hRes : Resolved Increments IsIncrement art.linked c ρ :=
      resolved.pick (fun o ho => .inr (.inl ho)) fun o p f ho hM => by
        obtain ⟨_, _, rfl⟩ := ho
        rcases hM with (⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, eq, _⟩ |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩) |
          h | ⟨_, _, _, eq, _⟩
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · exact h
        · cases eq
    obtain ⟨i, f, h, rfl, ⟨ord, amt', chk', hEq, hFn, _⟩, hAt, hMov⟩ :=
      singleHit hRes ⟨amt, chk, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, rfl⟩; rfl)
    cases hEq
    exact CoreOpSpec.inc hFn (helperAt_of_moved_still hAt hMov (increment_still_body hFn))
  · -- 11. `.dec 1`
    have hRes : Resolved Decrements IsDecrement art.linked c ρ :=
      resolved.pick (fun o ho => .inr (.inr ho)) fun o p f ho hM => by
        obtain ⟨_, _, rfl⟩ := ho
        rcases hM with (⟨eq, _⟩ | ⟨eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, _, eq, _⟩ | ⟨_, eq, _⟩ |
          ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, eq, _⟩) |
          ⟨_, _, _, eq, _⟩ | h
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · cases eq
        · exact h
    obtain ⟨i, f, h, rfl, ⟨ord, chk', kn', hEq, hFn, _⟩, hAt, hMov⟩ :=
      singleHit hRes ⟨chk, kn, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, rfl⟩; rfl)
    cases hEq
    exact CoreOpSpec.dec hFn (helperAt_of_moved_still hAt hMov (decrement_still hFn))

end CoreOpSpecBridge

/-! ## 4. Unconditional 3-clause `MeetsContract binaryModel` for non-allocating core ops -/

section ContractTheorems

private theorem prepare_nonAllocatingOps {m : Fir.Wasm.Module}
    (h : ∀ i ∈ m.imports, ∃ op, i.key = .runtime op ∧ NonAllocatingOps op) :
    ∀ i ∈ (prepare m).imports, ∃ op, i.key = .runtime op ∧ NonAllocatingOps op := by
  unfold prepare; dsimp only; split
  · exact h
  · intro i mem
    simp only [rewrite] at mem
    obtain ⟨j, memJ, rfl⟩ := Array.mem_map.mp mem
    obtain ⟨op, key, hOp⟩ := h j memJ
    rw [key]
    exact ⟨op, by simp [nonAllocating_operation_fixed _ hOp], hOp⟩

private theorem noCheckedDec_prepare {m : Fir.Wasm.Module}
    (h : ∀ f ∈ m.functions, FirTalos.Linker.NoCheckedDec f.body) :
    ∀ f ∈ (prepare m).functions, FirTalos.Linker.NoCheckedDec f.body := by
  unfold prepare; dsimp only; split
  · exact h
  · intro f mem
    simp only [rewrite] at mem
    obtain ⟨g, memG, rfl⟩ := Array.mem_map.mp mem
    exact noCheckedDec_bnInstructions _ g.body (h g memG)

/-- **Full 3-clause `MeetsContract binaryModel` for regular non-void programs using any
combination of the 11 non-allocating core `RuntimeOp`s** (ZERO `Layout`, ZERO `CoreOpSpec`,
ZERO `ResidentOperations` hypotheses!). -/
theorem binaryMeetsContract_regular_nonAllocating
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∃ op, i.key = .runtime op ∧ NonAllocatingOps op)
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f)
    (getTagClean : NoReservedGetTagLocals artifact.artifact.source)
    (regular : (mod.metaOf entry).initClass = .regular)
    (result : (artifact.abi : HostedAbi).results ≠ []) :
    MeetsContract binaryModel artifact src tgt := by
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have rt : RuntimeOnly artifact.artifact.source := fun i hi =>
    let ⟨op, hKey, _⟩ := ops i hi
    ⟨op, hKey⟩
  obtain ⟨dRep, hLinked⟩ := FirTalos.Linker.compiled_link ok
  have hOrd : OrderedNoPreRelease
      (ResidentLinker.closedApplicationAvailablePolicy (prepare artifact.artifact.source)
        (entries.map Fir.Wasm.Symbol.binaryName)).steps := by
    unfold ResidentLinker.closedApplicationAvailablePolicy
    exact available_order_noPreRelease _
  obtain ⟨pMod, s, install, front, c, ρ, shape, resolved⟩ :=
    link_nonAllocating_recycled rfl hOrd hLinked
  have rtPrep : RuntimeOnly (prepare artifact.artifact.source) :=
    FirTalos.Linker.prepare_runtimeOnly rt
  have ⟨_, _, _, rtP⟩ := FirTalos.Linker.installed_of_runtimeOnly rtPrep install
  have hUnchRef : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction
        (ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy artifact.artifact entries).steps pMod) f) =
      ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy artifact.artifact entries).steps pMod) f := by
    intro f memF
    rw [RuntimeDecrementBridge.refineFunctionLocals_eq_self_of_no_refinement _
      (RuntimeDecrementBridge.availableCallSiteRewrites_no_refinement_of_runtimeOnly rtP _)]
    exact unchanged f memF
  have hFalls : ∀ op, (∃ i ∈ (prepare artifact.artifact.source).imports, i.key = .runtime op) →
      Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
    rintro op ⟨imp, hImpMem, hKey⟩
    obtain ⟨op', hKey', hNonAlloc⟩ := prepare_nonAllocatingOps ops imp hImpMem
    rw [hKey] at hKey'
    cases hKey'
    exact nonAllocatingRecycled_falls resolved hNonAlloc
  have layout : Layout (prepare artifact.artifact.source) artifact.artifact.linked c ρ :=
    FirTalos.Linker.layout_of_runtime_shape ok empty rt install front shape hUnchRef hFalls
  obtain ⟨hClosed, hMem, _, hEnc⟩ :=
    Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ ok
  obtain ⟨rows, decoded, hDec⟩ := decodes_of_encoded hClosed hMem hEnc
    (Fir.Compiler.Contract.compileBinary_size_le
      (Fir.Compiler.Contract.compileBinary_eq_ok_iff.mpr ⟨_, ok, rfl⟩))
  exact binaryMeetsContract_regular_core artifact h accepted empty rt layout regular result
    fun j l srcImp op q hit hSrc hKey => by
      obtain ⟨op', hKey', hNonAlloc⟩ := ops srcImp (Array.mem_of_getElem? hSrc)
      rw [hKey] at hKey'
      cases hKey'
      exact coreOpSpec_of_nonAllocating_hit hDec rt resolved hit hSrc hKey hNonAlloc getTagClean

/-- Specialization of `binaryMeetsContract_regular_nonAllocating` discharging `unchanged`
from `NoCheckedDec` on `artifact.artifact.source.functions`. -/
theorem binaryMeetsContract_regular_nonAllocating_noCheckedDec
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports, ∃ op, i.key = .runtime op ∧ NonAllocatingOps op)
    (noDec : ∀ f ∈ artifact.artifact.source.functions, FirTalos.Linker.NoCheckedDec f.body)
    (getTagClean : NoReservedGetTagLocals artifact.artifact.source)
    (regular : (mod.metaOf entry).initClass = .regular)
    (result : (artifact.abi : HostedAbi).results ≠ []) :
    MeetsContract binaryModel artifact src tgt :=
  binaryMeetsContract_regular_nonAllocating artifact h accepted empty ops
    (fun f hf => FirTalos.Linker.specializeCheckedDecrementFunction_of_noCheckedDec f
      (noCheckedDec_prepare noDec f hf))
    getTagClean regular result

/-- Completely unconditional 3-clause `MeetsContract binaryModel` for regular non-void programs
using any of the 10 non-`.getTag` non-allocating core `RuntimeOp`s (ZERO `NoReservedGetTagLocals`
hypothesis needed!). -/
theorem binaryMeetsContract_regular_nonAllocating_noGetTag
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧ NonAllocatingOps op ∧ op ≠ .getTag)
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f)
    (regular : (mod.metaOf entry).initClass = .regular)
    (result : (artifact.abi : HostedAbi).results ≠ []) :
    MeetsContract binaryModel artifact src tgt :=
  binaryMeetsContract_regular_nonAllocating artifact h accepted empty
    (fun i hi => let ⟨op, hKey, hOp, _⟩ := ops i hi; ⟨op, hKey, hOp⟩)
    unchanged
    (noReservedGetTagLocals_of_no_getTag fun i hi hEq =>
      let ⟨op, hKey, _, hNe⟩ := ops i hi
      hNe (by rw [hKey] at hEq; cases hEq; rfl))
    regular result

end ContractTheorems

end FirTalos.Binary.NonAllocatingCoreContract

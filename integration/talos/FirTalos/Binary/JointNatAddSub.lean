import FirTalos.Binary.LinkerCall
import FirTalos.Binary.JointReleased
import FirTalos.Binary.JointNumberCodeHas
import FirTalos.Binary.JointStringPosRaw
import FirTalos.Binary.JointArrayRead
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.LinkerNatAddSubAlloc
import FirTalos.Binary.JointNatAddSub.Ship
import FirTalos.Binary.JointNatAddSub.OperationAdd
import FirTalos.Binary.JointNatAddSub.OperationSub

/-!
# Allocating Joint-Table Entries for `Nat.add` and `Nat.sub` over `tableHostIn`

Constructs the first complete allocating `HelperEntry tablePrimitives tableHostIn`
entries (with ZERO argument conditions in `covers`), covering both observing and
bounded execution modes (`JointTable.Mode`) across immediate fast paths, released-block
reuse, frontier bump allocation, and marked OOM:

1. **`natAddEntry : HelperEntry tablePrimitives tableHostIn`**:
   - `covers`: `Joint.Add.Typed` (`n = ``Nat.add ∧ TwoObjects m n`).
   - `served`: reuses `Joint.Add.served` from `JointReleased.lean`.
   - `installed` / `reserved` / `names` / `ordinary` / `free` / `falls`: reuses
     `JointNumberSteps.Number.final_natAdd` and `JointNumberCodeHas.NumberArith.natAdd_free_and_rooted`.
   - `operates`: decodes the inline `natAddCallSiteRewriteFor` fast path (both-immediate
     no-overflow boxing in zero calls, and both-immediate overflow or heap fallback to
     `ResidentBigNumeric.natAddFunction`), ships all transitive helpers (`allocateFunction g`,
     `oomTrapFunction g`, `ResidentNumeric.{allocateOneLimb, makeNatural, naturalSum}`, and
     `ResidentBigNumeric` add helpers) from `compileBinaryArtifact`, derives canonical
     `NaturalRep` + `LiveNaturalBlock` unconditionally from `MemRel true` via
     `Numbers.natural_admission`, and connects `LinkerNatAddSubAlloc.natAdd_allocating_refines`
     to `tableHostIn` in both observing and bounded `Mode` runs.
2. **`natSubEntry : HelperEntry tablePrimitives tableHostIn`**:
   - `covers`: `Sub.Typed` (`n = ``Nat.sub ∧ TwoObjects m n`).
   - `served`: `Sub.served` via `Served.released` + `two_total`.
   - `installed` / `reserved` / `names` / `ordinary` / `free` / `falls`: reuses
     `JointNumberSteps.Number.final_natSub` and `JointNumberCodeHas.NumberArith.natSub_free_and_rooted`.
   - `operates`: decodes the inline `natSubCallSiteRewriteFor` fast path (both-immediate
     saturating subtraction in zero calls, and heap fallback to `ResidentBigNumeric.natSubFunction`)
     and connects `LinkerNatAddSubAlloc.natSub_allocating_refines` to `tableHostIn`.
3. **Combined entries over `tableHostIn`**:
   - `entry := natAddEntry.union natSubEntry`
   - `all : HelperEntry tablePrimitives tableHostIn`: unified entry combining ALL 6
     table families over `tableHostIn`:
     `Fixed` ∪ `Decision` ∪ `ArrayRead` (`size`, `usize`, `ugetBorrowed`, `uget`) ∪
     `StringRead` (`compare`, `decEq`, `decidableLT`) ∪ `StringPosRaw` (`get`, `isValid`) ∪
     `NatAddSub` (`Nat.add`, `Nat.sub`).
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatAddSub

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.HelperExports FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.NatDecision
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps
  prune_shape place)

open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyStepsPlanned applyPersistentPlan
  isTailCallStep requiresMaterializedBodies helperTailCalls callSiteRewritesForStep)
open Fir.Wasm.Emit.ResidentLinker (sourceTailCalls)
open private natAddCallSiteBody natSubCallSiteBody boxImmediatePayload inlineAddLeftLocal
  inlineAddRightLocal inlineAddPayloadLocal inlineAddResultLocal inlineSubLeftLocal
  inlineSubRightLocal inlineSubResultLocal
  from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (natAddCallSiteRewriteFor natSubCallSiteRewriteFor)
open private trapWhenTrue requireAligned pagesForEnd from Fir.Wasm.Emit.ResidentAllocator
open Fir.Wasm.Emit.ResidentAllocator (reuseSearchBody oomWhenTrue validateCandidateBody bucketAddressBody)
open private array_to_two allLent_of_all_borrow findFVar_ne_of_ne
  from FirTalos.Binary.NatDecisionContract
open private findFVar_bounds findFVar_ge_of_not_mem_prefix
  from FirTalos.Binary.NonAllocatingCoreContract
open private target_of_external_slot from FirTalos.Binary.ExternalImport
open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead

/-! ## Section 4: `natAddEntry`, `natSubEntry`, `entry`, and Unified `all` over `tableHostIn` -/

private theorem natAddCallSiteBody_still (ρ : Nat → Nat) :
    Linker.regl ρ (natAddCallSiteBody (ResidentBigNumeric.externalName `Nat.add)) =
      natAddCallSiteBody (ResidentBigNumeric.externalName `Nat.add) := by
  simp [natAddCallSiteBody, ResidentBigNumeric.immediateNaturalPayload, boxImmediatePayload,
    Linker.regl, Linker.reglOne]

private theorem natSubCallSiteBody_still (ρ : Nat → Nat) :
    Linker.regl ρ (natSubCallSiteBody (ResidentBigNumeric.externalName `Nat.sub)) =
      natSubCallSiteBody (ResidentBigNumeric.externalName `Nat.sub) := by
  simp [natSubCallSiteBody, Linker.regl, Linker.reglOne]

/-- **Complete allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.add`!**
Zero argument conditions in `covers`; covers both observing and bounded runs. -/
noncomputable def natAddEntry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ Add.Typed m n
  owns t := ∃ n, t = .declaration n ∧ n = ``Nat.add
  owned := fun ⟨n, eq, h⟩ => ⟨n, eq, h.1⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ n = ``Nat.add ∧
    (n = ``Nat.add ∧ f = ResidentBigNumeric.natAddFunction) ∧
    p = (natAddCallSiteRewriteFor `Nat.add (ResidentBigNumeric.externalName `Nat.add)).body ∧
    fs = [f]
  scratch := natAddScratch
  reserved := natAddReserved
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; exact NumberArith.natArith_names (.inl rfl)
  ordinary := by
    rintro m n d attr ⟨_, eq, rfl, d', attr', found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨_, _, _, _, ⟨_, rfl⟩, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact NumberArith.natAdd_free_and_rooted.1
  falls := by
    rintro _ _ _ _ ⟨_, _, _, _, _, rfl, _⟩
    exact NumberArith.natArith_falls (.inl rfl)
  served := {
    total := by rintro _ _ _ _ _ _ _ w p ⟨_, eq, t⟩; cases eq; exact Add.served.total w p t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ p ⟨_, eq, t⟩; cases eq; exact Add.served.related p t }
  installed := natAddCode.installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made _ clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.add := by
      have eq : targetOf art.source row = .declaration ``Nat.add := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration ``Nat.add := eq
    rw [teq] at made clean
    obtain ⟨_, _, _, _, _, hTarget, _⟩ := made
    have srcAtArt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨op, hHostAt, hOpName, hNotPanic, hPriv, hOpParams, hPLen, hRLen⟩ :=
      natArith_external_host site.program.accepted site.compiled hTwo site.program.priv
        site.imports.same site.resolved orig at_ key
    obtain ⟨f, gf, t0, L, atF, memG, placed, hCallS, calls, hCode⟩ := hit
    have extAt : FirTalos.findImportTarget? before (.declaration ``Nat.add) = some l := by
      have pAt := compiled_prepared_external_import_index site.compiled srcAtArt key
      unfold FirTalos.findImportTarget? at pAt ⊢; rw [site.imports.base]; exact pAt
    cases target_of_external_slot extAt hCallS
    rw [hTarget] at hCode
    dsimp only [natAddCallSiteRewriteFor] at hCode
    rw [natAddCallSiteBody_still ρ] at hCode
    obtain ⟨leftIdx, rightIdx, payIdx, resIdx, i, hL, hR, hPay, hRes, hCallIdx, hNeLR, hNePL, hNePR, rfl⟩ :=
      instructions_natAddCallSite_decode hCode
    obtain ⟨kFn, _, _, memFn, nameEq, _, _⟩ := decoded_func_of_callIndex site.bytes hCallIdx
    obtain ⟨inst, hIdxInst⟩ := natAddInstalled_of_decoded site.compiled site.bytes site.frontier ⟨kFn, memFn, nameEq⟩
    cases Option.some.inj (hCallIdx.symm.trans hIdxInst)
    obtain ⟨_, _, _, hFindG⟩ := Linker.find_name site.bytes.valid memG
    rw [placed.name] at hFindG
    have hShape : (Linker.table before art.linked c ρ).shape j =
        ⟨f.params.size + f.locals.size, gf.locals.size - f.locals.size⟩ := by
      simp [Linker.table, atF, hFindG]
    obtain ⟨extra, hExtra⟩ := placed.locals
    have hLocGe : f.locals.size ≤ gf.locals.size := by
      have hLen := congrArg List.length hExtra
      simp only [Linker.slots, List.length_map, List.length_append, Array.length_toList] at hLen
      omega
    have hPrefixEq : (gf.params.toList ++ gf.locals.toList).map (·.1) =
        (f.params.toList ++ f.locals.toList).map (·.1) ++ extra.map (·.1) := by
      have hMap := congrArg (List.map (·.1)) hExtra
      simp only [Linker.slots, List.map_append, List.map_map, Function.comp_def] at hMap
      rw [List.map_append, List.map_append, placed.params, hMap, List.append_assoc]
    have hCleanF := clean f (Array.mem_of_getElem? atF) calls
    have hNoV : ∀ v ∈ natAddScratch (.declaration ``Nat.add),
        ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ v := fun v hv e he =>
      (List.mem_append.mp he).elim
        (fun h => fun eq => hCleanF.1 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
        (fun h => fun eq => hCleanF.2 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
    have hLeftGe : f.params.size + f.locals.size ≤ leftIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineAddLeftLocal (by simp [natAddScratch])) hL
    have hRightGe : f.params.size + f.locals.size ≤ rightIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineAddRightLocal (by simp [natAddScratch])) hR
    have hPayGe : f.params.size + f.locals.size ≤ payIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineAddPayloadLocal (by simp [natAddScratch])) hPay
    have hResGe : f.params.size + f.locals.size ≤ resIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineAddResultLocal (by simp [natAddScratch])) hRes
    have hLeftLt : leftIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hL
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hRightLt : rightIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hR
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hPayLt : payIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hPay
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hResLt : resIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hRes
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    rw [hShape]
    exact operation_natAdd_inline site.program hTwo store mode (translated_emitted site.bytes) inst
      at_ hPLen hRLen hHostAt hOpName hNotPanic hPriv hOpParams
      hLeftGe (by dsimp only; omega) hRightGe (by dsimp only; omega)
      hPayGe (by dsimp only; omega) hResGe (by dsimp only; omega) hNeLR hNePL hNePR

/-- **Complete allocating `HelperEntry tablePrimitives tableHostIn` for `Nat.sub`!**
Zero argument conditions in `covers`; covers both observing and bounded runs. -/
noncomputable def natSubEntry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ Sub.Typed m n
  owns t := ∃ n, t = .declaration n ∧ n = ``Nat.sub
  owned := fun ⟨n, eq, h⟩ => ⟨n, eq, h.1⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ n = ``Nat.sub ∧
    (n = ``Nat.sub ∧ f = ResidentBigNumeric.natSubFunction) ∧
    p = (natSubCallSiteRewriteFor `Nat.sub (ResidentBigNumeric.externalName `Nat.sub)).body ∧
    fs = [f]
  scratch := natSubScratch
  reserved := natSubReserved
  names := by rintro _ _ ⟨_, eq, rfl, _⟩; cases eq; exact NumberArith.natArith_names (.inr rfl)
  ordinary := by
    rintro m n d attr ⟨_, eq, rfl, d', attr', found', ext', notPanic, _⟩ found ext
    cases eq
    cases Option.some.inj (found'.symm.trans found)
    cases (by injection ext'.symm.trans ext : attr' = attr)
    exact notPanic
  free := by
    rintro _ _ _ _ ⟨_, _, _, _, ⟨_, rfl⟩, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact NumberArith.natSub_free_and_rooted.1
  falls := by
    rintro _ _ _ _ ⟨_, _, _, _, _, rfl, _⟩
    exact NumberArith.natArith_falls (.inr rfl)
  served := {
    total := by rintro _ _ _ _ _ _ _ w p ⟨_, eq, t⟩; cases eq; exact Sub.served.total w p t
    related := by rintro _ _ _ _ _ _ _ _ _ _ _ p ⟨_, eq, t⟩; cases eq; exact Sub.served.related p t }
  installed := natSubCode.installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made _ clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, rfl, hTwo⟩ := covered
    have key : row.key = .external ``Nat.sub := by
      have eq : targetOf art.source row = .declaration ``Nat.sub := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration ``Nat.sub := eq
    rw [teq] at made clean
    obtain ⟨_, _, _, _, _, hTarget, _⟩ := made
    have srcAtArt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨op, hHostAt, hOpName, hNotPanic, hPriv, hOpParams, hPLen, hRLen⟩ :=
      natArith_external_host site.program.accepted site.compiled hTwo site.program.priv
        site.imports.same site.resolved orig at_ key
    obtain ⟨f, gf, t0, L, atF, memG, placed, hCallS, calls, hCode⟩ := hit
    have extAt : FirTalos.findImportTarget? before (.declaration ``Nat.sub) = some l := by
      have pAt := compiled_prepared_external_import_index site.compiled srcAtArt key
      unfold FirTalos.findImportTarget? at pAt ⊢; rw [site.imports.base]; exact pAt
    cases target_of_external_slot extAt hCallS
    rw [hTarget] at hCode
    dsimp only [natSubCallSiteRewriteFor] at hCode
    rw [natSubCallSiteBody_still ρ] at hCode
    obtain ⟨leftIdx, rightIdx, resIdx, i, hL, hR, hRes, hCallIdx, hNeLR, rfl⟩ :=
      instructions_natSubCallSite_decode hCode
    obtain ⟨kFn, _, _, memFn, nameEq, _, _⟩ := decoded_func_of_callIndex site.bytes hCallIdx
    obtain ⟨inst, hIdxInst⟩ := natSubInstalled_of_decoded site.compiled site.bytes site.frontier ⟨kFn, memFn, nameEq⟩
    cases Option.some.inj (hCallIdx.symm.trans hIdxInst)
    obtain ⟨_, _, _, hFindG⟩ := Linker.find_name site.bytes.valid memG
    rw [placed.name] at hFindG
    have hShape : (Linker.table before art.linked c ρ).shape j =
        ⟨f.params.size + f.locals.size, gf.locals.size - f.locals.size⟩ := by
      simp [Linker.table, atF, hFindG]
    obtain ⟨extra, hExtra⟩ := placed.locals
    have hLocGe : f.locals.size ≤ gf.locals.size := by
      have hLen := congrArg List.length hExtra
      simp only [Linker.slots, List.length_map, List.length_append, Array.length_toList] at hLen
      omega
    have hPrefixEq : (gf.params.toList ++ gf.locals.toList).map (·.1) =
        (f.params.toList ++ f.locals.toList).map (·.1) ++ extra.map (·.1) := by
      have hMap := congrArg (List.map (·.1)) hExtra
      simp only [Linker.slots, List.map_append, List.map_map, Function.comp_def] at hMap
      rw [List.map_append, List.map_append, placed.params, hMap, List.append_assoc]
    have hCleanF := clean f (Array.mem_of_getElem? atF) calls
    have hNoV : ∀ v ∈ natSubScratch (.declaration ``Nat.sub),
        ∀ e ∈ f.params.toList ++ f.locals.toList, e.1 ≠ v := fun v hv e he =>
      (List.mem_append.mp he).elim
        (fun h => fun eq => hCleanF.1 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
        (fun h => fun eq => hCleanF.2 e (Array.mem_toList_iff.mp h) (eq ▸ hv))
    have hLeftGe : f.params.size + f.locals.size ≤ leftIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineSubLeftLocal (by simp [natSubScratch])) hL
    have hRightGe : f.params.size + f.locals.size ≤ rightIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineSubRightLocal (by simp [natSubScratch])) hR
    have hResGe : f.params.size + f.locals.size ≤ resIdx := by
      simpa using findFVar_ge_of_not_mem_prefix _ _ _ _ _ hPrefixEq
        (hNoV inlineSubResultLocal (by simp [natSubScratch])) hRes
    have hLeftLt : leftIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hL
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hRightLt : rightIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hR
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    have hResLt : resIdx < f.params.size + gf.locals.size := by
      have := findFVar_bounds _ _ _ hRes
      rw [List.length_append, Array.length_toList, Array.length_toList, placed.params] at this; exact this
    rw [hShape]
    exact operation_natSub_inline site.program hTwo store mode (translated_emitted site.bytes) inst
      at_ hPLen hRLen hHostAt hOpName hNotPanic hPriv hOpParams
      hLeftGe (by dsimp only; omega) hRightGe (by dsimp only; omega)
      hResGe (by dsimp only; omega) hNeLR

/-- Combined allocating entry for `Nat.add` and `Nat.sub` over `tableHostIn`. -/
noncomputable def entry : HelperEntry tablePrimitives tableHostIn :=
  natAddEntry.union natSubEntry (by
    rintro _ ⟨_, rfl, rfl⟩ ⟨_, eq, h⟩
    cases eq; exact absurd h (by decide))

/-! ### Lifting non-allocating families to `tableHostIn` and forming the unified `all` entry -/

/-- All four `Array` read entries (`size`, `usize`, `ugetBorrowed`, `uget`) lifted to `tableHostIn`. -/
noncomputable def arrayReadReleased : HelperEntry tablePrimitives tableHostIn :=
  ArrayRead.entry.released
    (by
      intro m t h
      rcases h with ((⟨n, eq, _⟩ | ⟨n, eq, _⟩) | ⟨n, eq, _⟩) | ⟨n, eq, _⟩ <;> exact ⟨n, eq⟩)
    (by
      intro m entry q h w p cov wf typed live
      rcases cov with ((⟨_, eq, t⟩ | ⟨_, eq, t⟩) | ⟨_, eq, t⟩) | ⟨_, eq, t⟩
      · cases eq; exact .inl (by rw [t.1]; rfl)
      · cases eq; exact .inl (by rw [t.1]; rfl)
      · cases eq; exact .inl (by rw [t.1]; rfl)
      · cases eq; exact .inl (by rw [t.1]; rfl))

/-- `String.{compare, decEq, decidableLT}` lifted to `tableHostIn`. -/
noncomputable def stringCmpReleased : HelperEntry tablePrimitives tableHostIn :=
  StringRead.stringCmpEntry.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun w p ⟨_, eq, t⟩ wf typed live => by
      cases eq
      obtain ⟨_, hAll⟩ := StringRead.stringCmp_answers p t wf typed live
      exact .inr ⟨_, (hAll w).1⟩)

/-- `String.Pos.Raw.{get, isValid}` lifted to `tableHostIn`. -/
noncomputable def stringPosRawReleased : HelperEntry tablePrimitives tableHostIn :=
  StringPosRaw.entry.released
    (fun ⟨n, eq, _⟩ => ⟨n, eq⟩)
    (fun w p ⟨_, eq, t⟩ wf typed live => by
      cases eq
      obtain ⟨_, eqM, _⟩ := StringPosRaw.answers p t wf typed live w
      exact .inr ⟨_, eqM⟩)

/-- **Unified `HelperEntry tablePrimitives tableHostIn`** combining ALL 6 proved families:
1. `Fixed` (fixed-width arithmetic/bitwise/comparison/shifts)
2. `Decision` (`Nat.{decEq, decLt, decLe}`, `Int.{decEq, decLt, decLe}`)
3. `ArrayRead` (`Array.{size, usize, ugetBorrowed, uget}`)
4. `StringRead` (`String.{compare, decEq, decidableLT}`)
5. `StringPosRaw` (`String.Pos.Raw.{get, isValid}`)
6. `NatAddSub` (`Nat.add`, `Nat.sub` — full arbitrary-precision allocating!) -/
noncomputable def all : HelperEntry tablePrimitives tableHostIn :=
  ((((Fixed.released.union Decision.released (by
      rintro _ ⟨n, rfl, supp⟩ ⟨_, eq, dec⟩
      cases eq
      have hP := supp.1
      unfold LinkerFixedWidth.PureFixedWidthExt at hP
      revert hP
      rcases dec with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases k <;> decide +kernel)).union
    arrayReadReleased (by
      intro t h1 h2
      rcases h1 with ⟨n, rfl, supp⟩ | ⟨n, rfl, dec⟩
      · rcases h2 with ((⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩) | ⟨_, eq, rfl⟩) | h
        · cases eq; exact absurd (Fixed.not_read supp.1) (by decide)
        · cases eq; exact absurd (Fixed.not_read supp.1) (by decide)
        · cases eq; exact absurd (Fixed.not_read supp.1) (by decide)
        · cases h; exact absurd (Fixed.not_read supp.1) (by decide)
      · rcases h2 with ((⟨_, eq, rfl⟩ | ⟨_, eq, rfl⟩) | ⟨_, eq, rfl⟩) | h
        · cases eq; exact absurd (Decision.not_read dec) (by decide)
        · cases eq; exact absurd (Decision.not_read dec) (by decide)
        · cases eq; exact absurd (Decision.not_read dec) (by decide)
        · cases h; exact absurd (Decision.not_read dec) (by decide))).union
    stringCmpReleased (by
      intro t h1 ⟨m, hEq, hStr⟩
      subst hEq
      rcases h1 with (⟨n, eq, supp⟩ | ⟨n, eq, dec⟩) | (((⟨n, eq, rfl⟩ | ⟨n, eq, rfl⟩) | ⟨n, eq, rfl⟩) | h)
      · cases eq
        have hP := supp.1
        unfold LinkerFixedWidth.PureFixedWidthExt at hP
        revert hP
        rcases hStr with rfl | rfl | rfl <;> decide +kernel
      · cases eq
        rcases dec with ⟨k, hK⟩ | ⟨k, hK⟩ <;> cases k <;> rcases hStr with rfl | rfl | rfl <;>
          exact absurd hK (by decide)
      · cases eq; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide)
      · cases h; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide))).union
    stringPosRawReleased (by
      intro t h1 ⟨m, hEq, hPos⟩
      subst hEq
      rcases h1 with ((⟨n, eq, supp⟩ | ⟨n, eq, dec⟩) | (((⟨n, eq, rfl⟩ | ⟨n, eq, rfl⟩) | ⟨n, eq, rfl⟩) | h)) | ⟨n, eq, hStr⟩
      · cases eq
        have hP := supp.1
        unfold LinkerFixedWidth.PureFixedWidthExt at hP
        revert hP
        rcases hPos with rfl | rfl <;> decide +kernel
      · cases eq
        rcases dec with ⟨k, hK⟩ | ⟨k, hK⟩ <;> cases k <;> rcases hPos with rfl | rfl <;>
          exact absurd hK (by decide)
      · cases eq; rcases hPos with hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hPos with hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hPos with hE | hE <;> exact absurd hE (by decide)
      · cases h; rcases hPos with hE | hE <;> exact absurd hE (by decide)
      · cases eq; rcases hStr with rfl | rfl | rfl <;> rcases hPos with hE | hE <;> exact absurd hE (by decide))).union
    entry (by
      intro t h1 h2
      have hArith : t = .declaration ``Nat.add ∨ t = .declaration ``Nat.sub := by
        rcases h2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact .inl rfl
        · exact .inr rfl
      rcases hArith with rfl | rfl
      all_goals
        rcases h1 with (((⟨n, eq, supp⟩ | ⟨n, eq, dec⟩) | (((⟨n, eq, rfl⟩ | ⟨n, eq, rfl⟩) | ⟨n, eq, rfl⟩) | h)) | ⟨n, eq, hStr⟩) | ⟨n, eq, hPos⟩
        · cases eq; have hP := supp.1; unfold LinkerFixedWidth.PureFixedWidthExt at hP; revert hP; decide +kernel
        · cases eq; rcases dec with ⟨k, hK⟩ | ⟨k, hK⟩ <;> cases k <;> exact absurd hK (by decide)
        · injection eq with hE; exact absurd hE (by decide)
        · injection eq with hE; exact absurd hE (by decide)
        · injection eq with hE; exact absurd hE (by decide)
        · injection h with hE; exact absurd hE (by decide)
        · cases eq; rcases hStr with hE | hE | hE <;> exact absurd hE (by decide)
        · cases eq; rcases hPos with hE | hE <;> exact absurd hE (by decide))

end FirTalos.Linking.Joint.NatAddSub

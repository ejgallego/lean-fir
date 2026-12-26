import FirTalos.Binary.AllocOpsPlaced

/-!
# Placement and closed-module exclusion of `.reset`, `.reuse`, `.usizeProj`, and `.usizeSet`

`ResidentLinker` contains no step that emits, installs, or rewrites
`RuntimeOp.reset`, `RuntimeOp.reuse`, `RuntimeOp.usizeProj`, or
`RuntimeOp.usizeSet` (`IsUnemittedCoreOp`): raw `reset`/`reuse` are already
expanded to `isShared`/`del`/`oset`/`uset`/`sset`/`setTag` before the final
impure LCNF `Spec` boundary (`Fir/LeanIR/Spec/Step.lean`), `ResidentRuntime`
and `ResidentMutation` emit no helpers for `.usizeProj`/`.usizeSet`, and
`ConcreteResolver.reuseStep?` returns `none` for all four.

Consequently:
- Every `ResidentLinker.Step` leaves all four operations untouched
  (`unemittedCore_touches_false`, `unemittedCore_known`,
  `unemittedCore_knownUnder`), so with the empty
  `UnemittedCoreMaker := fun _ _ _ => False`, any
  `Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ` fixes
  `c (.runtime op) = [.call (.runtime op)]` (`unemittedCore_code_eq`) and
  immediately discharges `Layout.falls` (`unemittedCore_falls`).
- In any closed linked module (`out.imports = #[]`), the unchanged call
  `[.call (.runtime op)]` cannot adapt to any Wasm instruction, so:
  1. `(Linker.table s out c ρ).code j k q` is provably empty at every `.reset`,
     `.reuse`, `.usizeProj`, and `.usizeSet` import slot
     (`unemittedCore_code_impossible`, `unemittedCore_compiled_code_impossible`),
     even when an unreachable source function pruned by
     `ResidentDeadCode.pruneToExports` introduced that import in `art.source`;
  2. No surviving placed function `g ∈ out.functions` in a closed linked module
     can originate from a source function calling any of these four operations
     (`unemittedCore_absent_from_closed_placed`).
- `link_all_core_and_unemitted` extends `AllocOpsPlaced.link_all_core` on the
  same `(c, ρ)` to resolve `NonAllocatingOps ∨ AllocatingOps ∨ IsUnemittedCoreOp`
  (19 runtime operations total; 20/23 alongside `cacheSet`, leaving only the 3
  closure operations) simultaneously for drop-in use by `RuntimeOperations.lean`.
-/

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Linker (Code Free Front Placed Falls flows flowsOne)
open private isTailCallStep from Fir.Wasm.Emit.ResidentLinker

/-! ## 1. Operation predicates and empty `Maker` -/

/-- The `.reset objectFields` runtime operation. -/
def IsReset (op : RuntimeOp) : Prop :=
  ∃ objectFields, op = .reset objectFields

/-- The `.reuse info updateHeader fields result` runtime operation. -/
def IsReuse (op : RuntimeOp) : Prop :=
  ∃ info updateHeader fields result, op = .reuse info updateHeader fields result

/-- Raw reset/reuse runtime operations (`.reset` and `.reuse`). -/
def IsResetReuse (op : RuntimeOp) : Prop :=
  IsReset op ∨ IsReuse op

/-- The `.usizeProj index` runtime operation. -/
def IsUSizeProj (op : RuntimeOp) : Prop :=
  ∃ index, op = .usizeProj index

/-- The `.usizeSet index` runtime operation. -/
def IsUSizeSet (op : RuntimeOp) : Prop :=
  ∃ index, op = .usizeSet index

/-- Raw USize-field projection and mutation runtime operations
(`.usizeProj` and `.usizeSet`). -/
def IsUSizeOp (op : RuntimeOp) : Prop :=
  IsUSizeProj op ∨ IsUSizeSet op

/-- All four non-closure core runtime operations that `ResidentLinker` never
emits or rewrites: `.reset`, `.reuse`, `.usizeProj`, and `.usizeSet`. -/
def IsUnemittedCoreOp (op : RuntimeOp) : Prop :=
  IsResetReuse op ∨ IsUSizeOp op

/-- `ResidentLinker` emits no helper for `.reset` or `.reuse`; the maker is
therefore empty. -/
def ResetReuseMaker : Maker := fun _ _ _ => False

/-- `ResidentLinker` emits no helper for any `IsUnemittedCoreOp`; the maker is
therefore empty. -/
abbrev UnemittedCoreMaker : Maker := ResetReuseMaker

/-! ## 2. Step-level invariance (`touches`, `Does`, `Known`, `Caches`, `Free`, `CoreHelper`) -/

/-- No step in `ResidentLinker.Step` touches `.reset`, `.reuse`, `.usizeProj`,
or `.usizeSet`. -/
theorem unemittedCore_touches_false (s : ResidentLinker.Step) {op : RuntimeOp}
    (hOp : IsUnemittedCoreOp op) :
    touches s op = false := by
  rcases hOp with (⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩)
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl

/-- No step in `ResidentLinker.Step` touches `.reset` or `.reuse`. -/
theorem resetReuse_touches_false (s : ResidentLinker.Step) {op : RuntimeOp}
    (hOp : IsResetReuse op) :
    touches s op = false :=
  unemittedCore_touches_false s (.inl hOp)

/-- Every non-tail-call linker step leaves unemitted core probe blocks
unchanged. -/
theorem unemittedCore_does (s : ResidentLinker.Step) (plain : isTailCallStep s = false)
    {op : RuntimeOp} (hOp : IsUnemittedCoreOp op) :
    Does UnemittedCoreMaker op s :=
  Does.other plain (unemittedCore_touches_false s hOp)

/-- Every non-tail-call linker step leaves `.reset` and `.reuse` probe blocks
unchanged. -/
theorem resetReuse_does (s : ResidentLinker.Step) (plain : isTailCallStep s = false)
    {op : RuntimeOp} (hOp : IsResetReuse op) :
    Does ResetReuseMaker op s :=
  unemittedCore_does s plain (.inl hOp)

/-- Every linker step is `Known` for `IsUnemittedCoreOp` with
`UnemittedCoreMaker`. -/
theorem unemittedCore_known (s : ResidentLinker.Step) :
    Known UnemittedCoreMaker IsUnemittedCoreOp s :=
  fun plain _ hOp => unemittedCore_does s plain hOp

/-- Every linker step is `Known` for `IsResetReuse` with `ResetReuseMaker`. -/
theorem resetReuse_known (s : ResidentLinker.Step) :
    Known ResetReuseMaker IsResetReuse s :=
  fun plain _ hOp => resetReuse_does s plain hOp

/-- `KnownUnder` lift for `IsUnemittedCoreOp`. -/
theorem unemittedCore_knownUnder (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop)
    (s : ResidentLinker.Step) :
    KnownUnder I UnemittedCoreMaker IsUnemittedCoreOp s :=
  (unemittedCore_known s).under

/-- `KnownUnder` lift for combining with invariant-tracked makers such as
`AllocReady`. -/
theorem resetReuse_knownUnder (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop)
    (s : ResidentLinker.Step) :
    KnownUnder I ResetReuseMaker IsResetReuse s :=
  (resetReuse_known s).under

/-- None of `.reset`, `.reuse`, `.usizeProj`, or `.usizeSet` is a cache-set
operation. -/
theorem unemittedCore_not_cacheSet :
    ∀ op, IsUnemittedCoreOp op → ResidentCache.isCacheSet op = false := by
  rintro op ((⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩)) <;> rfl

/-- Neither `.reset` nor `.reuse` is a cache-set operation. -/
theorem resetReuse_not_cacheSet :
    ∀ op, IsResetReuse op → ResidentCache.isCacheSet op = false :=
  fun op h => unemittedCore_not_cacheSet op (.inl h)

/-- `Caches` obligation for `UnemittedCoreMaker` / `IsUnemittedCoreOp`. -/
theorem unemittedCore_caches : Caches UnemittedCoreMaker IsUnemittedCoreOp :=
  .none unemittedCore_not_cacheSet

/-- `Caches` obligation for `ResetReuseMaker` / `IsResetReuse`. -/
theorem resetReuse_caches : Caches ResetReuseMaker IsResetReuse :=
  .none resetReuse_not_cacheSet

/-- Every helper produced by `UnemittedCoreMaker` has a `Free` name (vacuously). -/
theorem unemittedCore_free :
    ∀ op p f, IsUnemittedCoreOp op → UnemittedCoreMaker op p f → Free f.name :=
  fun _ _ _ _ h => h.elim

/-- Every helper produced by `ResetReuseMaker` has a `Free` name (vacuously). -/
theorem resetReuse_free :
    ∀ op p f, IsResetReuse op → ResetReuseMaker op p f → Free f.name :=
  fun _ _ _ _ h => h.elim

/-- Every helper produced by `UnemittedCoreMaker` is a `CoreHelper` (vacuously). -/
theorem unemittedCore_core {op : RuntimeOp} {p : List Instruction} {f : Function}
    (h : UnemittedCoreMaker op p f) : CoreHelper f :=
  h.elim

/-- Every helper produced by `ResetReuseMaker` is a `CoreHelper` (vacuously). -/
theorem resetReuse_core {op : RuntimeOp} {p : List Instruction} {f : Function}
    (h : ResetReuseMaker op p f) : CoreHelper f :=
  h.elim

/-- Every helper produced by `UnemittedCoreMaker` touches no globals (vacuously). -/
theorem unemittedCore_still {op : RuntimeOp} {p : List Instruction} {f : Function}
    (h : UnemittedCoreMaker op p f) : Still f.body :=
  h.elim

/-- Every helper produced by `ResetReuseMaker` touches no globals (vacuously). -/
theorem resetReuse_still {op : RuntimeOp} {p : List Instruction} {f : Function}
    (h : ResetReuseMaker op p f) : Still f.body :=
  h.elim

/-- `Renaming.renOp` leaves `.reset`, `.reuse`, `.usizeProj`, and `.usizeSet`
unchanged. -/
theorem unemittedCore_operation_fixed (ren : Name → Name) {op : RuntimeOp}
    (hOp : IsUnemittedCoreOp op) :
    FirTalos.Renaming.renOp ren op = op := by
  rcases hOp with (⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> rfl

/-- `Renaming.renOp` leaves `.reset` and `.reuse` unchanged. -/
theorem resetReuse_operation_fixed (ren : Name → Name) {op : RuntimeOp}
    (hOp : IsResetReuse op) :
    FirTalos.Renaming.renOp ren op = op :=
  unemittedCore_operation_fixed ren (.inl hOp)

/-! ## 3. `Resolved` consequences, `Falls`, and standalone/combined linking -/

/-- Any `Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ` fixes the
linker's code for `.reset`, `.reuse`, `.usizeProj`, and `.usizeSet` to the
unchanged runtime call. -/
theorem unemittedCore_code_eq {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ)
    {op : RuntimeOp} (hOp : IsUnemittedCoreOp op) :
    c (.runtime op) = [.call (.runtime op)] := by
  rcases resolved op hOp with same | ⟨_, made, _⟩
  · exact same
  · exact made.elim

/-- Any `Resolved ResetReuseMaker IsResetReuse out c ρ` fixes the linker's
code for `.reset` and `.reuse` to the unchanged runtime call. -/
theorem resetReuse_code_eq {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved ResetReuseMaker IsResetReuse out c ρ)
    {op : RuntimeOp} (hOp : IsResetReuse op) :
    c (.runtime op) = [.call (.runtime op)] := by
  rcases resolved op hOp with same | ⟨_, made, _⟩
  · exact same
  · exact made.elim

/-- `Layout.falls` for `.reset`, `.reuse`, `.usizeProj`, and `.usizeSet`. -/
theorem unemittedCore_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ)
    {op : RuntimeOp} (hOp : IsUnemittedCoreOp op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rw [unemittedCore_code_eq resolved hOp]
  exact ⟨by simp [Falls, flows, flowsOne], by simp⟩

/-- `Layout.falls` for `.reset` and `.reuse`. -/
theorem resetReuse_falls {out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved ResetReuseMaker IsResetReuse out c ρ)
    {op : RuntimeOp} (hOp : IsResetReuse op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rw [resetReuse_code_eq resolved hOp]
  exact ⟨by simp [Falls, flows, flowsOne], by simp⟩

/-- Standalone `link_code` specialization for `IsUnemittedCoreOp`. -/
theorem link_unemittedCore
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (planned : policy.validateEachStep = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with
        publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat),
        (∀ f ∈ s.functions, Free f.name →
          c (.declaration f.name) = [.call (.declaration f.name)] ∧
          ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ :=
  link_code unemittedCore_caches unemittedCore_free planned
    (fun s _ _ => unemittedCore_known s) ok

/-- Standalone `link_code` specialization for `IsResetReuse`. -/
theorem link_resetReuse
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (planned : policy.validateEachStep = false)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with
        publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat),
        (∀ f ∈ s.functions, Free f.name →
          c (.declaration f.name) = [.call (.declaration f.name)] ∧
          ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved ResetReuseMaker IsResetReuse out c ρ :=
  link_code resetReuse_caches resetReuse_free planned
    (fun s _ _ => resetReuse_known s) ok

private def GuardedRR (G : Maker) (D : RuntimeOp → Prop) : Maker :=
  fun op p f => D op ∧ G op p f

private theorem KnownUnder.guardedRR
    {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {G : Maker} {D : RuntimeOp → Prop} {s : ResidentLinker.Step}
    (known : KnownUnder I G D s) : KnownUnder I (GuardedRR G D) D s := by
  intro plain op h ss m ready
  exact (known plain op h m ready).mono (fun _ _ made => ⟨h, made⟩)

private theorem KnownRecycled.underReadyRR {G : Maker} {D : RuntimeOp → Prop}
    (known : KnownRecycled G D) (source : Fir.Wasm.Module)
    {s : ResidentLinker.Step} (nc : s ≠ .cacheSets) :
    KnownUnder (AllocReady source) G D s := by
  by_cases rel : s = .releases
  · subst s
    intro _ op one ss m ready out ok
    exact known.releases op one m out ready.releases ok
  · exact (known.other s nc rel).under

private theorem core_disjoint_unemitted {op : RuntimeOp}
    (a : NonAllocatingOps op ∨ AllocatingOps op) (b : IsUnemittedCoreOp op) : False := by
  rcases b with (⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩)
  all_goals
    rcases a with non | alloc
    · simp [NonAllocatingOps, ReadWriteDelete9Ops, IsGetTag, IsShared, IsObjectProj,
        IsScalarProj, IsUnbox, IsObjectSet, IsScalarSet, IsSetTag, IsDelete,
        IsIncrement, IsDecrement] at non
    · rcases alloc with (⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, _, _, _, h⟩ <;> cases h

private theorem alloc_disjoint_nonAlloc {op : RuntimeOp}
    (a : AllocatingOps op) (b : NonAllocatingOps op) : False := by
  rcases a with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, _, rfl⟩ <;>
    simp [NonAllocatingOps, ReadWriteDelete9Ops, IsGetTag, IsShared, IsObjectProj,
      IsScalarProj, IsUnbox, IsObjectSet, IsScalarSet, IsSetTag, IsDelete, IsIncrement,
      IsDecrement] at b

/-- Joint placement resolving all 11 non-allocating core ops, all 4 allocating
core ops, AND all 4 unemitted core ops (`.reset`, `.reuse`, `.usizeProj`,
`.usizeSet` — 19 runtime operations total) simultaneously on the SAME `(c, ρ)`,
matching `AllocOpsPlaced.link_all_core`. -/
theorem link_all_core_and_unemitted
    {config : ResidentPanicReport.Config} {source out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (plain : policy.validateEachStep = false) (order : AllocatorOrder policy)
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with
        publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat),
        (∀ f ∈ s.functions, Free f.name →
          c (.declaration f.name) = [.call (.declaration f.name)] ∧
          ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
        Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ ∧
        ∀ op, NonAllocatingOps op ∨ AllocatingOps op ∨ IsUnemittedCoreOp op →
          Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  let GCore := (GuardedRR NonAllocatingRecycledMaker NonAllocatingOps).or
    (GuardedRR (AllocatingMaker source) AllocatingOps)
  let G := GCore.or (GuardedRR UnemittedCoreMaker IsUnemittedCoreOp)
  let D := fun op => (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsUnemittedCoreOp op
  have noCache : Caches G D := .none fun op h =>
    h.elim (fun hC => hC.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op))
      (unemittedCore_not_cacheSet op)
  have free : ∀ op p f, D op → G op p f → Free f.name := by
    rintro op p f _ ((⟨non, made⟩ | ⟨_, made⟩) | ⟨_, made⟩)
    · exact nonAllocatingRecycled_free _ _ _ non made
    · exact (allocating_core made).free
    · exact made.elim
  have all : ∀ s, s ≠ .cacheSets → KnownUnder (AllocReady source) G D s := fun s nc =>
    ((KnownRecycled.underReadyRR nonAllocatingRecycled_knownRecycled source nc).guardedRR.or
      (allocating_known source s).guardedRR).or
      (unemittedCore_knownUnder (AllocReady source) s).guardedRR
  have start := fun p s install front =>
    allocReady_start (config := config) (source := source) (policy := policy)
      (p := p) (s := s) (d := d) order.before install front
  obtain ⟨p, s, install, front, c, ρ, shape, resolved⟩ :=
    link_code_under (allocReady_invariant source) noCache free (policy := policy)
      plain (fun s _ => all s) start ok
  have non : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine resolved.pick (fun _ h => .inl (.inl h)) ?_
    rintro op p' f b ((⟨_, made⟩ | ⟨a, _⟩) | ⟨u, _⟩)
    · exact made
    · exact (alloc_disjoint_nonAlloc a b).elim
    · exact (core_disjoint_unemitted (.inl b) u).elim
  have alloc : Resolved (AllocatingMaker source) AllocatingOps out c ρ := by
    refine resolved.pick (fun _ h => .inl (.inr h)) ?_
    rintro op p' f a ((⟨b, _⟩ | ⟨_, made⟩) | ⟨u, _⟩)
    · exact (alloc_disjoint_nonAlloc a b).elim
    · exact made
    · exact (core_disjoint_unemitted (.inr a) u).elim
  have unemitted : Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ := by
    refine resolved.pick (fun _ h => .inr h) ?_
    rintro op p' f hU ((⟨b, _⟩ | ⟨a, _⟩) | ⟨_, made⟩)
    · exact (core_disjoint_unemitted (.inl b) hU).elim
    · exact (core_disjoint_unemitted (.inr a) hU).elim
    · exact made
  refine ⟨p, s, install, front, c, ρ, shape, non, alloc, unemitted, fun op hOp => ?_⟩
  rcases hOp with hNon | hAlloc | hU
  · exact nonAllocatingRecycled_falls non hNon
  · exact allocating_falls alloc hAlloc
  · exact unemittedCore_falls unemitted hU

/-- Joint placement resolving all 11 non-allocating core ops, all 4 allocating
core ops, AND `.reset`/`.reuse` simultaneously on the SAME `(c, ρ)`, matching
`AllocOpsPlaced.link_all_core`. -/
theorem link_all_core_and_resetReuse
    {config : ResidentPanicReport.Config} {source out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (plain : policy.validateEachStep = false) (order : AllocatorOrder policy)
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with
        publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat),
        (∀ f ∈ s.functions, Free f.name →
          c (.declaration f.name) = [.call (.declaration f.name)] ∧
          ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
        Resolved ResetReuseMaker IsResetReuse out c ρ ∧
        ∀ op, NonAllocatingOps op ∨ AllocatingOps op ∨ IsResetReuse op →
          Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  obtain ⟨p, s, install, front, c, ρ, shape, non, alloc, unemitted, falls⟩ :=
    link_all_core_and_unemitted plain order ok
  refine ⟨p, s, install, front, c, ρ, shape, non, alloc,
    unemitted.pick (fun _ h => .inl h) (fun _ _ _ _ m => m), fun op hOp => ?_⟩
  rcases hOp with hNon | hAlloc | hRR
  · exact falls op (.inl hNon)
  · exact falls op (.inr (.inl hAlloc))
  · exact falls op (.inr (.inr (.inl hRR)))

end FirTalos.Binary.HelperStays

/-! ## 4. Closed-table impossibility and placed-function exclusion -/

namespace FirTalos.Linking

open Lean
open Fir.Wasm (CallTarget RuntimeOp)
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Binary.HelperStays
open FirTalos.Binary.CompiledDecode
open FirTalos.Linker (Placed Rows regl reglOne subst substOne targets targetsOne
  targets_found instructions_cons)

/-- In any closed module (`out.imports = #[]`), no runtime call instruction can
adapt to a Wasm instruction. -/
private theorem instructions_runtime_call_impossible {out : Fir.Wasm.Module}
    {g : Fir.Wasm.Function} {L : FirTalos.LabelContext} {op : RuntimeOp} {q : Wasm.Program}
    (closed : out.imports = #[])
    (hCode : FirTalos.instructions out g L [.call (.runtime op)] = .ok q) : False := by
  obtain ⟨a, as, one, none_, _⟩ := instructions_cons hCode
  rw [FirTalos.instructions] at none_
  cases none_
  rw [FirTalos.instruction] at one
  split at one
  · next i found =>
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, closed] at found
  · cases one

/-- If `out` is closed (`out.imports = #[]`) and `c (.runtime op)` is the
unchanged runtime call `[.call (.runtime op)]`, then `(Linker.table s out c ρ).code j k q`
is impossible at `op`'s import index `k`. -/
theorem resetReuse_code_impossible_of_eq {s out : Fir.Wasm.Module}
    {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    {op : RuntimeOp} {j k : Nat} {q : Wasm.Program}
    (closed : out.imports = #[])
    (unchanged : c (.runtime op) = [.call (.runtime op)])
    (target : FirTalos.callIndex? s (.runtime op) = some k)
    (hit : (FirTalos.Linker.table s out c ρ).code j k q) : False := by
  obtain ⟨_, g, t, L, _, _, _, index, _, hAdapt⟩ := hit
  cases target_operation target index
  rw [unchanged] at hAdapt
  simp only [regl, reglOne] at hAdapt
  exact instructions_runtime_call_impossible closed hAdapt

/-- Closed-table impossibility for `.reset`, `.reuse`, `.usizeProj`, and
`.usizeSet` via `Resolved UnemittedCoreMaker IsUnemittedCoreOp`. -/
theorem unemittedCore_code_impossible {s out : Fir.Wasm.Module}
    {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    (closed : out.imports = #[])
    (resolved : Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ)
    {op : RuntimeOp} (hOp : IsUnemittedCoreOp op)
    {j k : Nat} {q : Wasm.Program}
    (target : FirTalos.callIndex? s (.runtime op) = some k)
    (hit : (FirTalos.Linker.table s out c ρ).code j k q) : False :=
  resetReuse_code_impossible_of_eq closed (unemittedCore_code_eq resolved hOp) target hit

/-- Closed-table impossibility for `.reset` and `.reuse` via
`Resolved ResetReuseMaker IsResetReuse`. -/
theorem resetReuse_code_impossible {s out : Fir.Wasm.Module}
    {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    (closed : out.imports = #[])
    (resolved : Resolved ResetReuseMaker IsResetReuse out c ρ)
    {op : RuntimeOp} (hOp : IsResetReuse op)
    {j k : Nat} {q : Wasm.Program}
    (target : FirTalos.callIndex? s (.runtime op) = some k)
    (hit : (FirTalos.Linker.table s out c ρ).code j k q) : False :=
  resetReuse_code_impossible_of_eq closed (resetReuse_code_eq resolved hOp) target hit

/-- Compiled-artifact closed-table impossibility for all four unemitted core
operations (`.reset`, `.reuse`, `.usizeProj`, `.usizeSet`). -/
theorem unemittedCore_compiled_code_impossible
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {srcImp : Fir.Wasm.Import}
    {c : FirTalos.Linker.Code} {ρ : Nat → Nat} {op : RuntimeOp}
    {j k : Nat} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (resolved : Resolved UnemittedCoreMaker IsUnemittedCoreOp art.linked c ρ)
    (hOp : IsUnemittedCoreOp op)
    (found : art.source.imports[k]? = some srcImp)
    (key : srcImp.key = .runtime op)
    (hit : (FirTalos.Linker.table (prepare art.source) art.linked c ρ).code j k q) : False := by
  obtain ⟨_, _, d⟩ := FirTalos.Binary.BinaryModel.compileBinaryArtifact_decodes compiled
  have target := compiled_prepared_runtime_import_index compiled found key
  rw [unemittedCore_operation_fixed (reference art.source) hOp] at target
  exact unemittedCore_code_impossible d.closed resolved hOp target hit

/-- Compiled-artifact closed-table impossibility: for any `compileBinaryArtifact`
result `art`, if source import `k` has key `.runtime op` with `IsResetReuse op`,
then `(Linker.table (prepare art.source) art.linked c ρ).code j k q` cannot hold. -/
theorem resetReuse_compiled_code_impossible
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {srcImp : Fir.Wasm.Import}
    {c : FirTalos.Linker.Code} {ρ : Nat → Nat} {op : RuntimeOp}
    {j k : Nat} {q : Wasm.Program}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (resolved : Resolved ResetReuseMaker IsResetReuse art.linked c ρ)
    (hOp : IsResetReuse op)
    (found : art.source.imports[k]? = some srcImp)
    (key : srcImp.key = .runtime op)
    (hit : (FirTalos.Linker.table (prepare art.source) art.linked c ρ).code j k q) : False := by
  obtain ⟨_, _, d⟩ := FirTalos.Binary.BinaryModel.compileBinaryArtifact_decodes compiled
  have target := compiled_prepared_runtime_import_index compiled found key
  rw [resetReuse_operation_fixed (reference art.source) hOp] at target
  exact resetReuse_code_impossible d.closed resolved hOp target hit

private theorem rr_targets_append (p q : List Fir.Wasm.Instruction) :
    targets (p ++ q) = targets p ++ targets q := by
  induction p with
  | nil => simp [targets]
  | cons i is ih => simp [targets, ih, List.append_assoc]

mutual
private theorem rr_targets_regl (ρ : Nat → Nat) (p : List Fir.Wasm.Instruction) :
    targets (regl ρ p) = targets p := by
  cases p with
  | nil => simp [regl, targets]
  | cons i is =>
    simp only [regl, targets, rr_targetsOne_reglOne ρ i, rr_targets_regl ρ is]
termination_by sizeOf p

private theorem rr_targetsOne_reglOne (ρ : Nat → Nat) (i : Fir.Wasm.Instruction) :
    targetsOne (reglOne ρ i) = targetsOne i := by
  cases i
  case block l b => simp only [reglOne, targetsOne, rr_targets_regl ρ b]
  case loop l b => simp only [reglOne, targetsOne, rr_targets_regl ρ b]
  case ifElse a b => simp only [reglOne, targetsOne, rr_targets_regl ρ a, rr_targets_regl ρ b]
  all_goals simp [reglOne, targetsOne]
termination_by sizeOf i
end

mutual
private theorem rr_mem_targets_subst_of_keep {c : FirTalos.Linker.Code} {t : CallTarget}
    (hKeep : c t = [.call t]) (p : List Fir.Wasm.Instruction) :
    t ∈ targets p → t ∈ targets (subst c p) := by
  intro h
  cases p with
  | nil => simp [targets] at h
  | cons i is =>
    rw [targets, List.mem_append] at h
    rw [subst, rr_targets_append, List.mem_append]
    rcases h with h1 | h2
    · exact .inl (rr_mem_targets_substOne_of_keep hKeep i h1)
    · exact .inr (rr_mem_targets_subst_of_keep hKeep is h2)
termination_by sizeOf p

private theorem rr_mem_targets_substOne_of_keep {c : FirTalos.Linker.Code} {t : CallTarget}
    (hKeep : c t = [.call t]) (i : Fir.Wasm.Instruction) :
    t ∈ targetsOne i → t ∈ targets (substOne c i) := by
  intro h
  cases i
  case call u =>
    rw [targetsOne, List.mem_singleton] at h
    subst h
    rw [substOne, hKeep]
    simp [targets, targetsOne]
  case block l b =>
    rw [targetsOne] at h
    simpa [substOne, targets, targetsOne] using rr_mem_targets_subst_of_keep hKeep b h
  case loop l b =>
    rw [targetsOne] at h
    simpa [substOne, targets, targetsOne] using rr_mem_targets_subst_of_keep hKeep b h
  case ifElse a b =>
    rw [targetsOne, List.mem_append] at h
    simp only [substOne, targets, targetsOne, List.append_nil, List.mem_append]
    rcases h with ha | hb
    · exact .inl (rr_mem_targets_subst_of_keep hKeep a ha)
    · exact .inr (rr_mem_targets_subst_of_keep hKeep b hb)
  all_goals simp [targetsOne] at h
termination_by sizeOf i
end

/-- No surviving placed function `g ∈ out.functions` in a closed, adaptable
linked module (`out.imports = #[]`, `Rows out w`) can originate from a source
function `f` whose body calls `.reset`, `.reuse`, `.usizeProj`, or `.usizeSet`. -/
theorem unemittedCore_absent_from_closed_placed
    {out : Fir.Wasm.Module} {w : Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    {f g : Fir.Wasm.Function} {op : RuntimeOp}
    (r : Rows out w) (closed : out.imports = #[])
    (resolved : Resolved UnemittedCoreMaker IsUnemittedCoreOp out c ρ)
    (hOp : IsUnemittedCoreOp op)
    (memG : g ∈ out.functions) (placed : Placed c ρ f g)
    (callsOp : CallTarget.runtime op ∈ targets f.body) : False := by
  obtain ⟨idx, hAt⟩ := Array.getElem?_of_mem memG
  obtain ⟨_, _, hFn⟩ := r.row idx g hAt
  unfold FirTalos.function at hFn
  obtain ⟨prog, hProg, _⟩ := FirTalos.Linker.bind_ok hFn
  have hKeep : c (.runtime op) = [.call (.runtime op)] := unemittedCore_code_eq resolved hOp
  have hInG : CallTarget.runtime op ∈ targets g.body := by
    rw [placed.body, rr_targets_regl]
    exact rr_mem_targets_subst_of_keep hKeep f.body callsOp
  obtain ⟨k, hFound⟩ := targets_found g.body [] prog hProg (.runtime op) hInG
  simp [FirTalos.callIndex?, FirTalos.findImportTarget?, closed] at hFound

/-- No surviving placed function `g ∈ out.functions` in a closed, adaptable
linked module (`out.imports = #[]`, `Rows out w`) can originate from a source
function `f` whose body calls `.reset` or `.reuse`. -/
theorem resetReuse_absent_from_closed_placed
    {out : Fir.Wasm.Module} {w : Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    {f g : Fir.Wasm.Function} {op : RuntimeOp}
    (r : Rows out w) (closed : out.imports = #[])
    (resolved : Resolved ResetReuseMaker IsResetReuse out c ρ)
    (hOp : IsResetReuse op)
    (memG : g ∈ out.functions) (placed : Placed c ρ f g)
    (callsOp : CallTarget.runtime op ∈ targets f.body) : False := by
  obtain ⟨idx, hAt⟩ := Array.getElem?_of_mem memG
  obtain ⟨_, _, hFn⟩ := r.row idx g hAt
  unfold FirTalos.function at hFn
  obtain ⟨prog, hProg, _⟩ := FirTalos.Linker.bind_ok hFn
  have hKeep : c (.runtime op) = [.call (.runtime op)] := resetReuse_code_eq resolved hOp
  have hInG : CallTarget.runtime op ∈ targets g.body := by
    rw [placed.body, rr_targets_regl]
    exact rr_mem_targets_subst_of_keep hKeep f.body callsOp
  obtain ⟨k, hFound⟩ := targets_found g.body [] prog hProg (.runtime op) hInG
  simp [FirTalos.callIndex?, FirTalos.findImportTarget?, closed] at hFound

end FirTalos.Linking

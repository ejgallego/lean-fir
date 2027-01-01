module

public import Fir.Compiler.BinaryHonesty
import all Fir.Wasm.Emit.ResidentLinker
import all Fir.Wasm.Emit.ResidentPanicReport

/-!
# The first failure in a binary link

Successes of the steps before the failing installer are part of the witness.
In particular a failing check after a failed non-size operation is never
an explanation for the result of the compiler.
-/

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure
open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Compiler.Contract
open ResidentLinker

private def Avoids {ε α : Type} (e : ε) (x : Except ε α) := x ≠ .error e

section
variable {ε δ α β : Type} {e : ε}

private theorem safeBind {x : Except ε α} {f : α → Except ε β}
    (hx : Avoids e x) (hf : ∀ a, Avoids e (f a)) : Avoids e (x >>= f) := by
  cases x with
  | error => intro eq; apply hx; cases eq; rfl
  | ok a => exact hf a

private theorem safeMap {x : Except δ α} {f : δ → ε}
    (hf : ∀ d, f d ≠ e) : Avoids e (x.mapError f) := by
  cases x <;> simp [Avoids, Except.mapError, hf]

private theorem safeList {xs : List α} {b : β}
    {f : α → β → Except ε (ForInStep β)} (h : ∀ a b, Avoids e (f a b)) :
    Avoids e (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact fun eq => nomatch eq
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply safeBind (h a b)
    intro step
    cases step with
    | done => exact fun eq => nomatch eq
    | yield => exact ih

private theorem safeArray {xs : Array α} {b : β}
    {f : α → β → Except ε (ForInStep β)} (h : ∀ a b, Avoids e (f a b)) :
    Avoids e (forIn xs b f) := by
  rw [← Array.forIn_toList]
  exact safeList h

private theorem safeRange {xs : Std.Legacy.Range} {b : β}
    {f : Nat → β → Except ε (ForInStep β)} (h : ∀ a b, Avoids e (f a b)) :
    Avoids e (forIn xs b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact safeList h

private theorem safeArrayMap {xs : Array α} {f : α → Except ε β}
    (h : ∀ a, Avoids e (f a)) : Avoids e (xs.mapM f) := by
  have aux (l : List α) : Avoids e (l.mapM f) := by
    induction l with
    | nil => exact fun eq => nomatch eq
    | cons hd tl ih =>
      rw [List.mapM_cons]
      apply safeBind (h hd)
      intro _
      apply safeBind ih
      exact fun _ eq => nomatch eq
  rw [Array.mapM_eq_mapM_toList]
  have ok := aux xs.toList
  cases h' : xs.toList.mapM f with
  | error => intro eq; apply ok; cases eq; exact h'
  | ok => exact fun eq => nomatch eq

private theorem failureBind {x : Except ε α} {f : α → Except ε β} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [Bind.bind, Except.bind]

end

private theorem pureSafe {ε α : Type} {e : ε} {a : α} : Avoids e (pure a : Except ε α) :=
  fun eq => nomatch eq

private theorem throwSafe {ε α : Type} {e e' : ε} (h : e' ≠ e) :
    Avoids e (throw e' : Except ε α) := fun eq => h (Except.error.inj eq)

private theorem safeValueMap {ε α β : Type} {e : ε} {x : Except ε α} {f : α → β}
    (h : Avoids e x) : Avoids e (x.map f) := by
  cases x with
  | error => intro eq; apply h; cases eq; rfl
  | ok => exact fun eq => nomatch eq

private theorem safeThrowBind {ε α β : Type} {e e' : ε} {f : α → Except ε β} (h : e' ≠ e) :
    Avoids e (throw e' >>= f) := fun eq => h (Except.error.inj eq)

private theorem safeIf {ε α : Type} {e : ε} {x y : Except ε α} {p : Prop} [Decidable p]
    (a : Avoids e x) (b : Avoids e y) : Avoids e (if p then x else y) := by
  split <;> assumption

local macro "safe_steps" : tactic => `(tactic|
  repeat' first
    | apply safeIf
    | apply pureSafe
    | apply throwSafe; intro eq; cases eq
    | apply safeMap; intro d eq; cases eq
    | apply safeThrowBind; intro eq; cases eq
    | apply safeValueMap
    | apply safeArray; intro a b
    | apply safeList; intro a b
    | apply safeRange; intro a b
    | refine safeBind ?_ (fun _ => ?_)
    | dsimp only
    | split)

variable {k : TargetSizeLimit} {n : Nat} {early : k ≠ .binaryBytes}

private theorem installSafe (cfg : ResidentPanicReport.Config) (m : Fir.Wasm.Module) :
    Avoids (.linker (.tooLarge k n early)) (ResidentPanicReport.installFunctions cfg m) := by
  unfold ResidentPanicReport.installFunctions ResidentPanicReport.validateInput
    ResidentPanicReport.installPanic ResidentPanicReport.place ResidentPanicReport.validateOutput
  safe_steps
  apply safeArrayMap
  intro imp
  unfold ResidentPanicReport.buildPanicFunction
  safe_steps

set_option maxHeartbeats 800000 in
private theorem reserveSafe (d : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module) :
    Avoids (.linker (.tooLarge k n early)) (ResidentPanicReport.reserveRange d m) := by
  unfold ResidentPanicReport.reserveRange ResidentPanicReport.validateInput
    ResidentPanicReport.validateOutput
  safe_steps


private theorem policySafe (p : Policy) :
    Avoids (.tooLarge k n early) (validatePolicy p) := by
  unfold validatePolicy
  safe_steps

private theorem tailSafe (steps : Array Step) (m : Fir.Wasm.Module) :
    Avoids (.tooLarge k n early) (sourceTailCalls steps m) := by
  unfold sourceTailCalls
  safe_steps

private theorem postSafe (p : Policy) (m : Fir.Wasm.Module) :
    Avoids (.tooLarge k n early) (checkPostconditions p m) := by
  unfold checkPostconditions
  safe_steps

private theorem rewriteSafe (plan : RewritePlan) (f : Fir.Wasm.Function) :
    Avoids (.tooLarge k n early) (rewriteFunctionBatch plan f) := by
  unfold rewriteFunctionBatch
  safe_steps

private theorem transform_iff {ε : Type} [Repr ε] {label : String}
    {f : Fir.Wasm.Module → Except ε Fir.Wasm.Module} {m : Fir.Wasm.Module}
    {limit : ε → Option Source.CompileError} :
    transform label f m limit = .error (.tooLarge k n early) ↔
      ∃ e, f m = .error e ∧ limit e = some (.tooLarge k n early) := by
  unfold transform
  cases h : f m with
  | ok => simp [Except.mapError]
  | error e =>
    simp only [Except.mapError, Except.error.injEq]
    cases hl : limit e <;> simp [hl]


public def literalCheck (e : ResidentLiteral.LinkError) (k : TargetSizeLimit) (n : Nat) : Prop :=
  (k = .stringBytes ∧ e = .metadataOverflow .stringBytes n) ∨
  (k = .naturalLimbs ∧ e = .metadataOverflow .naturalLimbs n) ∨
  (k = .naturalBytes ∧ e = .metadataOverflow .naturalBytes n)

private theorem literalCheck_iff {e : ResidentLiteral.LinkError} :
    literalLimit e = some (.tooLarge k n early) ↔ literalCheck e k n := by
  constructor
  · intro h
    unfold literalLimit at h
    split at h <;> cases h <;> simp [literalCheck]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rfl

public def runtimeCheck (e : ResidentRuntime.LinkError) (k : TargetSizeLimit) (n : Nat) : Prop :=
  (k = .projectionOffset ∧ e = .projectionOffsetOverflow n) ∨
  (k = .targetIndex ∧ e = .closureMetadataOverflow .targetIndex n) ∨
  (k = .descriptorIndex ∧ e = .closureMetadataOverflow .descriptorIndex n) ∨
  (k = .captureCount ∧ e = .closureMetadataOverflow .captureCount n) ∨
  (k = .closureArity ∧ e = .closureMetadataOverflow .closureArity n)

private theorem runtimeCheck_iff {e : ResidentRuntime.LinkError} :
    runtimeLimit e = some (.tooLarge k n early) ↔ runtimeCheck e k n := by
  constructor
  · intro h
    unfold runtimeLimit at h
    split at h <;> cases h <;> simp [runtimeCheck]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rfl

public def closureCheck (e : ResidentClosureAllocation.LinkError) (k : TargetSizeLimit) (n : Nat) : Prop :=
  (k = .targetIndex ∧ e = .metadataOverflow .targetIndex n) ∨
  (k = .descriptorIndex ∧ e = .metadataOverflow .descriptorIndex n) ∨
  (k = .captureCount ∧ e = .metadataOverflow .captureCount n) ∨
  (k = .closureArity ∧ e = .metadataOverflow .closureArity n) ∨
  (k = .closureBytes ∧ e = .metadataOverflow .closureBytes n)

private theorem closureCheck_iff {e : ResidentClosureAllocation.LinkError} :
    closureLimit e = some (.tooLarge k n early) ↔ closureCheck e k n := by
  constructor
  · intro h
    unfold closureLimit at h
    split at h <;> cases h <;> simp [closureCheck]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rfl

public def releaseCheck (e : ResidentRelease.LinkError) (k : TargetSizeLimit) (n : Nat) : Prop :=
  (k = .descriptorCount ∧ e = .descriptorOverflow n) ∨
  (k = .descriptorIndex ∧ e = .descriptorIndexOverflow n) ∨
  (k = .captureCount ∧ e = .captureCountOverflow n)

private theorem releaseCheck_iff {e : ResidentRelease.LinkError} :
    releaseLimit e = some (.tooLarge k n early) ↔ releaseCheck e k n := by
  constructor
  · intro h
    unfold releaseLimit at h
    split at h <;> cases h <;> simp [releaseCheck]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rfl

public def cacheCheck (e : ResidentCache.LinkError) (k : TargetSizeLimit) (n : Nat) : Prop :=
  (k = .descriptorCount ∧ e = .descriptorOverflow n) ∨
  (k = .descriptorIndex ∧ e = .descriptorIndexOverflow n) ∨
  (k = .captureCount ∧ e = .captureCountOverflow n)

private theorem cacheCheck_iff {e : ResidentCache.LinkError} :
    cacheLimit e = some (.tooLarge k n early) ↔ cacheCheck e k n := by
  constructor
  · intro h
    unfold cacheLimit at h
    split at h <;> cases h <;> simp [cacheCheck]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rfl

public def NativeRejection (step : Step) (m : Fir.Wasm.Module) (k : TargetSizeLimit) (n : Nat) :
    Prop :=
  match step with
  | .stringLiterals =>
      ∃ e, ResidentLiteral.internalizeStrings m false = .error e ∧ literalCheck e k n
  | .immediateNaturals =>
      ∃ e, ResidentLiteral.internalizeImmediateNaturals m false = .error e ∧ literalCheck e k n
  | .closureProjections =>
      ∃ e, ResidentRuntime.internalizeClosureProjections m false = .error e ∧ runtimeCheck e k n
  | .closureMatches =>
      ∃ e, ResidentRuntime.internalizeClosureMatches m false = .error e ∧ runtimeCheck e k n
  | .partialApplications =>
      ∃ e, ResidentClosureAllocation.internalizePartialApplications m false = .error e ∧ closureCheck e k n
  | .releases =>
      ∃ e, ResidentRelease.internalizeReleases m false = .error e ∧ releaseCheck e k n
  | .cacheSets =>
      ∃ e, ResidentCache.internalizeCacheSets m false = .error e ∧ cacheCheck e k n
  | _ => False

set_option maxHeartbeats 1500000 in
private theorem step_iff {step : Step} {m : Fir.Wasm.Module} :
    applyStep false step m = .error (.tooLarge k n early) ↔ NativeRejection step m k n := by
  cases step <;> simp only [applyStep, NativeRejection, transform_iff, literalCheck_iff,
    runtimeCheck_iff, closureCheck_iff, releaseCheck_iff, cacheCheck_iff,
    reduceCtorEq, and_false, exists_false]
  all_goals rw [iff_false]; change Avoids _ _; safe_steps


/-- The selected installer is the first unsuccessful call in this batch. -/
public def FirstInBatch (ss : List Step) (m : Fir.Wasm.Module) (k : TargetSizeLimit) (n : Nat) :
    Prop :=
  ∃ before step after mid, ss = before ++ step :: after ∧
    applySteps false before m = .ok mid ∧ NativeRejection step mid k n

private theorem batch_iff {ss : List Step} {m : Fir.Wasm.Module} :
    applySteps false ss m = .error (.tooLarge k n early) ↔ FirstInBatch ss m k n := by
  induction ss generalizing m with
  | nil => simp [applySteps, FirstInBatch, pure, Except.pure]
  | cons s ss ih =>
    rw [applySteps, failureBind, step_iff]
    constructor
    · rintro (fail | ⟨mid, ok, fail⟩)
      · exact ⟨[], s, ss, m, rfl, rfl, fail⟩
      · obtain ⟨pre, bad, post, x, rfl, oks, h⟩ := ih.mp fail
        exact ⟨s :: pre, bad, post, x, rfl, by rw [applySteps, ok]; exact oks, h⟩
    · rintro ⟨pre, bad, post, x, eq, oks, h⟩
      cases pre with
      | nil =>
        cases eq
        change Except.ok m = _ at oks
        cases oks
        exact .inl h
      | cons hd tl =>
        cases eq
        rw [applySteps] at oks
        cases ok : applyStep false s m with
        | error => rw [ok] at oks; cases oks
        | ok mid =>
          rw [ok] at oks
          exact .inr ⟨mid, rfl, ih.mpr ⟨tl, bad, post, x, rfl, oks, h⟩⟩

public def probeInput (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let externals := (m.imports.filterMap (·.declaration?)).filter fun name =>
    !m.functions.any (·.name == name)
  let targets := m.runtimeOperations.map CallTarget.runtime ++ externals.map CallTarget.declaration
  let probe : Fir.Wasm.Function := {
    name := rewriteProbeName
    params := #[]
    results := #[]
    locals := #[]
    body := targets.toList.zipIdx.map fun (target, index) =>
      .block (rewriteProbeLabel index) [.call target] }
  { m with functions := (m.functions.map fun f => { f with body := [] }).push probe }

public def FirstInProbe (ss : Array Step) (m : Fir.Wasm.Module) (k : TargetSizeLimit) (n : Nat) :
    Prop :=
  ss.isEmpty = false ∧ m.functions.any (·.name == rewriteProbeName) = false ∧
    FirstInBatch ss.toList (probeInput m) k n

private theorem failureLeft {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε}
    (h : ∀ a, Avoids e (f a)) : (x >>= f) = .error e ↔ x = .error e := by
  rw [failureBind]
  exact ⟨fun h' => h'.elim id (fun ⟨a, _, he⟩ => (h a he).elim), Or.inl⟩

set_option maxHeartbeats 1500000 in
private theorem probe_iff {ss : Array Step} {m : Fir.Wasm.Module} :
    applyPersistentPlan ss m = .error (.tooLarge k n early) ↔ FirstInProbe ss m k n := by
  unfold applyPersistentPlan FirstInProbe
  cases h : ss.isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte, true_and,
    reduceCtorEq, false_and]
  · cases hn : m.functions.any (·.name == rewriteProbeName) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, true_and, reduceCtorEq, false_and]
    · rw [failureLeft]
      · exact batch_iff
      · intro planned
        safe_steps
        all_goals apply safeArrayMap; intro f; exact rewriteSafe _ _
    · rw [iff_false]; change Avoids _ _; safe_steps
  · exact iff_false_intro (fun h => nomatch h)


/-- Bodies are materialized at cache and tail-call boundaries. Every earlier
materialization and every intervening single installer must have succeeded. -/
public def FirstInPlan (sources : Nat) (ss : List Step) (pending : Array Step)
    (m : Fir.Wasm.Module) (k : TargetSizeLimit) (n : Nat) : Prop :=
  match ss with
  | [] => FirstInProbe pending m k n
  | s :: rest =>
    if isTailCallStep s then
      FirstInProbe pending m k n ∨
        ∃ mid, applyPersistentPlan pending m = .ok mid ∧
          FirstInPlan sources rest #[] (helperTailCalls sources mid) k n
    else if requiresMaterializedBodies s then
      FirstInProbe pending m k n ∨
        ∃ mid, applyPersistentPlan pending m = .ok mid ∧
          (NativeRejection s mid k n ∨
            ∃ out, applyStep false s mid = .ok out ∧ FirstInPlan sources rest #[] out k n)
    else FirstInPlan sources rest (pending.push s) m k n

private theorem plan_iff {sources : Nat} {ss : List Step} {pending : Array Step}
    {m : Fir.Wasm.Module} :
    applyStepsPlanned sources ss pending m = .error (.tooLarge k n early) ↔
      FirstInPlan sources ss pending m k n := by
  induction ss generalizing m pending with
  | nil => rw [applyStepsPlanned, FirstInPlan, probe_iff]
  | cons s rest ih =>
    rw [applyStepsPlanned, FirstInPlan]
    cases isTailCallStep s <;> cases requiresMaterializedBodies s <;>
      simp only [↓reduceIte, Bool.false_eq_true, failureBind, probe_iff, step_iff, ih]


private theorem failureRight {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε}
    (h : Avoids e x) : (x >>= f) = .error e ↔ ∃ a, x = .ok a ∧ f a = .error e := by
  rw [failureBind, or_iff_right h]


public def refinedInput (p : Policy) (routed : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let rewrites := availableCallSiteRewrites p.steps routed
  let refined := { routed with
    functions := routed.functions.map (ResidentCallSite.refineFunctionLocals rewrites) }
  if p.steps.contains .releases then ResidentRelease.specializeCheckedDecrements refined
  else refined

public def FirstInLink (p : Policy) (m : Fir.Wasm.Module) (es : Array Name)
    (k : TargetSizeLimit) (n : Nat) : Prop :=
  validatePolicy p = .ok () ∧ Fir.Wasm.validateModule m = .ok () ∧
  ∃ routed, CachedExport.route m es = .ok routed ∧
    ResidentCallSite.validateRewrites (availableCallSiteRewrites p.steps routed) routed = .ok () ∧
    ∃ src, sourceTailCalls p.steps (refinedInput p routed) = .ok src ∧
      Fir.Wasm.validateModule src = .ok () ∧
      FirstInPlan src.functions.size p.steps.toList #[] src k n

private theorem afterLinkSafe (p : Policy) (m : Fir.Wasm.Module) (es : Array Name) :
    Avoids (.tooLarge k n early) (do
      let out ← transform "dead-code pruning"
        (fun m => ResidentDeadCode.pruneToExports m es p.validateEachStep) m
      checkPostconditions p out
      return out) := by
  apply safeBind
  · unfold transform; safe_steps
  · intro out
    apply safeBind (postSafe _ _)
    intro _
    exact pureSafe


private theorem unitRight {ε β : Type} {x : Except ε Unit} {f : Unit → Except ε β} {e : ε}
    (h : Avoids e x) : (x >>= f) = .error e ↔ x = .ok () ∧ f () = .error e := by
  rw [failureRight h]
  exact ⟨fun ⟨_, ha, hb⟩ => ⟨ha,hb⟩, fun ⟨ha,hb⟩ => ⟨(),ha,hb⟩⟩

private theorem mapOK {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

private theorem link_iff {p : Policy} {m : Fir.Wasm.Module} {es : Array Name}
    (pub : p.publicExports = some es) (batch : p.validateEachStep = false) :
    linkModule p m = .error (.tooLarge k n early) ↔ FirstInLink p m es k n := by
  unfold linkModule FirstInLink
  simp only [pub, batch, Bool.false_eq_true, ↓reduceIte]
  rw [unitRight (policySafe _)]
  apply and_congr_right
  intro _
  cases valid : Fir.Wasm.validateModule m with
  | error => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  | ok =>
    simp only [true_and]
    rw [failureRight (by safe_steps)]
    apply exists_congr
    intro routed
    rw [mapOK, unitRight (by safe_steps), mapOK, failureRight (tailSafe _ _)]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply exists_congr
    intro src
    apply and_congr_right
    intro _
    cases valid' : Fir.Wasm.validateModule src with
    | error => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
    | ok =>
      simp only [true_and]
      rw [failureLeft, plan_iff]
      intro out
      have h := afterLinkSafe (early := early) (n := n) p out es
      rw [batch] at h
      exact h


private theorem linkerError {x : Except Source.CompileError Fir.Wasm.Module} :
    x.mapError ResidentPanicReport.Error.linker = .error (.linker (.tooLarge k n early)) ↔
      x = .error (.tooLarge k n early) := by
  cases x <;> simp [Except.mapError]

public def FirstInReport (m : Fir.Wasm.Module) (p : Policy) (es : Array Name)
    (k : TargetSizeLimit) (n : Nat) : Prop :=
  ∃ pair, ResidentPanicReport.installFunctions {capacity := floorReportBytes} m = .ok pair ∧
    FirstInLink {p with publicExports := some (es.push ResidentPanicReport.resetName)}
      pair.1 (es.push ResidentPanicReport.resetName) k n

private theorem report_iff {p : Policy} {m : Fir.Wasm.Module} {es : Array Name}
    (pub : p.publicExports = some es) (batch : p.validateEachStep = false) :
    ResidentPanicReport.link {capacity := floorReportBytes} p m =
      .error (.linker (.tooLarge k n early)) ↔ FirstInReport m p es k n := by
  unfold ResidentPanicReport.link FirstInReport
  rw [failureRight (installSafe _ _)]
  apply exists_congr
  rintro ⟨mid, descriptor⟩
  apply and_congr_right
  intro _
  simp only [pub, Option.map_some]
  rw [failureLeft, linkerError, link_iff (p := {p with publicExports := some (es.push ResidentPanicReport.resetName)}) rfl batch]
  intro out
  apply safeBind (reserveSafe _ _)
  intro _
  exact pureSafe

/-- All the installer calls are on the actual inputs constructed by this run,
including the synthetic call probe with its original target order. -/
public def FirstFailure (p : ImpureProgram) (es : Array Name) (k : TargetSizeLimit) (n : Nat) :
    Prop :=
  ∃ lowered, lowerWithTailCalls p = .ok lowered ∧
    FirstInReport (BinaryNames.prepare lowered)
      (closedApplicationAvailablePolicy (BinaryNames.prepare lowered) (es.map Symbol.binaryName))
      (es.map Symbol.binaryName ++ allocatorExports) k n

public theorem compile_iff {Export Abi : Type}
    (lookup : ByteArray → Name → Option (Export × Abi)) {p : ImpureProgram} {es : Array Name}
    (hk : k ≠ .binaryBytes) :
    (binaryBackend lookup).compile p es = .error (.tooLarge k n) ↔ FirstFailure p es k n := by
  rw [BinaryHonesty.link_iff lookup hk]
  unfold BinaryHonesty.LinkRefusal FirstFailure
  apply exists_congr
  intro lowered
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨he,h⟩
    exact (report_iff rfl rfl).mp h
  · exact fun h => ⟨hk, (report_iff rfl rfl).mpr h⟩

end Fir.Compiler.LinkCoverageGeneral.FirstFailure

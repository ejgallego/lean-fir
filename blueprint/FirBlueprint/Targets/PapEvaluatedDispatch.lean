import FirTalos.ConcreteResidualLocalAlignment
import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PapCompiledPrefix
import FirBlueprint.Targets.ClosureApplicationTotal
import Fir.LeanIR.Hygiene

/-!
# First saturated application in a named receiver

Use a successful argument read to obtain a classification. Require the
precise kinds to refine the remaining parameter kinds. For a shared take,
require liveness of the captured references before allocation. These
facts supply the actual callback step and the two physical entry paths.
-/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure Fir.LeanIR.ImpureHygiene
open FirTalos.Correctness FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {s ready : MachineState} {fn : Name} {d : LCNF.Decl .impure} {ks : Array AbiKind}
    {caps : Array Value} {a : Capture s fn d ks caps} {extra : LocalKinds}

private theorem clearPrefix (steps : OperandSteps s ready extra)
    (x : FVarId) (b : LCNF.Code .impure) (start : s.control = .code b)
    (fresh : ∀ y ∈ codeBinders b, x.name ≠ y.name) :
    findLocalKind? extra x = none ∧
    ∀ c, ready.control = .code c → ∀ y ∈ codeBinders c, x.name ≠ y.name := by
  induction steps with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro c atCode
    cases start.symm.trans atCode
    exact fresh
  | @step t kinds decl k kind rt val prior control _ _ ih =>
    have left := ih.2 _ control
    rw [codeBinders] at left
    have ne := left decl.fvarId (.head _)
    refine ⟨by simp only [findLocalKind?, beq_iff_eq, ite_eq_right (Ne.symm ne), ih.1], ?_⟩
    intro c atCode
    change Control.code k = Control.code c at atCode
    cases atCode
    exact fun y hy => left y (List.mem_cons_of_mem _ hy)

/-- Receiver hygiene keeps all producer bindings away from the parameter. -/
theorem NamedHop.clearOfHygiene (h : NamedHop a) (steps : OperandSteps h.entry ready extra)
    (hygiene : declHygienic h.receiver = true) :
    findLocalKind? extra h.parameter = none := by
  have fresh := declHygienic_binderNamesUnique hygiene
  simp only [declBinders, h.internal, BinderNamesUnique] at fresh
  have member : h.parameter ∈ paramIds h.receiver.params :=
    List.mem_map.mpr ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem h.valid), rfl⟩
  exact (clearPrefix steps h.parameter h.body rfl
    ((List.pairwise_append.mp fresh).2.2 h.parameter member)).1

/-- Heap liveness is monotone across `OperandSteps` for *every* location `l`,
including locations `l ≥ start.runtime.nextLocation` in unrepresented heaps:
every step either leaves the heap unchanged or prepends a live boxed cell. -/
private theorem OperandSteps.preserveLive
    {start ready : MachineState} {extra : LocalKinds} {l : Location}
    (steps : OperandSteps start ready extra)
    (alive : ∃ c, findCell? start.runtime.heap l = some c ∧ c.live = true) :
    ∃ c, findCell? ready.runtime.heap l = some c ∧ c.live = true := by
  induction steps with
  | nil => exact alive
  | @step mid _ _ _ _ rt _ _ _ producer ok ih =>
    rcases (producer.effect ok).2 with ⟨rfl, _⟩ | ⟨ty, arg, rfl, _⟩
    · exact ih
    · by_cases same : mid.runtime.nextLocation = l
      · subst l
        exact ⟨{ object := .boxed ty arg, rc := 1, persistent := false, live := true },
          by simp [MachineState.continueWith, alloc, findCell?], rfl⟩
      · obtain ⟨c, hit, live⟩ := ih
        exact ⟨c, by simp [MachineState.continueWith, alloc, findCell?, same, hit], live⟩

/-- Only an increment actually taken on this closure requires its
heap captures to be live. Zero and a direct transfer need no scan. -/
def Capture.SharedCapturesLive (a : Capture s fn d ks caps) : Prop :=
  ∀ count check k, a.bound.control = .code (.inc a.decl.fvarId count check false k) →
    0 < count → ∀ l, Value.object (.heap l) ∈ caps.toList →
      ∃ c, findCell? s.runtime.heap l = some c ∧ c.live = true

/-- A heap value produced during the prefix is live at its end.
Only a binding inherited from the entry needs evidence from the caller. -/
theorem OperandSteps.liveLookup {start finish : MachineState} {locals : LocalKinds}
    {x : FVarId} {l : Location} (steps : OperandSteps start finish locals)
    (hit : lookup finish.env x = some (.object (.heap l)))
    (input : findLocalKind? locals x = none → lookup start.env x = some (.object (.heap l)) →
      ∃ c, findCell? start.runtime.heap l = some c ∧ c.live = true) :
    ∃ c, findCell? finish.runtime.heap l = some c ∧ c.live = true := by
  induction steps with
  | nil => exact input rfl hit
  | @step mid kinds decl k kind rt v prior pc producer ok ih =>
    by_cases same : decl.fvarId.name = x.name
    · have eq : v = .object (.heap l) := by
        simpa [MachineState.continueWith, Fir.LeanIR.Impure.bind, lookup, same] using hit
      subst v
      obtain ⟨typed, effect⟩ := producer.effect ok
      rcases effect with ⟨_, rfl⟩ | ⟨ty, arg, rfl, dest⟩
      · cases typed
      · cases ObjectRef.heap.inj (Value.object.inj dest)
        exact ⟨{ object := .boxed ty arg, rc := 1 }, by
          simp [MachineState.continueWith, alloc, findCell?], rfl⟩
    · apply OperandSteps.preserveLive (.step .nil pc producer ok)
      apply ih
      · simpa [MachineState.continueWith, Fir.LeanIR.Impure.bind, lookup,
          beq_eq_false_iff_ne.mpr same] using hit
      · exact fun clear => input (by simp [findLocalKind?, beq_eq_false_iff_ne.mpr same, clear])

/-- Check only the entry references that are actually captured and have
not been shadowed by producer lets. Erasure never requires a lookup. -/
theorem Capture.live_of_inputs (a : Capture s fn d ks caps)
    (input : ∀ x, .fvar x ∈ a.args.toList → findLocalKind? a.extra x = none →
      ∀ l, lookup a.start.env x = some (.object (.heap l)) →
      ∃ c, findCell? a.start.runtime.heap l = some c ∧ c.live = true) :
    a.SharedCapturesLive := by
  intro _ _ _ _ _ l mem
  obtain ⟨arg, occurs, eval⟩ := forall₂_mem_right (evaluatedArguments a.read) mem
  cases arg with
  | erased => simp [evalArg] at eval
  | type _ h => nomatch h
  | fvar x =>
    cases hit : lookup s.env x with
    | none => simp [evalArg, hit] at eval
    | some v =>
      simp only [evalArg, hit, Except.ok.injEq] at eval
      subst v
      exact a.preparation.liveLookup hit (fun clear => input x occurs clear l)

/-- Derive the take on the allocated closure, including a zero increment. -/
theorem NamedHop.take_of_live (h : NamedHop a) (steps : OperandSteps h.entry ready extra)
    (alive : a.SharedCapturesLive) :
    ∃ consumed, takeClosureApplication ready.runtime s.runtime.nextLocation =
      .ok (consumed, fn, d.params.size, caps) := by
  obtain ⟨count, next, heap, origin⟩ := h.pass.heap
  have below : s.runtime.nextLocation < h.entry.runtime.nextLocation := by
    change s.runtime.nextLocation < h.before.runtime.nextLocation
    rw [next]
    exact Nat.lt_succ_self _
  have found : findCell? ready.runtime.heap s.runtime.nextLocation =
      some { object := .closure fn d.params.size caps, rc := 1 + count } := by
    rw [(steps.findCell?_below below).2]
    change findCell? h.before.runtime.heap _ = _
    simp [heap, findCell?]
  apply (takeClosureApplication_iff found rfl rfl).mpr
  refine ⟨.inl (by simp), ?_⟩
  intro _ shared l mem
  change 1 < 1 + count at shared
  obtain ⟨check, k, pc⟩ := origin (by omega)
  apply steps.preserveLive
  change ∃ c, findCell? h.before.runtime.heap l = some c ∧ c.live = true
  rw [heap]
  by_cases same : s.runtime.nextLocation = l
  · simp [same, findCell?]
  · obtain ⟨c, hit, live⟩ := alive count check k pc (by omega) l mem
    exact ⟨c, by simp [findCell?, same, hit], live⟩

private theorem findLocalKind?_insertLocal_iff (locals : LocalKinds) (id : FVarId)
    (kind : AbiKind) (x : FVarId) :
    (∃ k, findLocalKind? (insertLocal locals id kind) x = some k) ↔
      id.name = x.name ∨ ∃ k, findLocalKind? locals x = some k := by
  rw [Fir.Wasm.findLocalKind?_insertLocal]
  by_cases same : id.name = x.name <;> simp [same]

private theorem findLocalKind?_foldl_insertLocal_iff
    (row : List (LCNF.Param .impure × AbiKind)) (locals : LocalKinds) (x : FVarId) :
    (∃ k, findLocalKind? (row.foldl (init := locals) fun acc pair =>
        insertLocal acc pair.fst.fvarId pair.snd) x = some k) ↔
      (∃ p ∈ row.map Prod.fst, p.fvarId.name = x.name) ∨
        ∃ k, findLocalKind? locals x = some k := by
  induction row generalizing locals with
  | nil => simp
  | cons pair rest ih =>
    rw [List.foldl_cons, ih, findLocalKind?_insertLocal_iff, List.map_cons]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    rw [or_assoc, or_left_comm]

/-- Lookup domain of `semanticParameterLocalKinds` matches the parameter names
whenever the parameter and ABI-kind lists have equal length. Holds under
duplicate parameter names (later entries shadow earlier ones in both folds)
and retains `void` / `erased` parameters classified by `declarationParameterKinds?`. -/
theorem findLocalKind?_semanticParameterLocalKinds_iff
    {params : List (LCNF.Param .impure)} {kinds : List AbiKind} {x : FVarId}
    (sizes : params.length = kinds.length) :
    (∃ k, findLocalKind? (semanticParameterLocalKinds params kinds) x = some k) ↔
      ∃ p ∈ params, p.fvarId.name = x.name := by
  unfold semanticParameterLocalKinds
  rw [findLocalKind?_foldl_insertLocal_iff, List.map_fst_zip (Nat.le_of_eq sizes)]
  simp [findLocalKind?]

/-- Every variable bound by `bindParams` has a kind in
`semanticParameterLocalKinds`, with no unique-binder assumption. -/
theorem lookup_bindParams_classified
    {params : Array (LCNF.Param .impure)} {kinds : Array AbiKind}
    {actuals : Array Value} {env : Env}
    (sizes : kinds.size = params.size)
    (bound : bindParams params actuals = .ok env) :
    ∀ x v, lookup env x = some v →
      ∃ k, findLocalKind? (semanticParameterLocalKinds params.toList kinds.toList) x = some k := by
  intro x v hit
  have len : params.toList.length = kinds.toList.length := by
    simpa only [Array.length_toList] using sizes.symm
  exact (findLocalKind?_semanticParameterLocalKinds_iff len).mpr
    ((lookup_bindParams_iff bound).mp ⟨v, hit⟩)

/-- `OperandSteps` preserves lookup-domain coverage from `start.env` to
`ready.env` when prepending `extra`, including when producer bindings shadow
parameters or earlier producers. -/
theorem OperandSteps.lookup_classified
    {start ready : MachineState} {extra locals : LocalKinds}
    (steps : OperandSteps start ready extra)
    (base : ∀ x v, lookup start.env x = some v → ∃ k, findLocalKind? locals x = some k) :
    ∀ x v, lookup ready.env x = some v → ∃ k, findLocalKind? (extra ++ locals) x = some k := by
  induction steps with
  | nil => exact base
  | @step mid kinds d _ kind _ v _ _ _ _ ih =>
    intro x w hit
    by_cases same : d.fvarId.name = x.name
    · exact ⟨kind, by simp [findLocalKind?, same]⟩
    · have prev : lookup mid.env x = some w := by
        simpa [MachineState.continueWith, Fir.LeanIR.Impure.bind, lookup,
          beq_eq_false_iff_ne.mpr same] using hit
      obtain ⟨k, hk⟩ := ih x w prev
      exact ⟨k, by simp [findLocalKind?, beq_eq_false_iff_ne.mpr same, hk]⟩

/-- Any argument array that evaluates in `env` classifies under
`supportedArgKind? locals` whenever `locals` covers the domain of `env`.
`.erased` arguments classify directly to `.erased`. -/
theorem evalArgs_classified
    {env : Env} {locals : LocalKinds}
    {args : Array (LCNF.Arg .impure)} {vs : Array Value}
    (dom : ∀ x v, lookup env x = some v → ∃ k, findLocalKind? locals x = some k)
    (evaluated : evalArgs env args = .ok vs) :
    ∃ actual, args.mapM (supportedArgKind? locals) = some actual := by
  have hList : ∃ actualList,
      args.toList.mapM (supportedArgKind? locals) = some actualList := by
    apply List.exists_mapM_eq_some_iff.mpr
    intro arg hMem
    cases arg with
    | erased => exact ⟨.erased, rfl⟩
    | type _ hImp => nomatch hImp
    | fvar id =>
      obtain ⟨v, hv⟩ := evalArg_mem_of_evalArgs_ok evaluated hMem
      cases hLook : lookup env id with
      | none => simp [evalArg, hLook] at hv
      | some w => exact dom id w hLook
  obtain ⟨actualList, hMap⟩ := hList
  exact ⟨actualList.toArray, by rw [Array.mapM_eq_mapM_toList]; simp [hMap]⟩

/-- Successful source evaluation of receiver call arguments implies successful
`supportedArgKind?` classification in the receiver's producer-extended
parameter local row, independently of body validation, hygiene, or binder
uniqueness. -/
theorem NamedHop.classified_of_evalArgs
    {s ready : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
    (h : NamedHop a) {extra : LocalKinds} {args : Array (LCNF.Arg .impure)} {vs : Array Value}
    (steps : OperandSteps h.entry ready extra)
    (evaluated : evalArgs ready.env args = .ok vs) :
    ∃ actual,
      args.mapM (supportedArgKind? (extra ++
        semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList)) = some actual :=
  evalArgs_classified
    (steps.lookup_classified
      (lookup_bindParams_classified (declarationParameterKinds?_size_of_some h.params) h.bound))
    evaluated

open private findLocalKind?_eq_some_mem from FirTalos.ConcreteResidualLocalAlignment

/-- At a lookup visible in both rows the precise kind must refine the
body's kind. The rest of the body can include locals not yet bound. -/
def localKindsRefine (precise body : LocalKinds) : Bool :=
  precise.all fun b =>
    match findLocalKind? precise b.1, findLocalKind? body b.1 with
    | some k, some expected => k.refines expected
    | _, _ => true

/-- Classify the receiver using its arguments and the lets evaluated so far.
In particular, a freshly allocated object may occupy a general object slot.
The opposite direction would allow an immediate in a heap slot. -/
theorem NamedHop.typedLocals (h : NamedHop a) {locals : LocalKinds}
    (steps : OperandSteps h.entry ready extra)
    (fits : localKindsRefine (extra ++
      semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList) locals = true) :
    SemanticEnvAtLocalKinds locals ready.env := by
  intro id expected found value hit
  obtain ⟨kind, precise⟩ := steps.lookup_classified
    (lookup_bindParams_classified (declarationParameterKinds?_size_of_some h.params) h.bound)
    id value hit
  obtain ⟨x, mem, same⟩ := findLocalKind?_eq_some_mem precise
  have eq : x = id := congrArg FVarId.mk same
  subst x
  apply ((steps.extend h.caller).binding precise hit).ofRefines
  have ok := List.all_eq_true.mp fits (id, kind) mem
  simpa only [precise, found] using ok

/-- Construct the source transition used by both compiled dispatches. A
matching numeric prefix is still required for each physical execution. -/
theorem NamedHop.dispatch_of_evaluated
    {s ready : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}
    (h : NamedHop a)
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    (site : SaturatedClosureCallSite ctx decl ready.env)
    {k body : LCNF.Code .impure} {extra : LocalKinds} {result : AbiKind}
    (program : s.program = ctx.program)
    (hygiene : declHygienic h.receiver = true)
    (distinct : (d.params.map (·.fvarId)).toList.Nodup)
    (steps : OperandSteps h.entry ready extra)
    (control : ready.control = .code (.let decl k))
    (parameter : site.closureId = h.parameter)
    (fits : ∀ actual, site.args.mapM (supportedArgKind? (extra ++
        semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList)) = some actual →
      kindsRefine actual (ks.extract caps.size ks.size) = true)
    (internal : d.value = .code body)
    (alive : a.SharedCapturesLive)
    (ordinary : ctx.closureCandidates? = none) (unique : ctx.program.NamesUnique)
    (locals : localKindsRefine (extra ++
      semanticParameterLocalKinds h.receiver.params.toList h.kinds.toList) ctx.localKinds = true)
    (output : effectiveDeclarationResultKind? d = some result)
    (produces : result.isObjectLike = true)
    (expects : site.resultKind.isObjectLike = true)
    (space : InitialCaptureRoom s.runtime caps)
    (n : UInt64) (room : RetainRoom a)
    (effect : ready.runtime = replayBoxes h.before.runtime (receiverBox n)) :
    ∃ t : MachineState,
    coreStep {pushBindFrame ready decl k with
      control := .invokeValue (.object (.heap s.runtime.nextLocation)) site.semanticArgs} = .next t ∧
    (∃ n, NamedEntry.CoreSteps n a.start t) ∧
    CallbackSource ready t decl k d (caps ++ site.semanticArgs) body ∧
    takeClosureApplication (replayBoxes h.before.runtime (receiverBox n)) s.runtime.nextLocation =
      .ok (t.runtime, d.name, ks.size, caps) ∧
    (∃ rc, 1 ≤ rc ∧ findCell? t.runtime.heap h.before.runtime.nextLocation =
      some {Fir.Wasm.Concrete.semanticBoxCell (.uint64 n) with rc}) ∧
    PrefixDispatch h n site none
      (withWitness (CallbackReady extra site.args site.semanticArgs result (CallbackState t))
        NumericHop.mapped) ∧
    PrefixDispatch h n (selectSite (targets ctx.program) site) (some (targets ctx.program))
      (withWitness (CallbackReady extra site.args site.semanticArgs result (CallbackState t))
        NumericHop.mapped) := by
  have clear := h.clearOfHygiene steps hygiene
  obtain ⟨actual, classified⟩ := h.classified_of_evalArgs steps site.argumentsEvaluated
  have abi := fits actual classified
  obtain ⟨consumed, taken⟩ := h.take_of_live steps alive
  obtain ⟨_, push, t, invoke, entered, same⟩ := h.invokeSaturated site steps clear control
    parameter classified abi internal ⟨_, _, _, taken⟩
  exact ⟨t, invoke, compiled_dispatch_both h site program steps clear control parameter classified
    abi push invoke entered same distinct ordinary unique (h.typedLocals steps locals)
    output produces expects space n room effect⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

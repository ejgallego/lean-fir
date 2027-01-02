module

public import FirTalos.Binary.DecrementRules

/-!
# Leaving out decrements: from declared kinds

`rawAt_declared` is the result for the linker without the premise `TaggedKinds`.
What remains about the run is `SmallRun`: a local that the compiler declared as
`tagged` gets a small number at each write, and so does a parameter at each call.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
open FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.SilentRuns FirTalos.HostedSteps
open Fir.Compiler Fir.Compiler.Contract
open Lean (FVarId)
open Fir.Wasm.Emit.ResidentCallSite (positiveNaturalLiteral)
open Fir.Wasm.Emit.ResidentCallSite (RefinementState.function RefinementState.facts)

theorem Shape.small_uncounted {heap : MemoryState} {w : UInt32} (h : w = 0 ∨ w.toNat % 2 = 1) :
    Uncounted heap (Word32.ofUInt32 w) := by
  obtain rfl | h := h
  · exact .inr (.inl (by decide))
  · refine .inl ?_
    have ne : (Word32.ofUInt32 w).value ≠ 0 := by simp only [Word32.ofUInt32]; omega
    have odd : (Word32.ofUInt32 w).value % 2 = 1 := h
    unfold Word32.classify
    rw [ite_eq_right ne, ite_eq_left odd]

/-- The literals that the analysis trusts push a positive small number. -/
theorem literal_sound {m : Module} {f : Function} {spell : Lean.Name → String} {pre : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {I : Wasm.Store Host → Prop} (adapted : FirTalos.adapt m spell = .ok pre)
    (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts) {i : Instruction} {labels : LabelContext} {w : Wasm.Instruction}
    (h : positiveNaturalLiteral i = true) (one : FirTalos.instruction m f labels i = .ok w) :
    Literal pre.wasmModule hosts.env I w := by
  unfold positiveNaturalLiteral at h
  split at h
  · next value kind =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, pos, small⟩ := h
    obtain ⟨k, index, rfl⟩ := adapt_call one
    obtain ⟨imp, h, a, b, fn, c, d⟩ := runtime_host adapted resolved index
    cases fn
    refine .inr ⟨k, imp, _, rfl, a, b, c, d, fun st vs st' _ ret => ?_⟩
    have limit : value ≤ Fir.LeanIR.Impure.maxTaggedPayload := small
    have big : value < UInt64.size := Nat.lt_of_le_of_lt small (by decide)
    have fits : (UInt64.ofNat value).toNat ≤ maxImmediatePayload := by
      rw [UInt64.toNat_ofNat_of_lt' big]; exact small
    simp only [naturalLiteralFn, naturalLiteralStep, allocateNatural, limit, ite_true, encodeTagged, fits, dite_true] at ret
    cases ret
    refine ⟨_, [], rfl, _, rfl, ?_⟩
    have eq : (UInt32.ofNat (Word32.encodeImmediate (UInt64.ofNat value).toNat fits).value).toNat = value * 2 + 1 := by
      simp only [Word32.encodeImmediate, UInt64.toNat_ofNat_of_lt' big]
      exact UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at small; simp only [UInt32.size]; omega)
    rw [eq]
    omega
  · next kind word =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [FirTalos.instruction, pure, Except.pure] at one
    cases one
    exact .inl ⟨word, rfl, h.1.2, h.2⟩
  · cases h

theorem active_map {σ E Q F G : Type} {fns : Nat → Option F} {g : F → G} {m : Wasm.Module} {step : SilentRuns.Step σ E Q}
    {start : StructuredWasmState σ} {f₀ : F} {t : Nat} {gs : List G}
    (h : Active (fun j => (fns j).map g) m step start (g f₀) t gs) :
    ∃ fs, gs = fs.map g ∧ Active fns m step start f₀ t fs := by
  induction h with
  | start => exact ⟨[f₀], rfl, .start⟩
  | step _ now next moves ih =>
    obtain ⟨fs, rfl, active⟩ := ih
    generalize whole : fs.map g = l at moves
    cases moves with
    | stay d => subst whole; exact ⟨fs, rfl, active.step now next (.stay d)⟩
    | enter c none found d =>
      subst whole
      obtain ⟨f, found', rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨f :: fs, rfl, active.step now next (.enter c none found' d)⟩
    | leave d =>
      cases fs with
      | nil => cases whole
      | cons f fs => cases whole; exact ⟨fs, rfl, active.step now next (.leave d)⟩

theorem terminal_cases (m : Module) (f : Function) : functionTerminal m f = [] ∨ functionTerminal m f = [.unreachable] := by
  unfold functionTerminal
  dsimp only
  repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl

/-- The analysis on a module, and the contracts of its rules. -/
structure RulesHold {σ : Type} (rewrites : Array Rewrite) (m : Module) (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (I : Wasm.Store σ → Prop) : Prop where
  none : NoPositive rewrites
  named : Named rewrites
  sound : ∀ w ∈ rewrites, ∀ r, w.conditionalResultRefinement? = some r → RuleSound m mod env I w r
  words : ∀ w ∈ rewrites, ∀ r, w.conditionalResultRefinement? = some r → Words m w r

/-- What the compiler declared as `tagged` holds small numbers. -/
structure SmallRun {σ E Q : Type} (m : Module) (mod : Wasm.Module) (step : SilentRuns.Step σ E Q)
    (start : StructuredWasmState σ) (f₀ : Function) : Prop where
  writes : ∀ {t s f fs ls i p v vs}, atTime step start t = .inr s →
    Active (fun j => m.functions[j]?) mod step start f₀ t (f :: fs) →
    s.control = .running ls (.localSet i :: p) → ls.values = v :: vs → kindAt f i = some .tagged → Shape.small.Fits v
  calls : ∀ {t s f fs ls k p g}, atTime step start t = .inr s →
    Active (fun j => m.functions[j]?) mod step start f₀ t (f :: fs) →
    s.control = .running ls (.call k :: p) → mod.imports[k]? = none → m.functions[k - mod.imports.length]? = some g →
    g.params.size ≤ ls.values.length ∧ ∀ i, i < g.params.size → kindAt g i = some .tagged →
      ∀ v, (ls.values.take g.params.size).reverse[i]? = some v → Shape.small.Fits v

section Assembly

variable {rewrites : Array Rewrite} {f : Function}

theorem declared_shape (distinct : Distinct f) {i : Nat} (kind : kindAt f i = some .tagged) :
    shapeAt rewrites f i = some .small := by
  unfold kindAt at kind
  obtain ⟨⟨x, k⟩, at_, e⟩ := Option.map_eq_some_iff.mp kind
  dsimp only at e
  subst e
  have mem := List.mem_of_getElem? at_
  rw [shape_some (at_index distinct at_).1 (fun k e => by rw [(at_index distinct at_).2] at e; cases e; rfl)
    ((last_rounds f).keep (intrinsic_iff.mpr ⟨mem, rfl⟩)), tagged_not_usize (rewrites := rewrites) distinct .start mem]
  rfl

/-- After the analysis, a local of kind `tagged` has a small shape. -/
theorem refined_shape (none : NoPositive rewrites) (distinct : Distinct f) {i : Nat}
    (kind : kindAt (refineFunctionLocals rewrites f) i = some .tagged) : shapeAt rewrites f i = some .small := by
  unfold kindAt at kind
  obtain ⟨⟨x, k⟩, at_, e⟩ := Option.map_eq_some_iff.mp kind
  dsimp only at e
  subst e
  have mem := List.mem_of_getElem? at_
  have names := (refined_locals rewrites f).names x
  have distinct' : Distinct (refineFunctionLocals rewrites f) := by
    have r := refined_locals rewrites f
    have := congrArg (List.map Prod.fst) r.locals
    simp only [List.map_map] at this
    have names : (slots (refineFunctionLocals rewrites f)).map Prod.fst = (slots f).map Prod.fst := by
      simp only [slots, List.map_append, r.params]
      exact congrArg _ this
    rw [Distinct, names]
    exact distinct
  have index := (at_index distinct' at_).1
  rw [← names] at index
  have word : IsWord f x := by
    have r := refined_locals rewrites f
    have types : (slots (refineFunctionLocals rewrites f)).map (fun x => (x.1, x.2.valueType)) =
        (slots f).map fun x => (x.1, x.2.valueType) := by
      simp only [slots, List.map_append, r.params, r.locals]
    obtain ⟨k, at', kind⟩ := index_kind index
    have type := congrArg (·[i]?) types
    simp only [List.getElem?_map, at_, at', Option.map_some, Option.some.injEq, Prod.mk.injEq] at type
    intro k' e
    rw [kind] at e
    cases e
    unfold abiKind
    rw [← type.2]
    rfl
  rw [shape_some index word (((last_rounds f).sane none (first_sane f)).tagged x mem),
    tagged_not_usize (rewrites := rewrites) distinct (last_rounds f) mem]
  rfl

/-- Only declared parameters have a shape. -/
theorem param_shape (none : NoPositive rewrites) (distinct : Distinct f) {i : Nat} (low : i < f.params.size) {s : Shape}
    (h : shapeAt rewrites f i = some s) : kindAt f i = some .tagged ∧ s = .small := by
  have at_ : (slots f)[i]? = some f.params[i] := by
    simp only [slots]
    rw [List.getElem?_append_left (by simpa using low)]
    simp [low]
  have mem : f.params[i].1 ∈ f.params.toList.map Prod.fst := List.mem_map_of_mem (by simp)
  unfold shapeAt at h
  rw [at_, Option.bind_some] at h
  split at h
  · next fact =>
    obtain a | ⟨V, w, r, a, b, _, _, _, local_, _⟩ := (last_rounds f).gives none (first_sane f) fact.1
    · have tagged := (intrinsic_iff.mp a).1
      obtain ⟨j, at'⟩ := List.getElem?_of_mem tagged
      have x := (at_index distinct at').1
      have y := (at_index distinct (x := f.params[i].1) (k := f.params[i].2) at_).1
      rw [x] at y
      cases y
      have kind : kindAt f i = some .tagged := by unfold kindAt; rw [at']; rfl
      exact ⟨kind, by rw [tagged_not_usize (rewrites := rewrites) distinct .start tagged] at h; cases h; rfl⟩
    · have names := congrArg (List.map Prod.fst) a.refined.locals
      simp only [List.map_map] at names
      have local_ : f.params[i].1 ∈ f.locals.toList.map Prod.fst := names ▸ local_
      unfold Distinct slots at distinct
      rw [List.map_append, List.nodup_append] at distinct
      exact absurd rfl (distinct.2.2 _ mem _ local_)
  · cases h

variable {R : Type} {m : Module} {spell : Lean.Name → String} {pre : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {I : Wasm.Store Host → Prop}
  {trace : Wasm.Store Host → Array ConcreteExternalEvent}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior ConcreteExternalEvent R ExhaustionWitness}
  {classify : Nat → Wasm.Store Host → Behavior ConcreteExternalEvent R ExhaustionWitness}

theorem bodies (adapted : FirTalos.adapt m spell = .ok pre) (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts)
    (rules : RulesHold rewrites m pre.wasmModule hosts.env I) :
    Bodies pre.wasmModule hosts.env I (shapeAt rewrites) (fun f i => kindAt f i = some .tagged) (fun j => m.functions[j]?) := by
  intro j f w found func
  obtain ⟨w', a, b, valid⟩ := (functions_at adapted).2 found
  rw [func] at a
  cases a
  have distinct := distinct_of_valid valid
  obtain ⟨params, locals, _⟩ := function_preserves_signature b
  obtain ⟨_, _, flow, checked, branches, _⟩ := validateFunction_facts valid
  constructor
  · obtain ⟨ws, code, eq⟩ := function_preserves_body b
    rw [eq]
    refine good_code (justified rules.none rules.named rules.sound rules.words distinct
      fun h one => literal_sound adapted resolved h one) f.body
      (sees_valid valid) (at_start checked) ?_ [] (fun i h => absurd h List.not_mem_nil) code
      (by rw [branches]; exact fun x mem => absurd mem List.not_mem_nil) ?_
    · rintro x L F t r ⟨V, w, a, _, ⟨_, _, _, _, eq, _⟩, rfl, rfl, rfl⟩
      rw [a.refined.body] at eq
      exact eq
    · intro _ K
      obtain e | e := terminal_cases m f
      · rw [e]; exact .nil trivial
      · rw [e]; exact .stop
  · intro i s h high
    have word := shape_word h
    rw [params, List.length_map, Array.length_toList] at high ⊢
    rw [locals, List.getElem?_map]
    unfold kindAt slots at word
    rw [List.getElem?_append_right (by simpa using high), Array.length_toList, Option.map_map] at word
    exact word

/-- The premise of the pass theorem about locals of kind `tagged`. -/
theorem tagged_kinds (adapted : FirTalos.adapt m spell = .ok pre) (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts)
    (rules : RulesHold rewrites m pre.wasmModule hosts.env I) {j : Nat} {f₀ : Function} {w : Wasm.Function}
    (found : m.functions[j]? = some f₀) (func : pre.wasmModule.funcs[j]? = some w)
    {st : Wasm.Store Host} {ls : Wasm.Locals} (entry : Slots (shapeAt rewrites f₀) ls)
    (small : SmallRun m pre.wasmModule
      (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env) ⟨st, .running ls w.body, []⟩ f₀)
    (always : ∀ t a, atTime (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env)
      ⟨st, .running ls w.body, []⟩ t = .inr a → I a.store) :
    TaggedKinds (refineFunctionLocals rewrites) m pre.wasmModule
      (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env) ⟨st, .running ls w.body, []⟩
      (refineFunctionLocals rewrites f₀) := by
  have B : Bodies pre.wasmModule hosts.env I (shapeAt rewrites) (fun f i => kindAt f i = some .tagged)
      (fun j => m.functions[j]?) := bodies adapted resolved rules
  have known : ∀ {j : Nat} {g : Function}, m.functions[j]? = some g → Distinct g := fun h =>
    let ⟨_, _, _, valid⟩ := (functions_at adapted).2 h
    distinct_of_valid valid
  have members : ∀ {t fs}, Active (fun j => m.functions[j]?) pre.wasmModule
      (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env) ⟨st, .running ls w.body, []⟩ f₀ t fs →
      ∀ g ∈ fs, Distinct g := by
    intro t fs h
    induction h with
    | start => intro g mem; rw [List.mem_singleton.mp mem]; exact known found
    | step _ _ _ moves ih =>
      cases moves with
      | stay => exact ih
      | enter _ _ at_ _ =>
        intro g mem
        obtain rfl | mem := List.mem_cons.mp mem
        · exact known at_
        · exact ih g mem
      | leave => exact fun g mem => ih g (List.mem_cons_of_mem _ mem)
  have declared : Declared pre.wasmModule (shapeAt rewrites) (fun f i => kindAt f i = some .tagged) (fun j => m.functions[j]?)
      (targetStepWithTerminal hostedAtomic trace terminal classify pre.wasmModule hosts.env) ⟨st, .running ls w.body, []⟩ f₀ := by
    constructor
    · intro t s f fs ls i p v vs shape now active c values kind h
      rw [declared_shape (members active f List.mem_cons_self) kind] at h
      cases h
      exact small.writes now active c values kind
    · intro t s f fs ls k p g w now active c none at_ func
      obtain ⟨enough, fits⟩ := small.calls now active c none at_
      obtain ⟨w', a, b, _⟩ := (functions_at adapted).2 at_
      rw [func] at a
      cases a
      have size : w.params.length = g.params.size := by rw [(function_preserves_signature b).1]; simp
      rw [size]
      refine ⟨enough, fun i s h low v at' => ?_⟩
      obtain ⟨kind, rfl⟩ := param_shape rules.none (known at_) low h
      exact fits i low kind v at'
  intro t s f fs ls' i k p now active c kind _
  obtain ⟨fs', eq, active'⟩ := active_map (g := refineFunctionLocals rewrites) active
  cases fs' with
  | nil => cases eq
  | cons f' fs' =>
    cases eq
    have shape := refined_shape rules.none (members active' f' List.mem_cons_self) kind
    obtain ⟨v, get, x, rfl, fits⟩ := slots_hold B declared always (B found func).1 entry active' now c i _ shape
    exact ⟨x, get, Shape.small_uncounted fits⟩

/-- The entry frame: the arguments fit the declared parameters. -/
theorem entry_slots (adapted : FirTalos.adapt m spell = .ok pre) (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts)
    (rules : RulesHold rewrites m pre.wasmModule hosts.env I) {j : Nat} {f₀ : Function} {w : Wasm.Function}
    (found : m.functions[j]? = some f₀) (func : pre.wasmModule.funcs[j]? = some w) {args : List Wasm.Value}
    (count : args.length = f₀.params.size)
    (small : ∀ i, kindAt f₀ i = some .tagged → ∀ v, args[i]? = some v → Shape.small.Fits v) :
    Slots (shapeAt rewrites f₀) (w.toLocals args) := by
  obtain ⟨w', a, b, valid⟩ := (functions_at adapted).2 found
  rw [func] at a
  cases a
  have size : w.params.length = f₀.params.size := by rw [(function_preserves_signature b).1]; simp
  have zeros := (bodies adapted resolved rules (j := j) found func).2
  have := slots_enter (ψ := shapeAt rewrites f₀) (w := w) (stack := args.reverse) zeros
    ⟨by simp [size, count], fun i s h low v at_ => by
      obtain ⟨kind, rfl⟩ := param_shape rules.none (distinct_of_valid valid) (size ▸ low) h
      exact small i kind v (by
        rw [size, ← count, ← List.length_reverse, List.take_length, List.reverse_reverse] at at_
        exact at_)⟩
  rw [show w.numParams = args.reverse.length by rw [List.length_reverse, count, ← size]; rfl, List.take_length,
    List.reverse_reverse] at this
  exact this

end Assembly

section Linker

variable {services : HostServices} {oracle : TargetOracle} {before after : HostedArtifact}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {symbol : HostedExport} {init : TargetInit} {store : Wasm.Store Host} {read : CacheProjection}

/-- As `rawAt_linker`, with premises about what the compiler declared. -/
theorem rawAt_declared (rewrites : Array Rewrite)
    (passed : after.symbolic = linkerModule rewrites before.symbolic)
    (resolved : FirTalos.Concrete.resolveHosts before.symbolic = .ok hosts)
    (empty : store.host.failure? = none)
    (rules : RulesHold rewrites before.symbolic before.adapted.wasmModule hosts.env
      fun st => st.host.externals = store.host.externals)
    (args : ∀ {f}, before.symbolic.functions[symbol.sourceIndex]? = some f → init.args.size = f.params.size ∧
      ∀ i, kindAt f i = some .tagged → ∀ c, init.args[i]? = some c → Shape.small.Fits (physicalOfLane c.toLaneValue))
    (small : ∀ {f w}, before.symbolic.functions[symbol.sourceIndex]? = some f →
      before.adapted.wasmModule.funcs[symbol.sourceIndex]? = some w →
      SmallRun before.symbolic before.adapted.wasmModule
        (returnMachine read (services.trap oracle) before.adapted.wasmModule hosts.env) (entryFrame store w init) f)
    {new old : RawTargetBehavior} (run : rawAt services oracle after symbol init store read new)
    (run' : rawAt services oracle before symbol init store read old) :
    new = old ∨ ∃ n k st,
      new = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) n st) ∧
      old = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) k st) :=
  rawAt_linker rewrites passed resolved empty
    (fun found func => tagged_kinds before.adaptedFromSource resolved rules found func
      (entry_slots before.adaptedFromSource resolved rules found func (by simpa using (args found).1)
        fun i kind v at_ => by
          rw [List.getElem?_map] at at_
          obtain ⟨c, at', rfl⟩ := Option.map_eq_some_iff.mp at_
          exact (args found).2 i kind c (by simpa using at'))
      (small found func)
      fun t _ h => (marker_empty before.adaptedFromSource resolved empty t h).2)
    run run'

end Linker

end FirTalos.DecrementPass

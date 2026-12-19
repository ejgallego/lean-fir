import FirBlueprint.Targets.UnifiedFragmentLowering
import FirBlueprint.Targets.UnifiedFragmentPreservationCore

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment

/-- A generated function's locals between instructions. The empty operand stack
separates the caller's bindings from values being transferred to a join. -/
structure LocalFrame (fn : Fir.Wasm.Function) (witness : Fir.Wasm.Concrete.RefinementWitness)
    (env : Env) (locals : Wasm.Locals) : Prop where
  /-- Each successful source lookup has a related value at its compiled slot. -/
  related : FirTalos.Concrete.EnvLocalsRelated witness (functionBindings fn) env locals
  /-- The parameter and local arrays together cover the binding list exactly. -/
  slots : locals.params.length + locals.locals.length = (functionBindings fn).length
  /-- No intermediate value remains on the operand stack at this boundary. -/
  empty : locals.values = []

theorem LocalFrame.read {fn witness env locals id value index kind}
    (frame : LocalFrame fn witness env locals) (source : lookup env id = some value)
    (slot : findFVar? (functionBindings fn) id = some index)
    (typed : (functionBindings fn)[index]?.map Prod.snd = some kind) :
    ∃ physical, locals.get index = some physical ∧ PhysicalValueRel witness kind physical value := by
  obtain ⟨i, k, v, eq, hk, loaded, repr⟩ := frame.related source
  obtain rfl := Option.some.inj (slot.symm.trans eq)
  obtain rfl := Option.some.inj (typed.symm.trans hk)
  exact ⟨v, loaded, repr⟩

open private FirBlueprint.Targets.ScalarFragment.scalarSet_values
  FirBlueprint.Targets.ScalarFragment.scalarEvalArgs from FirBlueprint.Targets.ScalarFragmentUniversalPreservation

theorem LocalFrame.write {fn witness next env locals id value index kind physical}
    (frame : LocalFrame fn witness env locals) (growth : witness.Extends next)
    (slot : findFVar? (functionBindings fn) id = some index)
    (typed : (functionBindings fn)[index]?.map Prod.snd = some kind)
    (repr : PhysicalValueRel next kind physical value) :
    ∃ updated, locals.set? index physical = some updated ∧ LocalFrame fn next (bind env id value) updated := by
  have bounded := findFVar?_lt_length slot
  obtain ⟨updated, stored⟩ := locals_set?_exists (value := physical) (by rwa [frame.slots])
  have lengths := locals_lengths_of_set? stored
  exact ⟨updated, stored, FirTalos.Concrete.EnvLocalsRelated.bind frame.related slot typed (localUpdate_of_set? stored) growth repr,
    by rw [lengths.1, lengths.2, frame.slots],
    (FirBlueprint.Targets.ScalarFragment.scalarSet_values stored).trans frame.empty⟩

private structure Move where
  sourceSlot : Nat
  destSlot : Nat
  binder : FVarId
  value : Value
  physical : Wasm.Value

private def Move.typed (move : Move) (fn : Fir.Wasm.Function) (witness : Fir.Wasm.Concrete.RefinementWitness) : Prop :=
  ∃ kind, findFVar? (functionBindings fn) move.binder = some move.destSlot ∧
    (functionBindings fn)[move.destSlot]?.map Prod.snd = some kind ∧
    PhysicalValueRel witness kind move.physical move.value

private theorem JumpOperands.moves {fn ctx scope join ps args reads witness env locals values}
    (plan : JumpOperands scope join ps args reads) (frame : LocalFrame fn witness env locals)
    (layout : LocalLayoutAligned ctx fn) (inputs : ConcreteStructuredValidationLocalsAgree ctx scope)
    (dests : ∀ p ∈ ps, ∀ k, checkedJoinParamKind join p = .ok k →
      getLocal ctx p.fvarId = .ok (.localGet p.fvarId, k))
    (evaluated : args.mapM (evalArg env) = .ok values)
    (mod : Fir.Wasm.Module) (labels : LabelContext) :
    ∃ moves : List Move,
      moves.map (fun m => (m.binder, m.value)) =
        (ps.zip values).map (fun p => (p.1.fvarId, p.2)) ∧
      (∀ m ∈ moves, m.typed fn witness) ∧
      (∀ m ∈ moves, locals.get m.sourceSlot = some m.physical) ∧
      instructions mod fn labels reads = .ok (moves.map (fun m => .localGet m.sourceSlot)) ∧
      instructions mod fn labels (ps.reverse.map (fun p => .localSet p.fvarId)) =
        .ok (moves.reverse.map (fun m => .localSet m.destSlot)) := by
  induction plan generalizing values with
  | nil =>
    cases evaluated
    exact ⟨[], rfl, by simp, by simp, by simp [instructions, pure, Except.pure], by simp [instructions, pure, Except.pure]⟩
  | @cons _ _ _ argTail _ p id param read fits rest ih =>
    cases h : lookup env id with
    | none => simp [List.mapM_cons, evalArg, h, Bind.bind, Except.bind] at evaluated
    | some v =>
      cases ht : List.mapM (evalArg env) argTail with
      | error e => simp [List.mapM_cons, evalArg, h, ht, Bind.bind, Except.bind] at evaluated
      | ok vs =>
        have same : v :: vs = values := by
          simpa [List.mapM_cons, evalArg, h, ht, Bind.bind, Except.bind, pure, Except.pure] using evaluated
        subst values
        obtain ⟨s, atSource, srcKind⟩ := layout (inputs read)
        obtain ⟨d, atDest, dstKind⟩ := layout (dests p (by simp) _ param)
        obtain ⟨word, loaded, rel⟩ := frame.read h atSource srcKind
        let move : Move := ⟨s, d, p.fvarId, v, word⟩
        obtain ⟨ms, rows, typed, gets, rs, ws⟩ :=
          ih (fun q mem => dests q (List.mem_cons_of_mem _ mem)) ht
        refine ⟨move :: ms, ?_, ?_, ?_, ?_, ?_⟩
        · simp [move, rows]
        · intro m mem
          rcases List.mem_cons.mp mem with rfl | tail
          · exact ⟨_, atDest, dstKind, rel.ofRefines fits⟩
          · exact typed _ tail
        · intro m mem
          rcases List.mem_cons.mp mem with rfl | tail
          · exact loaded
          · exact gets _ tail
        · simp [instructions, instruction_localGet atSource, rs, move, Bind.bind, Except.bind, pure, Except.pure]
        · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, instructions_append, ws]
          simp [instructions, instruction_localSet atDest, move, Bind.bind, Except.bind, pure, Except.pure]

private theorem moveLoads (locals : Wasm.Locals) (ms : List Move)
    (loaded : ∀ m ∈ ms, locals.get m.sourceSlot = some m.physical) :
    List.Forall₂ (fun i v => locals.get i = some v) (ms.map Move.sourceSlot) (ms.map Move.physical) := by
  induction ms with
  | nil => exact .nil
  | cons m tail ih => exact .cons (loaded m (by simp)) (ih (fun a h => loaded a (List.mem_cons_of_mem _ h)))

private theorem parallelWrites {fn witness} (moves : List Move)
    (typed : ∀ m ∈ moves, m.typed fn witness) {env locals} (frame : LocalFrame fn witness env locals) :
    ∃ updated, LocalFrame fn witness ((moves.map (fun m => (m.binder, m.value))).reverse ++ env) updated ∧
      ∀ {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host} {store : Wasm.Store Host}
        {rest : Wasm.Program} {post : Wasm.Assertion Host},
        Wasm.wp module rest post store updated hostEnv →
        Wasm.wp module (moves.map (fun m => .localSet m.destSlot) ++ rest) post store
          {locals with values := moves.map Move.physical} hostEnv := by
  induction moves generalizing env locals with
  | nil =>
    refine ⟨locals, frame, ?_⟩
    intro module hostEnv store rest post goal
    simpa [← frame.empty] using goal
  | cons m ms ih =>
    obtain ⟨_, slot, atSlot, repr⟩ := typed m (by simp)
    obtain ⟨next, set, nextFrame⟩ := frame.write (.refl _) slot atSlot repr
    obtain ⟨updated, result, writes⟩ := ih (fun n mem => typed n (List.mem_cons_of_mem _ mem)) nextFrame
    refine ⟨updated, by simpa [List.reverse_cons, Fir.LeanIR.Impure.bind, List.append_assoc] using result, ?_⟩
    intro module hostEnv store rest post goal
    exact FirTalos.Concrete.wp_localSet_of_set set (writes goal)

open private FirTalos.Concrete.bindParamPairsFold_eq from FirTalos.ConcreteReuseCapacityCacheCorrectness

private theorem lookupPerm {first second : Env} (perm : first.Perm second)
    (unique : (first.map (·.1.name)).Nodup) (env : Env) (id : FVarId) :
    lookup (first ++ env) id = lookup (second ++ env) id := by
  induction perm with
  | nil => rfl
  | cons pair _ ih =>
    obtain ⟨candidate, value⟩ := pair
    simp [lookup, ih (List.nodup_cons.mp unique).2]
  | swap x y rest =>
    obtain ⟨a, value⟩ := x
    obtain ⟨b, other⟩ := y
    have different : b.name ≠ a.name := fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])
    by_cases first : a.name = id.name <;> by_cases second : b.name = id.name <;> simp_all [lookup]
  | trans p q hp hq => exact (hp unique).trans (hq ((p.map _).nodup_iff.mp unique))

/-- The production jump reads all operands before writing any destination.
The resulting break carries the source environment after simultaneous
parameter binding, including when a source slot is also a destination. -/
theorem unifiedJumpTransfer {program scope ctx result label args fn symbolic labels body witness env locals
    join values destination}
    (admitted : FirBlueprint.Contracts.UnifiedFragment.checkUnifiedCode program scope ctx.joins result
      (.jmp label args) = true)
    (source : Fir.Wasm.findJoinPoint? ctx.joins label = some join)
    (layout : LocalLayoutAligned ctx fn) (inputs : ConcreteStructuredValidationLocalsAgree ctx scope)
    (dests : ∀ p ∈ join.params.toList, ∀ k, checkedJoinParamKind join p = .ok k →
      getLocal ctx p.fvarId = .ok (.localGet p.fvarId, k))
    (unique : (join.params.toList.map (·.fvarId.name)).Nodup)
    (adapted : CodeAdapted ctx symbolic fn labels (.jmp label args) body)
    (frame : LocalFrame fn witness env locals) (operands : evalArgs env args = .ok values)
    (bound : bindParamsOver env join.params values = .ok destination) :
    ∃ depth updated, findLabel? labels label = some depth ∧ LocalFrame fn witness destination updated ∧
      ∀ (module : Wasm.Module) (hostEnv : Wasm.HostEnv Host) (store : Wasm.Store Host) (suffix : Wasm.Program),
        Wasm.wp module (body ++ suffix) (· = .Break depth store updated) store locals hostEnv := by
  obtain ⟨join', reads, found, plan, compiled⟩ := unifiedJumpCompiled admitted inputs
  have eq := Option.some.inj (found.symm.trans source)
  subst join'
  obtain ⟨tape, generated, numeric⟩ := adapted
  obtain rfl := Except.ok.inj (generated.symm.trans compiled)
  obtain ⟨ms, rows, typed, loaded, gets, sets⟩ := plan.moves frame layout inputs dests
    (FirBlueprint.Targets.ScalarFragment.scalarEvalArgs operands) symbolic labels
  rw [instructions_append, instructions_append, gets, sets] at numeric
  cases h : findLabel? labels label with
  | none => simp [instructions, instruction, h, Bind.bind, Except.bind, pure, Except.pure] at numeric
  | some depth =>
    have bodyEq : body = ms.map (fun m => .localGet m.sourceSlot) ++
        ms.reverse.map (fun m => .localSet m.destSlot) ++ [.br depth] := by
      simpa [instructions, instruction, h, Bind.bind, Except.bind, pure, Except.pure] using numeric.symm
    obtain ⟨updated, result, writes⟩ := parallelWrites ms.reverse (fun m mem => typed m (List.mem_reverse.mp mem)) frame
    simp only [List.map_reverse, List.reverse_reverse] at result
    let pairs := ms.map (fun m => (m.binder, m.value))
    have arity : join.params.size = values.size := by
      unfold bindParamsOver at bound
      split at bound
      · simpa using ‹(join.params.size == values.size) = true›
      · contradiction
    have envEq : destination = pairs.reverse ++ env := by
      simp only [bindParamsOver, arity, beq_self_eq_true, ↓reduceIte,
        FirTalos.Concrete.bindParamPairsFold_eq, Except.ok.injEq] at bound
      simpa only [pairs, rows] using bound.symm
    have names : (pairs.map (·.1.name)).Nodup := by
      unfold pairs
      rw [rows]
      simp only [List.map_map, Function.comp_def]
      change ((join.params.toList.zip values.toList).map ((·.fvarId.name) ∘ Prod.fst)).Nodup
      rw [← List.map_map, List.map_fst_zip (by simpa using Nat.le_of_eq arity)]
      exact unique
    refine ⟨depth, updated, rfl, ⟨?_, result.slots, result.empty⟩, ?_⟩
    · intro id value found
      rw [envEq, lookupPerm (List.reverse_perm pairs) (by simpa [List.map_reverse] using names)] at found
      exact result.related found
    · intro module hostEnv store suffix
      rw [bodyEq, List.append_assoc, List.append_assoc]
      have loads := moveLoads locals ms loaded
      have empty : {locals with values := []} = locals := by rw [← frame.empty]
      have transfer := @FirTalos.Concrete.wp_localGets Host module hostEnv
        (ms.reverse.map (fun m => .localSet m.destSlot) ++ .br depth :: suffix) (· = .Break depth store updated)
        store locals _ _ [] loads
      rw [empty] at transfer
      simp only [List.map_map, Function.comp_def] at transfer
      apply transfer
      simpa only [List.map_reverse, List.append_nil] using
        (writes (module := module) (hostEnv := hostEnv) (rest := .br depth :: suffix)
          (post := (· = .Break depth store updated)) (by simp [Wasm.wp_br_cons]))

end FirBlueprint.Targets.UnifiedFragment

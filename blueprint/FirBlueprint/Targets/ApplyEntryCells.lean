import Fir.LeanIR.Interpreter
import Fir.Wasm.Concrete.ClosureAllocationCorrectness
import FirBlueprint.Targets.RcBalance
import FirBlueprint.Targets.RcFlowTail

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem foldlM_retainOwnedValue_noHeap
    {values : List Value} {rt : RuntimeState}
    (noHeap : ∀ l, Value.object (.heap l) ∉ values) :
    values.foldlM (init := rt) retainOwnedValue = .ok rt := by
  induction values with
  | nil => rfl
  | cons val rest ih =>
    have hStep : retainOwnedValue rt val = .ok rt := by
      cases val with
      | object ref =>
        cases ref with
        | tagged _ => rfl
        | heap l => exact (noHeap l (List.mem_cons_self ..)).elim
      | usize _ | scalar _ | erased | reuseToken _ => rfl
    simp only [List.foldlM_cons, hStep, Bind.bind, Except.bind]
    exact ih (fun l h => noHeap l (List.mem_cons_of_mem val h))

/-- Taking a closure application from a runtime state whose heap is the exact
singleton `[(0, { semanticClosureCell fn arity caps with rc := owners })]`
with positive `owners` and no heap-valued captures succeeds and produces the
exact updated `RuntimeState` with singleton heap entry having
`rc := owners - 1` and `live := decide (1 < owners)` and all other fields
unchanged. -/
theorem applyEntry_take_singleton
    {before : RuntimeState} {fn : Name} {arity : Nat}
    {caps : Array Value} {owners : Nat}
    (heapEq : before.heap = [(0, { semanticClosureCell fn arity caps with rc := owners })])
    (positive : 0 < owners)
    (noHeap : ∀ l, Value.object (.heap l) ∉ caps.toList) :
    Fir.LeanIR.Impure.takeClosureApplication before 0 =
      .ok ({ before with
        heap := [(0, { semanticClosureCell fn arity caps with
          rc := owners - 1, live := decide (1 < owners) })] }, fn, arity, caps) := by
  have hNeZero : owners ≠ 0 := Nat.ne_of_gt positive
  unfold Fir.LeanIR.Impure.takeClosureApplication
  have hGet : getLiveCell before 0 =
      .ok { semanticClosureCell fn arity caps with rc := owners } := by
    simp [getLiveCell, heapEq, findCell?, semanticClosureCell]
  simp only [hGet, semanticClosureCell, Bind.bind, Except.bind,
    Bool.false_eq_true, ↓reduceIte, hNeZero]
  by_cases hOne : owners = 1
  · subst hOne
    simp [setCell, heapEq, replaceCell, semanticClosureCell, Pure.pure, Except.pure]
  · have hGt : 1 < owners := by omega
    let nextCell : HeapCell :=
      { object := .closure fn arity caps, rc := owners - 1, persistent := false, live := true }
    let mid : RuntimeState := { before with heap := [(0, nextCell)] }
    have hSet : setCell before 0 nextCell = .ok mid := by
      simp [setCell, heapEq, replaceCell, mid]
    have hFold : caps.foldlM (init := mid) retainOwnedValue = .ok mid := by
      rw [← Array.foldlM_toList]
      exact foldlM_retainOwnedValue_noHeap noHeap
    simp only [hOne, ↓reduceIte, hSet, hFold, hGt, decide_true, Pure.pure, Except.pure, mid,
      nextCell]

private theorem incValue_singleton
    {rt : RuntimeState} {cell : HeapCell} {n amount : Nat}
    (heapEq : rt.heap = [(0, { cell with rc := n })])
    (live : cell.live = true)
    (ordinary : cell.persistent = false) :
    incValue rt (.object (.heap 0)) amount true =
      .ok { rt with heap := [(0, { cell with rc := n + amount })] } := by
  simp [incValue, incLocation, getLiveCell, setCell, heapEq, findCell?, replaceCell,
    live, ordinary, Bind.bind, Except.bind]

private theorem decValue_singleton
    {rt : RuntimeState} {cell : HeapCell} {n amount : Nat}
    (heapEq : rt.heap = [(0, { cell with rc := n })])
    (live : cell.live = true)
    (ordinary : cell.persistent = false)
    (amountLt : amount < n) :
    decValue rt (.object (.heap 0)) amount true =
      .ok { rt with heap := [(0, { cell with rc := n - amount })] } := by
  induction amount generalizing rt n with
  | zero =>
    cases rt
    simp only at heapEq
    subst heapEq
    simp [decValue, pure, Except.pure]
  | succ amount ih =>
    have hOneLt : 1 < n := by omega
    have hFind : findCell? rt.heap 0 = some { cell with rc := n } := by
      simp [heapEq, findCell?]
    have hDec : decLocation rt 0 =
        .ok { rt with heap := [(0, { cell with rc := n - 1 })] } := by
      rw [decLocation_above_one rt 0 { cell with rc := n } hFind live ordinary hOneLt]
      simp [setCell, heapEq, replaceCell]
    simp only [decValue, List.replicate_succ, List.foldlM_cons, decValueOnce, hDec,
      Bind.bind, Except.bind]
    have hTail := ih (rt := { rt with heap := [(0, { cell with rc := n - 1 })] })
      (n := n - 1) rfl (by omega)
    simpa [decValue, decValueOnce, Nat.sub_sub, Nat.add_comm] using hTail

/-- Executing a balanced `rcPrefix` on location `0` from a runtime state whose
heap is the exact singleton `[(0, { cell with rc := start })]` (live and
non-persistent) takes `steps.length` interpreter steps and updates only the
singleton cell's reference count to `owners`, preserving all other runtime
fields. -/
theorem rcPrefix_singleton_steps
    {program : Fir.LeanIR.ImpureProgram} {env : Env} {joins : JoinEnv}
    {frames : List Frame} {rt : RuntimeState} {x : FVarId}
    {steps : List (Bool × Nat)} {k : LCNF.Code .impure}
    {cell : HeapCell} {start owners : Nat}
    (lookupX : lookupValue env x = .ok (.object (.heap 0)))
    (heapEq : rt.heap = [(0, { cell with rc := start })])
    (live : cell.live = true)
    (ordinary : cell.persistent = false)
    (balance : rcBalance start steps = some owners)
    (externals : ExternalImpl) :
    ExecSteps externals steps.length
      { program, control := .code (rcPrefix x steps k), env, joins, frames, runtime := rt }
      { program, control := .code k, env, joins, frames,
        runtime := { rt with heap := [(0, { cell with rc := owners })] } } := by
  induction steps generalizing rt start with
  | nil =>
    cases Option.some.inj balance
    have hRt : { rt with heap := [(0, { cell with rc := owners })] } = rt := by
      cases rt
      simp only at heapEq
      subst heapEq
      rfl
    rw [hRt]
    exact .refl _
  | cons step rest ih =>
    obtain ⟨isInc, amount⟩ := step
    cases isInc with
    | true =>
      rw [rcBalance] at balance
      split at balance
      · have hStep :
            executeStep externals
              { program, control := .code (rcPrefix x ((true, amount) :: rest) k),
                env, joins, frames, runtime := rt } =
              .next
              { program, control := .code (rcPrefix x rest k),
                env, joins, frames,
                runtime := { rt with heap := [(0, { cell with rc := start + amount })] } } := by
          simp [rcPrefix, executeStep, coreStep, lookupX,
            incValue_singleton heapEq live ordinary]
        have hTail := ih (rt := { rt with heap := [(0, { cell with rc := start + amount })] })
          (start := start + amount) rfl balance
        simpa only [List.length_cons] using ExecSteps.step hStep hTail
      · contradiction
    | false =>
      rw [rcBalance] at balance
      split at balance
      · rename_i hLt
        have hStep :
            executeStep externals
              { program, control := .code (rcPrefix x ((false, amount) :: rest) k),
                env, joins, frames, runtime := rt } =
              .next
              { program, control := .code (rcPrefix x rest k),
                env, joins, frames,
                runtime := { rt with heap := [(0, { cell with rc := start - amount })] } } := by
          simp [rcPrefix, executeStep, coreStep, lookupX,
            decValue_singleton heapEq live ordinary hLt]
        have hTail := ih (rt := { rt with heap := [(0, { cell with rc := start - amount })] })
          (start := start - amount) rfl balance
        simpa only [List.length_cons] using ExecSteps.step hStep hTail
      · contradiction

/-- Starting from the empty runtime state `{}`, executing a partial
application `pap` followed by a balanced `rcPrefix` of length `steps.length`
reaches the exact singleton runtime state `before` with heap
`[(0, { semanticClosureCell target.name target.params.size caps with rc := owners })]`
and `nextLocation := 1` (and default `globals`, `world`, `trace`), from which
`takeClosureApplication before 0` returns
`.ok (after, target.name, target.params.size, caps)` with `after` having exact
singleton heap entry `rc := owners - 1` and `live := decide (1 < owners)` and
unchanged other fields. -/
theorem applyEntry_pap_rc_take_empty
    {program : Fir.LeanIR.ImpureProgram} {env : Env}
    {pap : LCNF.LetDecl .impure} {target : LCNF.Decl .impure}
    {fixed : Array (LCNF.Arg .impure)} {caps : Array Value}
    {steps : List (Bool × Nat)} {owners : Nat} {k : LCNF.Code .impure}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : program.findDecl? target.name = some target)
    (evaluated : evalArgs env fixed = .ok caps)
    (under : caps.size < target.params.size)
    (balance : rcBalance 1 steps = some owners)
    (noHeap : ∀ l, Value.object (.heap l) ∉ caps.toList) :
    let before : RuntimeState :=
      { heap := [(0, { semanticClosureCell target.name target.params.size caps with
          rc := owners })]
        nextLocation := 1 }
    let after : RuntimeState :=
      { before with
        heap := [(0, { semanticClosureCell target.name target.params.size caps with
          rc := owners - 1, live := decide (1 < owners) })] }
    (∀ externals,
      ExecSteps externals (steps.length + 1)
        { program, control := .code (.let pap (rcPrefix pap.fvarId steps k)),
          env, runtime := {} }
        { program, control := .code k,
          env := bind env pap.fvarId (.object (.heap 0)),
          runtime := before }) ∧
    Fir.LeanIR.Impure.takeClosureApplication before 0 =
      .ok (after, target.name, target.params.size, caps) := by
  have positive : 0 < owners := (rcBalance_accounting Nat.zero_lt_one (by decide) balance).1
  have notFull : ¬ caps.size ≥ target.params.size := Nat.not_le.mpr under
  refine ⟨?_, applyEntry_take_singleton rfl positive noHeap⟩
  intro externals
  have hPap :
      executeStep externals
        { program, control := .code (.let pap (rcPrefix pap.fvarId steps k)),
          env, runtime := {} } =
        .next
        { program, control := .code (rcPrefix pap.fvarId steps k),
          env := bind env pap.fvarId (.object (.heap 0)),
          runtime := semanticClosureResult {} target.name target.params.size caps } := by
    simp [executeStep, coreStep, evalLetValue, producer, evaluated, targetFound, notFull,
      Bind.bind, Except.bind, Pure.pure, Except.pure, alloc_closure_eq]
  have hLookup : lookupValue (bind env pap.fvarId (.object (.heap 0))) pap.fvarId =
      .ok (.object (.heap 0)) := by
    simp [lookupValue]
  have hRc :=
    rcPrefix_singleton_steps
      (program := program) (joins := []) (frames := []) (k := k)
      (rt := semanticClosureResult {} target.name target.params.size caps)
      (cell := semanticClosureCell target.name target.params.size caps)
      (start := 1) hLookup rfl rfl rfl balance externals
  exact .step hPap hRc

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

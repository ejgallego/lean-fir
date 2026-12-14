import FirBlueprint.Targets.PairInvariant

/-! Source-only current frame and environment safety for `Invocation.Residual`.
Every heap reference occurring in the active environment or in a saved caller
frame environment is location `0`. After consumption when `owners = 1`, cell `0`
is dead while the stale `c` binding remains in `callerEnv`; every remaining
executable return operand and saved `Frame.bind` destination/continuation looks
up `q.answer` (a tagged value) and never reads location `0`. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem mem_of_lookup {env : Env} {v : FVarId} {val : Value}
    (found : lookup env v = some val) : ∃ w, (w, val) ∈ env := by
  induction env with
  | nil => simp [lookup] at found
  | cons entry rest ih =>
    rcases entry with ⟨w, u⟩
    simp only [lookup] at found
    split at found
    · cases found
      exact ⟨w, List.mem_cons_self ..⟩
    · obtain ⟨w', hw'⟩ := ih found
      exact ⟨w', List.mem_cons_of_mem _ hw'⟩

private theorem answer_ne_heap (q : Invocation) (loc : Location) :
    q.answer ≠ .object (.heap loc) := by
  cases h : q.first <;> simp [Invocation.answer, Invocation.left, Invocation.right, h]

private theorem callerEnv_heapRef_zero (q : Invocation) {v : FVarId} {loc : Location}
    (mem : (v, Value.object (.heap loc)) ∈ q.callerEnv) : loc = 0 := by
  simp only [Invocation.callerEnv, Invocation.parameters, Invocation.left, Invocation.right,
    Fir.LeanIR.Impure.bind, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    Value.object.injEq, ObjectRef.heap.injEq] at mem
  rcases mem with ⟨_, rfl⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · rfl
  · cases h
  · cases h

private theorem calleeEnv_no_heapRef (q : Invocation) {v : FVarId} {loc : Location} :
    (v, Value.object (.heap loc)) ∉ q.calleeEnv := by
  simp [Invocation.calleeEnv, Invocation.left, Invocation.right, Fir.LeanIR.Impure.bind]

private theorem rcPrefix_ne_return (v : FVarId) (rest : List (Bool × Nat))
    (decl : LCNF.LetDecl .impure) (cont : LCNF.Code .impure) (retVar : FVarId) :
    rcPrefix v rest (.let decl cont) ≠ .return retVar := by
  cases rest with
  | nil => simp [rcPrefix]
  | cons step tail =>
    rcases step with ⟨isInc, amount⟩
    cases isInc <;> simp [rcPrefix]

/-- Every heap reference occurring in the active environment of a residual state
points to location `0`. -/
theorem residual_env_heapRef_zero {q : Invocation} {s : MachineState}
    (h : q.Residual s) {v : FVarId} {loc : Location}
    (mem : (v, Value.object (.heap loc)) ∈ s.env) :
    loc = 0 := by
  cases h with
  | counts _ _ _ _ _ | pending =>
    exact callerEnv_heapRef_zero q mem
  | inside | yielded =>
    exact (calleeEnv_no_heapRef q mem).elim
  | resumed | finished =>
    simp only [Invocation.resumed, Invocation.finished, Fir.LeanIR.Impure.bind, List.mem_cons,
      Prod.mk.injEq] at mem
    rcases mem with ⟨_, hAns⟩ | memCaller
    · exact (answer_ne_heap q loc hAns.symm).elim
    · exact callerEnv_heapRef_zero q memCaller

/-- Any lookup in the active environment of a residual state that returns a
heap reference returns location `0`. -/
theorem residual_env_lookup_heapRef_zero {q : Invocation} {s : MachineState}
    (h : q.Residual s) {v : FVarId} {loc : Location}
    (found : lookup s.env v = some (.object (.heap loc))) :
    loc = 0 := by
  obtain ⟨_, mem⟩ := mem_of_lookup found
  exact residual_env_heapRef_zero h mem

/-- Every frame on the stack of a residual state is `q.saved`, i.e.,
`.bind r (.return r) q.callerEnv []`. -/
theorem residual_frame_eq_saved {q : Invocation} {s : MachineState}
    (h : q.Residual s) {f : Frame} (mem : f ∈ s.frames) :
    f = q.saved := by
  cases h with
  | counts _ _ _ _ _ | resumed | finished =>
    simp [Invocation.counted, Invocation.resumed, Invocation.finished] at mem
  | pending | inside | yielded =>
    simpa [Invocation.pending, Invocation.inside, Invocation.yielded] using mem

/-- Every heap reference occurring in the saved caller environment of a
`Frame.bind` frame in a residual state points to location `0`. -/
theorem residual_savedEnv_heapRef_zero {q : Invocation} {s : MachineState}
    (h : q.Residual s) {dest : FVarId} {cont : LCNF.Code .impure}
    {savedEnv : Env} {joins : JoinEnv}
    (frameMem : Frame.bind dest cont savedEnv joins ∈ s.frames)
    {v : FVarId} {loc : Location}
    (mem : (v, Value.object (.heap loc)) ∈ savedEnv) :
    loc = 0 := by
  have hSaved := residual_frame_eq_saved h frameMem
  simp only [Invocation.saved, Frame.bind.injEq] at hSaved
  rcases hSaved with ⟨_, _, rfl, _⟩
  exact callerEnv_heapRef_zero q mem

/-- Any lookup in the saved caller environment of a `Frame.bind` frame in a
residual state that returns a heap reference returns location `0`. -/
theorem residual_savedEnv_lookup_heapRef_zero {q : Invocation} {s : MachineState}
    (h : q.Residual s) {dest : FVarId} {cont : LCNF.Code .impure}
    {savedEnv : Env} {joins : JoinEnv}
    (frameMem : Frame.bind dest cont savedEnv joins ∈ s.frames)
    {v : FVarId} {loc : Location}
    (found : lookup savedEnv v = some (.object (.heap loc))) :
    loc = 0 := by
  obtain ⟨_, mem⟩ := mem_of_lookup found
  exact residual_savedEnv_heapRef_zero h frameMem mem

/-- At any `.return retVar` control in a residual state, looking up `retVar`
in the active environment yields `q.answer` and never a heap reference. -/
theorem residual_return_lookup {q : Invocation} {s : MachineState}
    (h : q.Residual s) {retVar : FVarId}
    (atReturn : s.control = .code (.return retVar)) :
    lookup s.env retVar = some q.answer ∧
      ∀ loc, lookup s.env retVar ≠ some (.object (.heap loc)) := by
  have hLookup : lookup s.env retVar = some q.answer := by
    cases h with
    | counts n rest _ _ _ =>
      simp only [Invocation.counted, Control.code.injEq] at atReturn
      exact (rcPrefix_ne_return c rest applyPair (.return r) retVar atReturn).elim
    | pending =>
      simp [Invocation.pending] at atReturn
    | inside =>
      simp only [Invocation.inside, Control.code.injEq, LCNF.Code.return.injEq] at atReturn
      subst atReturn
      cases hFirst : q.first <;>
        simp [Invocation.inside, Invocation.calleeEnv, Invocation.answer,
          Invocation.left, Invocation.right, hFirst, Fir.LeanIR.Impure.bind, lookup, x, y]
    | yielded =>
      simp [Invocation.yielded] at atReturn
    | resumed =>
      simp only [Invocation.resumed, Control.code.injEq, LCNF.Code.return.injEq] at atReturn
      subst atReturn
      simp [Invocation.resumed]
    | finished =>
      simp [Invocation.finished] at atReturn
  refine ⟨hLookup, fun loc hEq => ?_⟩
  rw [hLookup] at hEq
  exact answer_ne_heap q loc (Option.some.inj hEq)

/-- At any `.yielded val` control in a residual state, the yielded value is
`q.answer` and never a heap reference. -/
theorem residual_yielded_value {q : Invocation} {s : MachineState}
    (h : q.Residual s) {val : Value}
    (atYield : s.control = .yielded val) :
    val = q.answer ∧ ∀ loc, val ≠ .object (.heap loc) := by
  have hVal : val = q.answer := by
    cases h with
    | counts _ _ _ _ _ => simp [Invocation.counted] at atYield
    | pending => simp [Invocation.pending] at atYield
    | inside => simp [Invocation.inside] at atYield
    | yielded =>
      simpa [Invocation.yielded, Control.yielded.injEq] using atYield.symm
    | resumed => simp [Invocation.resumed] at atYield
    | finished =>
      simpa [Invocation.finished, Control.yielded.injEq] using atYield.symm
  refine ⟨hVal, fun loc hEq => ?_⟩
  rw [hVal] at hEq
  exact answer_ne_heap q loc hEq

/-- Every saved `Frame.bind` frame in a residual state binds destination `r`
with continuation `.return r`; resuming it with any non-heap value `val` makes
its return continuation look up `val` directly, bypassing any stale heap
reference in `savedEnv`. -/
theorem residual_saved_bind_return_lookup {q : Invocation} {s : MachineState}
    (h : q.Residual s) {dest : FVarId} {cont : LCNF.Code .impure}
    {savedEnv : Env} {joins : JoinEnv}
    (frameMem : Frame.bind dest cont savedEnv joins ∈ s.frames)
    {val : Value} (notHeap : ∀ loc, val ≠ .object (.heap loc)) :
    dest = r ∧ cont = .return dest ∧
      lookup (bind savedEnv dest val) dest = some val ∧
      ∀ loc, lookup (bind savedEnv dest val) dest ≠ some (.object (.heap loc)) := by
  have hSaved := residual_frame_eq_saved h frameMem
  simp only [Invocation.saved, Frame.bind.injEq] at hSaved
  rcases hSaved with ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, rfl, lookup_bind_self .., fun loc hEq => ?_⟩
  rw [lookup_bind_self] at hEq
  exact notHeap loc (Option.some.inj hEq)

/-- If location `0` is dead in a residual state, then `q.owners = 1` and the
state is already past consumption (`inside`, `yielded`, `resumed`, or
`finished`). -/
theorem residual_dead_cell_post_consumption {q : Invocation} {s : MachineState}
    (h : q.Residual s) {cell : HeapCell}
    (atZero : findCell? s.runtime.heap 0 = some cell)
    (dead : cell.live = false) :
    q.owners = 1 ∧
      (s = q.inside ∨ s = q.yielded ∨ s = q.resumed ∨ s = q.finished) := by
  have hPos : 0 < q.owners :=
    (rcBalance_accounting Nat.zero_lt_one (by decide) q.balanced).1
  cases h with
  | counts n rest _ _ _ =>
    simp [Invocation.counted, Invocation.liveHeap, findCell?,
      Fir.Wasm.Concrete.semanticClosureCell] at atZero
    subst atZero
    simp at dead
  | pending =>
    simp [Invocation.pending, Invocation.liveHeap, findCell?,
      Fir.Wasm.Concrete.semanticClosureCell] at atZero
    subst atZero
    simp at dead
  | inside =>
    simp [Invocation.inside, Invocation.consumed, findCell?,
      Fir.Wasm.Concrete.semanticClosureCell] at atZero
    subst atZero
    have hNotGt : ¬ (1 < q.owners) := by simpa [decide_eq_false_iff_not] using dead
    exact ⟨by omega, Or.inl rfl⟩
  | yielded =>
    simp [Invocation.yielded, Invocation.inside, Invocation.consumed, findCell?,
      Fir.Wasm.Concrete.semanticClosureCell] at atZero
    subst atZero
    have hNotGt : ¬ (1 < q.owners) := by simpa [decide_eq_false_iff_not] using dead
    exact ⟨by omega, Or.inr (Or.inl rfl)⟩
  | resumed =>
    simp [Invocation.resumed, Invocation.consumed, findCell?,
      Fir.Wasm.Concrete.semanticClosureCell] at atZero
    subst atZero
    have hNotGt : ¬ (1 < q.owners) := by simpa [decide_eq_false_iff_not] using dead
    exact ⟨by omega, Or.inr (Or.inr (Or.inl rfl))⟩
  | finished =>
    simp [Invocation.finished, Invocation.resumed, Invocation.consumed, findCell?,
      Fir.Wasm.Concrete.semanticClosureCell] at atZero
    subst atZero
    have hNotGt : ¬ (1 < q.owners) := by simpa [decide_eq_false_iff_not] using dead
    exact ⟨by omega, Or.inr (Or.inr (Or.inr rfl))⟩

/-- When location `0` is dead in a residual state (`owners = 1`, after
consumption), no count or closure-call operation remains: the current control
is either a `.return retVar` whose active lookup yields `q.answer` (never a
heap reference) or a `.yielded q.answer` (never a heap reference), and any
saved `Frame.bind` frame resumes into `.return dest` whose lookup in
`bind savedEnv dest q.answer` yields `q.answer` (never a heap reference). Stale
bindings to location `0` in `callerEnv` are never read. -/
theorem residual_dead_cell_return_safety {q : Invocation} {s : MachineState}
    (h : q.Residual s) {cell : HeapCell}
    (atZero : findCell? s.runtime.heap 0 = some cell)
    (dead : cell.live = false) :
    q.owners = 1 ∧
      ((∃ retVar, s.control = .code (.return retVar) ∧
          lookup s.env retVar = some q.answer ∧
          ∀ loc, lookup s.env retVar ≠ some (.object (.heap loc))) ∨
       (∃ val, s.control = .yielded val ∧
          val = q.answer ∧
          ∀ loc, val ≠ .object (.heap loc))) ∧
      (∀ f ∈ s.frames, ∃ dest savedEnv joins,
          f = .bind dest (.return dest) savedEnv joins ∧
          dest = r ∧
          lookup (bind savedEnv dest q.answer) dest = some q.answer ∧
          ∀ loc, lookup (bind savedEnv dest q.answer) dest ≠ some (.object (.heap loc))) := by
  obtain ⟨hOwners, hPost⟩ := residual_dead_cell_post_consumption h atZero dead
  refine ⟨hOwners, ?_, ?_⟩
  · rcases hPost with rfl | rfl | rfl | rfl
    · refine Or.inl ⟨if q.first then x else y, rfl, ?_⟩
      exact residual_return_lookup h rfl
    · refine Or.inr ⟨q.answer, rfl, ?_⟩
      exact residual_yielded_value h rfl
    · refine Or.inl ⟨r, rfl, ?_⟩
      exact residual_return_lookup h rfl
    · refine Or.inr ⟨q.answer, rfl, ?_⟩
      exact residual_yielded_value h rfl
  · intro f frameMem
    have hSaved := residual_frame_eq_saved h frameMem
    subst hSaved
    obtain ⟨hDest, hCont, hLookup, hNoHeap⟩ :=
      residual_saved_bind_return_lookup h frameMem (answer_ne_heap q)
    exact ⟨r, q.callerEnv, [], rfl, hDest, hLookup, hNoHeap⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

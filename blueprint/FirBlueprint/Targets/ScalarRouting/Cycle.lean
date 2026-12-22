import FirBlueprint.Targets.ScalarRouting.Correctness

/-!
# Finite witnesses for infinite runs

A repeated request on its own proves nothing. Start a second execution
at the first request, without any callers. If it reaches the same
request again after a positive number of steps, this call is nested.
Both executions use the ordinary LCNF interpreter.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.SourceFuel

namespace Fir.Scalar

variable {p : ImpureProgram} {e name : Name} {xs vs : Array Value} {i j : Nat}
  {s t : MachineState}

/-- The request about to be entered at step `i`, if any. -/
def requestAt (p : ImpureProgram) (e : Name) (xs : Array Value) (i : Nat) :
    Option (Name × Array Value) :=
  match runProgram i rejectExternals p e xs with
  | .outOfFuel s => match s.control with
    | .invokeName name vs => some (name, vs)
    | _ => none
  | .done _ => none

/-- The two numbers locate a request and give the number of steps
*after entering it* to reach that request again in isolation. -/
def cycleAt (p : ImpureProgram) (e : Name) (xs : Array Value) (i j : Nat) : Bool :=
  match requestAt p e xs i with
  | some (name, vs) => requestAt p name vs (j+1) == some (name, vs)
  | none => false

private theorem request_iff :
    requestAt p e xs i = some (name, vs) ↔
      ∃ s, ExecSteps rejectExternals i (initialState p e xs) s ∧
        s.control = .invokeName name vs := by
  simp only [requestAt, ← exhausted_iff, runProgram]
  cases h : run i rejectExternals (initialState p e xs) with
  | done => simp
  | outOfFuel s => cases ctrl : s.control <;> simp [ctrl]

private theorem cycle_iff :
    cycleAt p e xs i j = true ↔
      ∃ name vs, requestAt p e xs i = some (name, vs) ∧
        requestAt p name vs (j+1) = some (name, vs) := by
  unfold cycleAt
  cases requestAt p e xs i with
  | none => simp
  | some r => rcases r with ⟨n, vs⟩; simp [and_assoc]

private theorem freshStep (live : Active p s) (empty : s.runtime = {})
    (staged : s.control = .invokeName name vs) :
    ∃ t, t.frames = [] ∧ executeStep rejectExternals (initialState p name vs) = .next t ∧
      executeStep rejectExternals s = .next (withFrameSuffix t s.frames) := by
  have ready := live.ready
  rw [staged, Ready] at ready
  obtain ⟨d, body, found, code, arity, positive⟩ := ready
  obtain ⟨env, enter⟩ := enterAt staged (live.program.symm ▸ found) code arity positive
  have start : initialState p name vs = {s with env := [], joins := [], frames := []} := by
    simp [initialState, staged, live.program, empty]
  have full : coreStep s = _ := enter s.env s.joins s.frames s.runtime
  refine ⟨{s with control := .code body, env, joins := [], frames := []}, rfl, ?_, ?_⟩
  · simp only [start, executeStep, enter]
  · simp only [executeStep, full]
    rfl

private theorem repeatCall (frag : Fragment p)
    (again : requestAt p name vs (j+1) = some (name, vs)) (n : Nat) {s : MachineState}
    (live : Active p s) (empty : s.runtime = {}) (staged : s.control = .invokeName name vs) :
    ∃ u, run n rejectExternals s = .outOfFuel u := by
  obtain ⟨last, steps, eq⟩ := request_iff.mp again
  obtain ⟨middle, _, first, above⟩ := freshStep live empty staged
  have segment : ExecSteps rejectExternals (j+1) s (withFrameSuffix last s.frames) := by
    cases steps with
    | step head tail =>
      rw [first] at head
      cases head
      exact .step above (FirTalos.Correctness.ExecSteps.withFrameSuffix tail)
  by_cases small : n ≤ j+1
  · obtain ⟨u, hit, _⟩ := exhausted_before segment small
    exact ⟨u, hit⟩
  obtain ⟨active, same⟩ := live.after frag segment
  rw [← Nat.add_sub_of_le (Nat.le_of_not_ge small), run_after_steps segment]
  exact repeatCall frag again (n - (j+1)) active (same.trans empty) eq
termination_by n

variable {ks : Array AbiKind} {root : AbiKind}

/-- Source divergence from two finite executions. This direction only
needs saturated entry and the routing syntax. -/
theorem Active.diverges (frag : Fragment p) (entry : Active p (initialState p e xs {}))
    (hit : cycleAt p e xs i j = true) (n : Nat) :
    ∃ u, runProgram n rejectExternals p e xs = .outOfFuel u := by
  obtain ⟨name, vs, reached, again⟩ := cycle_iff.mp hit
  obtain ⟨t, steps, ctrl⟩ := request_iff.mp reached
  by_cases small : n ≤ i
  · obtain ⟨u, hit, _⟩ := exhausted_before steps small
    exact ⟨u, hit⟩
  obtain ⟨live, empty⟩ := entry.after frag steps
  rw [runProgram, ← Nat.add_sub_of_le (Nat.le_of_not_ge small), run_after_steps steps]
  exact repeatCall frag again _ live empty ctrl

/-- A nonreturning call never consults the caller, even when the
suspended frames and the pre-existing runtime are arbitrary. This is
a source statement. Compiled entry still starts in a fresh store. -/
theorem Active.safeOfCycle (frag : Fragment p) (entry : Active p (initialState p e xs {}))
    (hit : cycleAt p e xs i j = true) (rt : RuntimeState) (fs : List Frame) :
    Safety.Safe NamedSafety.closed (fun _ => False)
      {(initialState p e xs rt) with frames := fs} := by
  obtain ⟨src, start, all⟩ := forever_of_no_result (init := initialState p e xs) (by
    rintro ⟨n, obs, done⟩
    obtain ⟨_, out⟩ := entry.diverges frag hit n
    cases done.symm.trans out)
  apply Safety.invariant (I := fun u =>
    ∃ n, u = {src.state n with runtime := rt, frames := (src.state n).frames ++ fs})
  · rintro u ⟨n, rfl⟩
    obtain ⟨live, empty⟩ := entry.after frag (exhausted_iff.mp (all n))
    have move := (live.next frag (src.step_next n)).2.2
    exact .internal (move.replay empty rt fs) ⟨n+1, rfl⟩
  · exact ⟨0, by rw [start]; rfl⟩

/-- A finite certificate suffices for a matched infinite execution. -/
theorem Preserves.ofCycle {c st index fn abi inputs}
    (proof : Preserves p e c st index fn abi xs inputs) (hit : cycleAt p e xs i j = true) :
    MatchedLoop p e c st index fn abi xs inputs := by
  apply proof.diverges
  rintro ⟨n, obs, done⟩
  obtain ⟨_, out⟩ := proof.initial.diverges proof.fragment hit n
  cases done.symm.trans out

private theorem typedPrefix {post : Value → Prop} {pool : List Value}
    (valid : NamedProgress.Valid p (TypedCalls p pool) (FromInput p pool))
    (start : NamedProgress.State (FromInput p pool) p (TypedCalls p pool) post s)
    (steps : ExecSteps rejectExternals i s t) :
    NamedProgress.State (FromInput p pool) p (TypedCalls p pool) post t := by
  induction steps with
  | refl => exact start
  | step step _ ih =>
    rcases start.advances valid with advance | miss
    · exact ih (advance.preserve _ (executeStep_sound
        (show rejectExternals.Implements NamedSafety.closed from by
          intro _ _ _ bad; contradiction) step))
    · rw [miss.faults rejectExternals] at step
      contradiction

/-- Each request selects a declaration and, for every parameter,
one of the original inputs. The set is finite even when the stack grows. -/
private theorem inventory (source : Entry p e ks root)
    (typed : SemanticValuesAtAbi ks.toList xs.toList) :
    {r | ∃ n, requestAt p e xs n = some r}.Finite := by
  let D := {d // d ∈ p.decls.toList}
  let V := {v // v ∈ xs.toList}
  let _ : Finite D := p.decls.toList.finite_toSet
  let _ : Finite V := xs.toList.finite_toSet
  let requests : (Σ d : D, Fin d.val.params.size → V) → Name × Array Value :=
    fun r => (r.1.val.name, Array.ofFn fun k => (r.2 k).val)
  apply (Set.finite_range requests).subset
  rintro ⟨name, vs⟩ ⟨n, reached⟩
  obtain ⟨u, steps, ctrl⟩ := request_iff.mp reached
  obtain ⟨_, _, active, _⟩ := typedPrefix (typedValid source.validated source.fragment)
    (.initial (source.initial typed).2) steps
  rw [ctrl] at active
  cases active with
  | entry use =>
    cases use with
    | @invoke _ callee _ sig _ _ here _ _ arity _ args fromPool =>
      have eq : callee.name = name := eq_of_beq
        (Array.find?_some (p := fun d : LCNF.Decl .impure => d.name == name) here)
      have len : callee.params.size = vs.size := by
        simpa [declarationParameterKinds?_size_of_some arity] using args.length
      let d : D := ⟨callee, Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some here)⟩
      let row : Fin callee.params.size → V := fun k =>
        ⟨vs[k.cast len], fromPool _ (Array.mem_toList_iff.mpr (by simp))⟩
      refine ⟨⟨d, row⟩, Prod.ext eq ?_⟩
      change (Array.ofFn fun k => (row k).val) = vs
      ext i <;> simp [len, row]

private theorem repeats {α : Type} {f : Nat → α} {s : Set α}
    (fin : s.Finite) (mem : ∀ n, f n ∈ s) : ∃ i j, i < j ∧ f i = f j := by
  let _ : Finite s := fin
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite fun n => (⟨f n, mem n⟩ : s)
  have same : f i = f j := congrArg Subtype.val eq
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact ⟨i, j, lt, same⟩
  · exact ⟨j, i, gt, same.symm⟩

/-- Any later request in a nonreturning activation occurs at the same
offset when the first call is replayed with the empty stack. -/
private theorem replay {src : SourceRun rejectExternals} {m : Nat}
    (frag : Fragment p) (live : ∀ n, Active p (src.state n))
    (fresh : (src.state i).runtime = {})
    (first : (src.state i).control = .invokeName name vs)
    (stays : Pending src (i+1)) (later : i < m)
    (second : (src.state m).control = .invokeName name vs) :
    ∃ j, requestAt p name vs (j+1) = some (name, vs) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le later
  obtain ⟨solo, start, eq⟩ := stays.trim fun n =>
    ((live n).next frag (src.step_next n)).2.2.trim
  obtain ⟨t, nil, freshStep, fullStep⟩ := freshStep (live i) fresh first
  have one : src.state (i+1) = withFrameSuffix t (src.state i).frames :=
    ExecResult.next.inj ((show executeStep rejectExternals _ = .next _ from
      src.step_next i).symm.trans fullStep)
  have beginAt : solo.state 0 = t := by
    rw [start, one]
    simp only [withFrameSuffix, ← nil]
    rfl
  rw [eq] at second
  refine ⟨j, request_iff.mpr ⟨solo.state j, .step freshStep ?_, second⟩⟩
  simpa [beginAt] using sourceWindow (src := solo) 0 j

/-- Every infinite run admits finite evidence. The proof only counts
requests on a chain of calls that never return to their caller. -/
theorem Entry.cycle (source : Entry p e ks root)
    (typed : SemanticValuesAtAbi ks.toList xs.toList)
    (forever : ∀ n, ∃ u, runProgram n rejectExternals p e xs = .outOfFuel u) :
    ∃ i j, cycleAt p e xs i j = true := by
  obtain ⟨src, start, eq⟩ := forever_of_no_result (init := initialState p e xs) (by
    rintro ⟨n, obs, done⟩
    obtain ⟨_, hit⟩ := forever n
    cases done.symm.trans hit)
  have initial := (source.initial typed).1
  have live (n) := initial.after source.fragment (exhausted_iff.mp (eq (n+1)))
  have first : executeStep rejectExternals (initialState p e xs) = .next (src.state 1) :=
    start ▸ src.step_next 0
  obtain ⟨_, _, found, code, arity, pos⟩ := initial.ready
  obtain ⟨_, entered, _⟩ := entering first (name := e) (vs := xs) rfl found code arity pos
  obtain ⟨seq, chain⟩ := pendingCalls (afterEntry src) (fun n => (live n).1)
    (show (src.state 1).control = .code _ from by rw [entered]) (by
      change (src.state 1).frames = []
      rw [entered]; rfl)
  choose name args stage using fun n => (chain n).2.1
  have seen (n) : requestAt p e xs (seq n+1) = some (name n, args n) :=
    request_iff.mpr ⟨_, exhausted_iff.mp (eq _), stage n⟩
  obtain ⟨a, b, lt, same⟩ := repeats (f := fun n => (name n, args n))
    (inventory source typed) fun n => ⟨_, seen n⟩
  have later : seq a < seq b := strictMono_nat_of_lt_succ (fun n => (chain n).1) lt
  obtain ⟨nameEq, argsEq⟩ := Prod.mk.inj same
  have second := stage b
  rw [← nameEq, ← argsEq] at second
  obtain ⟨j, again⟩ := replay source.fragment (src := afterEntry src) (fun n => (live n).1)
    (live _).2 (stage a) (chain a).2.2.1 later second
  exact ⟨_, _, cycle_iff.mpr ⟨_, _, seen a, again⟩⟩

/-- Exact for the wrapper, including its domain check. A cycle may
be real in LCNF even when a caller supplied a value outside the ABI. -/
theorem Artifact.exhaustion_iff {xs : Array Value}
    (a : Artifact p e) (host : ConcreteExternalImpl) :
    (∀ gas, a.run? host xs gas = some .OutOfFuel) ↔
      SemanticValuesAtAbi a.params.toList xs.toList ∧
        ∃ i j, cycleAt p e xs i j = true := by
  constructor
  · intro all
    obtain ⟨_, _, _, _, _, enc, loop, _⟩ := a.exhaustion host all
    have typed := a.encodes_iff.mp ⟨_, enc⟩
    exact ⟨typed, a.correct.source.cycle typed fun n => ⟨_, loop.source n⟩⟩
  · rintro ⟨typed, i, j, checked⟩
    rcases a.agreement host typed with ⟨_, all⟩ | ⟨_, _, _, ⟨⟨n, src⟩, _⟩, _⟩
    · exact all
    have source := a.correct.source
    obtain ⟨_, out⟩ := (source.initial typed).1.diverges source.fragment checked n
    cases (src n le_rfl).symm.trans out

end Fir.Scalar

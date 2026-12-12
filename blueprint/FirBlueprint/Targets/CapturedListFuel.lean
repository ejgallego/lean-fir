import FirBlueprint.Targets.CapturedListLayout

/-! Talos fuel for the captured recursive list bodies. The conditional
arms consume one level each. The recursive call consumes one more. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

open FirBlueprint.Targets.NumericBody

variable {m : Wasm.Module} {env : Wasm.HostEnv Host} {st : Wasm.Store Host}
  {idx fuel : Nat} {summing : Bool} {fn : Wasm.HostFn Host}
  {arg output : Wasm.Value} {ls : Wasm.Locals} {p : Prop}

/-- Out-of-fuel is the only result that can change with more nesting
fuel. These fragments cannot transfer control through a tail call. -/
private def Tracks (p : Prop) : Wasm.Continuation Host → Prop
  | .OutOfFuel => p
  | .ReturnCall .. => False
  | _ => ¬p

private theorem unaryCall (link : Unary m env idx fn)
    (read : fn.invoke st [arg] = .Return [output] st) (fuel : Nat) :
    Wasm.run fuel m idx st [arg] env = .Success [output] st := by
  obtain ⟨⟨imp, found, params, results⟩, host⟩ := link
  simp [Wasm.run, found, host, params, results, read]

private theorem imported {imp} (found : m.imports[idx]? = some imp) :
    Wasm.run fuel m idx st ls.values env ≠ .OutOfFuel := by
  rw [Wasm.run, found]
  simp only
  split
  · simp
  · split <;> simp

private theorem simpleStep {i} (ok : simple m i = true) :
    Tracks False (Wasm.execOne (fuel + 1) m st ls i env) := by
  unfold simple at ok
  split at ok <;> first | contradiction | simp only [Wasm.execOne.eq_def]
  all_goals (repeat' split) <;> simp [Tracks]
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp ok
  exact imported found (by assumption)

private theorem flat {body : Wasm.Program} (ok : body.all (simple m) = true) :
    Tracks False (Wasm.exec (fuel + 1) m st ls body env) := by
  induction body generalizing st ls with
  | nil => simp [Wasm.exec, Tracks]
  | cons i rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨head, tail⟩ := ok
    have step := simpleStep (env := env) (st := st) (ls := ls) (fuel := fuel) head
    rw [Wasm.exec]
    cases h : Wasm.execOne (fuel + 1) m st ls i env <;>
      rw [h] at step <;> first | exact ih tail | exact step

private def frame (v : Wasm.Value) : Wasm.Locals :=
  { params := [v], locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] }

private theorem testBranch {k index : UInt64} {yes no rest : Wasm.Program}
    (tag : Unary m env 0 getTagFn) (read : getTagFn.invoke st [arg] = .Return [.i64 k] st)
    (chosen : Tracks p (Wasm.exec fuel m st (frame arg) (if k = index then yes else no) env))
    (endCode : rest.all (simple m) = true) :
    Tracks p (Wasm.exec (fuel + 1) m st (frame arg) (branch index yes no ++ rest) env) := by
  have get : (frame arg).get 0 = some arg := rfl
  have stack : (frame arg).values = [] := rfl
  have next := unaryCall tag read fuel
  simp only [branch, List.cons_append, List.nil_append, Wasm.exec, Wasm.execOne.eq_def,
    get, stack, next]
  have selects : (if (if k = index then (1 : UInt32) else 0) ≠ 0 then yes else no) =
      if k = index then yes else no := by
    by_cases h : k = index <;> simp [h]
  have reset : (⟨(frame arg).params, (frame arg).locals, []⟩ : Wasm.Locals) = frame arg := rfl
  rw [selects, reset]
  have cont {r t} (hp : ¬p) : Tracks p (Wasm.exec (fuel + 1) m r t rest env) := by
    simpa only [iff_false_intro hp] using (flat (st := r) (ls := t) (env := env)
      (fuel := fuel) endCode)
  cases eq : Wasm.exec fuel m st (frame arg) (if k = index then yes else no) env <;>
    rw [eq] at chosen
  case Break depth _ _ =>
    cases depth
    · exact cont chosen
    · exact chosen
  case Fallthrough => exact cont chosen
  all_goals exact chosen

private theorem recursive {rest : Wasm.Program} (done : rest.all (simple m) = true)
    (step : Wasm.run fuel m 6 st ls.values env = .OutOfFuel ↔ p) :
    Tracks p (Wasm.exec (fuel + 1) m st ls (.call 6 :: rest) env) := by
  simp only [Wasm.exec, Wasm.execOne.eq_def]
  cases eq : Wasm.run fuel m 6 st ls.values env <;> rw [eq] at step
  case Success values last =>
    have hp : ¬p := by simp_all
    simpa only [iff_false_intro hp] using
      (flat (st := last) (ls := { ls with values }) (env := env) (fuel := fuel) done)
  all_goals simp_all [Tracks]

private theorem consLength {tail : Wasm.Value} (layout : Layout false m env)
    (read : (objectProjFn 1).invoke st [arg] = .Return [tail] st)
    (step : Wasm.run fuel m 6 st [tail] env = .OutOfFuel ↔ p) :
    Tracks p (Wasm.exec (fuel + 1) m st (frame arg) (consCode false) env) := by
  have next := unaryCall layout.first read fuel
  have layoutOk := (Bool.and_eq_true_iff.mp layout.finish).2
  have recursiveCall := recursive (st := st) (ls := ⟨[arg], [.i32 0, tail, .i32 0, .i32 0, .i32 0], [tail]⟩)
    layoutOk step
  simp [consCode, frame, Wasm.exec, Wasm.execOne.eq_def, next] at recursiveCall ⊢
  exact recursiveCall

private theorem consSum {head tail : Wasm.Value} (layout : Layout true m env)
    (readHead : (objectProjFn 0).invoke st [arg] = .Return [head] st)
    (readTail : (objectProjFn 1).invoke st [arg] = .Return [tail] st)
    (step : Wasm.run fuel m 6 st [tail] env = .OutOfFuel ↔ p) :
    Tracks p (Wasm.exec (fuel + 1) m st (frame arg) (consCode true) env) := by
  have first := unaryCall layout.first readHead fuel
  have second := unaryCall (layout.second rfl) readTail fuel
  have layoutOk := (Bool.and_eq_true_iff.mp layout.finish).2
  have recursiveCall := recursive (st := st)
    (ls := ⟨[arg], [.i32 0, head, tail, .i32 0, .i32 0], [tail]⟩) layoutOk step
  simp [consCode, frame, Wasm.exec, Wasm.execOne.eq_def, first, second] at recursiveCall ⊢
  exact recursiveCall

private theorem top (layout : Layout summing m env)
    (checked : Tracks p (Wasm.exec fuel m st (frame arg) (listFn summing).body env)) :
    Wasm.run fuel m 6 st [arg] env = .OutOfFuel ↔ p := by
  rw [Wasm.run_eq layout.localFn, layout.body]
  have init : (listFn summing).toLocals
      ([arg].take (listFn summing).numParams).reverse = frame arg := rfl
  simp only [init]
  cases eq : Wasm.exec fuel m st (frame arg) (listFn summing).body env <;>
    rw [eq] at checked
  case Break depth _ _ => cases depth <;> simp_all [Tracks]
  all_goals simp_all [Tracks]

theorem nil_fuel (layout : Layout summing m env)
    (read : getTagFn.invoke st [arg] = .Return [.i64 0] st) (fuel : Nat) :
    Wasm.run (fuel + 1) m 6 st [arg] env = .OutOfFuel ↔ fuel = 0 := by
  apply top layout
  unfold listFn
  apply testBranch layout.tag read _ (by rfl)
  rw [ite_eq_left rfl]
  cases fuel with
  | zero => simp [nilCode, Wasm.exec, Wasm.execOne.eq_def, Tracks]
  | succ n =>
    simp only [Nat.succ_ne_zero]
    exact flat (Bool.and_eq_true_iff.mp layout.base).2

/-- Two nested conditionals and the call consume exactly three levels.
All operations after that call use the depth already available. -/
theorem cons_fuel {head tail : Wasm.Value} (layout : Layout summing m env)
    (tag : getTagFn.invoke st [arg] = .Return [.i64 1] st)
    (readHead : (objectProjFn 0).invoke st [arg] = .Return [head] st)
    (readTail : (objectProjFn 1).invoke st [arg] = .Return [tail] st)
    (fuel : Nat) :
    Wasm.run (fuel + 3) m 6 st [arg] env = .OutOfFuel ↔
      Wasm.run fuel m 6 st [tail] env = .OutOfFuel := by
  apply top layout
  unfold listFn
  apply testBranch layout.tag tag _ (by rfl)
  rw [ite_eq_right (by decide)]
  rw [← List.append_nil (branch ..)]
  apply testBranch layout.tag tag _ (by rfl)
  rw [ite_eq_left rfl]
  cases summing with
  | false => exact consLength layout readTail Iff.rfl
  | true => exact consSum layout readHead readTail Iff.rfl

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

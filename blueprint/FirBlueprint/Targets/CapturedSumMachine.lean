import FirBlueprint.Targets.CapturedListFuel

/-! Direct execution of the generated recursive sum. A trap in any suffix
propagates through both conditional arms, bypassing all later additions. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine

open private frame unaryCall from FirBlueprint.Targets.CapturedListFuel

variable {m : Wasm.Module} {env : Wasm.HostEnv Host} {st mid last : Wasm.Store Host}
  {idx fuel : Nat} {arg head tail rhs ans : Wasm.Value} {msg : String}

inductive Exit where
  | returned (v : Wasm.Value)
  | trapped (message : String)

def Exit.control (s : Wasm.Store Host) : Exit → Wasm.Continuation Host
  | .returned v => .Return s [v]
  | .trapped message => .Trap s message

def Exit.result (s : Wasm.Store Host) : Exit → Wasm.Result Host
  | .returned v => .Success [v] s
  | .trapped message => .Trap s message

variable {out : Exit}

private theorem branchExit {k index : UInt64} {yes no rest : Wasm.Program}
    (tag : Unary m env 0 getTagFn) (read : getTagFn.invoke st [arg] = .Return [.i64 k] st)
    (chosen : Wasm.exec fuel m st (frame arg) (if k = index then yes else no) env =
      Exit.control last out) :
    Wasm.exec (fuel + 1) m st (frame arg) (branch index yes no ++ rest) env =
      Exit.control last out := by
  have get : (frame arg).get 0 = some arg := rfl
  have stack : (frame arg).values = [] := rfl
  have next := unaryCall tag read fuel
  simp only [branch, List.cons_append, List.nil_append, Wasm.exec, Wasm.execOne.eq_def,
    get, stack, next]
  have selects : (if (if k = index then (1 : UInt32) else 0) ≠ 0 then yes else no) =
      if k = index then yes else no := by
    by_cases h : k = index <;> simp [h]
  have reset : (⟨(frame arg).params, (frame arg).locals, []⟩ : Wasm.Locals) = frame arg := rfl
  rw [selects, reset, chosen]
  cases out <;> rfl

private theorem top (layout : Layout true m env)
    (body : Wasm.exec fuel m st (frame arg) (listFn true).body env = Exit.control last out) :
    Wasm.run fuel m 6 st [arg] env = Exit.result last out := by
  rw [Wasm.run_eq layout.localFn, layout.body]
  have init : (listFn true).toLocals
      ([arg].take (listFn true).numParams).reverse = frame arg := rfl
  simp only [init, body]
  cases out <;> rfl

theorem nil (layout : Layout true m env) (imports : SumImports m env)
    (tag : getTagFn.invoke st [arg] = .Return [.i64 0] st)
    (zero : (naturalLiteralFn 0).invoke st [] = .Return [ans] st) :
    Wasm.run 2 m 6 st [arg] env = .Success [ans] st := by
  apply top (out := .returned ans) layout
  unfold listFn
  apply branchExit layout.tag tag
  rw [ite_eq_left rfl]
  obtain ⟨⟨imp, found, params, results⟩, fn⟩ := imports.zero
  have call : Wasm.run 0 m 1 st [] env = .Success [ans] st := by
    simp [Wasm.run, found, fn, params, results, zero]
  simp [frame, nilCode, Wasm.exec, Wasm.execOne.eq_def, call, Exit.control]

private def placed (arg head tail : Wasm.Value) : Wasm.Locals :=
  ⟨[arg], [.i32 0, head, tail, .i32 0, .i32 0], [tail]⟩

private theorem cons (layout : Layout true m env)
    (tag : getTagFn.invoke st [arg] = .Return [.i64 1] st)
    (readHead : (objectProjFn 0).invoke st [arg] = .Return [head] st)
    (readTail : (objectProjFn 1).invoke st [arg] = .Return [tail] st)
    (finish : Wasm.exec (fuel + 1) m st (placed arg head tail)
      (.call 6 :: afterCall true) env = Exit.control last out) :
    Wasm.run (fuel + 3) m 6 st [arg] env = Exit.result last out := by
  apply top layout
  unfold listFn
  apply branchExit layout.tag tag
  rw [ite_eq_right (by decide), ← List.append_nil (branch ..)]
  apply branchExit layout.tag tag
  rw [ite_eq_left rfl]
  have first := unaryCall layout.first readHead fuel
  have second := unaryCall (layout.second rfl) readTail fuel
  simp [placed, consCode, frame, Wasm.exec, Wasm.execOne.eq_def, first, second] at finish ⊢
  exact finish

theorem suffixTrap (layout : Layout true m env)
    (tag : getTagFn.invoke st [arg] = .Return [.i64 1] st)
    (readHead : (objectProjFn 0).invoke st [arg] = .Return [head] st)
    (readTail : (objectProjFn 1).invoke st [arg] = .Return [tail] st)
    (failed : Wasm.run fuel m 6 st [tail] env = .Trap last msg) :
    Wasm.run (fuel + 3) m 6 st [arg] env = .Trap last msg := by
  apply cons (out := .trapped msg) layout tag readHead readTail
  simp [placed, Wasm.exec, Wasm.execOne.eq_def, failed, Exit.control]

theorem addTrap (layout : Layout true m env) (imports : SumImports m env)
    (tag : getTagFn.invoke st [arg] = .Return [.i64 1] st)
    (readHead : (objectProjFn 0).invoke st [arg] = .Return [head] st)
    (readTail : (objectProjFn 1).invoke st [arg] = .Return [tail] st)
    (recursed : Wasm.run fuel m 6 st [tail] env = .Success [rhs] mid)
    (failed : (externalFn natAddExternalOperation .tobject).invoke mid [head, rhs] =
      .Trap last msg) :
    Wasm.run (fuel + 3) m 6 st [arg] env = .Trap last msg := by
  apply cons (out := .trapped msg) layout tag readHead readTail
  obtain ⟨⟨imp, found, params, _⟩, fn⟩ := imports.add
  have add : Wasm.run fuel m 5 mid [rhs, head] env = .Trap last msg := by
    simp [Wasm.run, found, fn, params, failed]
  simp [placed, afterCall, Wasm.exec, Wasm.execOne.eq_def, recursed, add, Exit.control]

theorem success {added : Wasm.Store Host} (layout : Layout true m env) (imports : SumImports m env)
    (tag : getTagFn.invoke st [arg] = .Return [.i64 1] st)
    (readHead : (objectProjFn 0).invoke st [arg] = .Return [head] st)
    (readTail : (objectProjFn 1).invoke st [arg] = .Return [tail] st)
    (recursed : Wasm.run fuel m 6 st [tail] env = .Success [rhs] mid)
    (summed : (externalFn natAddExternalOperation .tobject).invoke mid [head, rhs] =
      .Return [ans] added)
    (released : (decrementFn 1 true none).invoke added [rhs] = .Return [] last) :
    Wasm.run (fuel + 3) m 6 st [arg] env = .Success [ans] last := by
  apply cons (out := .returned ans) layout tag readHead readTail
  obtain ⟨⟨imp, found, params, results⟩, fn⟩ := imports.add
  have add : Wasm.run fuel m 5 mid [rhs, head] env = .Success [ans] added := by
    simp [Wasm.run, found, fn, params, results, summed]
  obtain ⟨⟨dec, registered, arity, _⟩, decFn⟩ := imports.release
  have release : Wasm.run fuel m 4 added [rhs] env = .Success [] last := by
    simp [Wasm.run, registered, decFn, arity, released]
  simp [placed, afterCall, Wasm.exec, Wasm.execOne.eq_def, recursed, add, release, Exit.control]

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine

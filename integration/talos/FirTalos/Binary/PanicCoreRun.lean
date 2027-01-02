module

public import FirTalos.Binary.LinkerStringPosRaw
public import Fir.Wasm.Emit.ResidentPanicReport
public import Batteries.Tactic.OpenPrivate
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentArray

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreRun

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary
open private panicDefaultParam panicMessageParam from Fir.Wasm.Emit.ResidentPanicReport

def panicRuntimeRewrite (increment release : Name) : Fir.Wasm.Instruction → Fir.Wasm.Instruction
  | .call (.runtime (.inc 1 true)) => .call (.declaration increment)
  | .call (.runtime (.dec 1 false none)) => .call (.declaration release)
  | instruction => instruction

/-- Source form of the emitted panic helper after the ordinary linker has
replaced its two runtime calls by their installed helper declarations. The
names are parameters because both helpers are specialized by the linker. -/
def linkedPanicSource (increment release : Name) : Fir.Wasm.Function :=
  { ResidentPanicReport.panicFunction with
    body := ResidentPanicReport.panicFunction.body.map (panicRuntimeRewrite increment release) }

theorem panicAppendName_free : FirTalos.Linker.Free ResidentPanicReport.appendName := by
  refine ⟨by decide_names, by decide_names, ?_⟩
  intro h mem eq
  have none : (ResidentArray.boundsFunctions.all fun h =>
      !(h.name == ResidentPanicReport.appendName)) = true := by decide_names
  have hnot := Array.all_eq_true_iff_forall_mem.mp none h mem
  simp [eq] at hnot

/-- Adapted Wasm body for the installed helper calls. -/
def panicProgram (increment append release : Nat) : Wasm.Program := [
  .localGet 1,
  .call increment,
  .localGet 2,
  .call append,
  .localGet 2,
  .call release,
  .localGet 1,
  .ret]

/-- The source information needed to execute an adapted panic function. Extra
local slots are allowed because the body reads only its two named params. -/
structure LinkedPanicShape (increment release : Name) (f : Fir.Wasm.Function) : Prop where
  params : f.params = (linkedPanicSource increment release).params
  results : f.results = (linkedPanicSource increment release).results
  body : f.body = (linkedPanicSource increment release).body

/-- Recover the exact post-runtime-rewrite source shape from the linker's
ordinary `Placed` record. The three code equations are the linked calls for
the retained default, panic append, and message release. The emitted panic
function has no globals, so global relocation leaves this body unchanged. -/
theorem linkedPanicShape_of_placed
    {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    {f g : Fir.Wasm.Function} {increment release : Name}
    (source : FirTalos.Linker.Kept FirTalos.Linker.keep ResidentPanicReport.panicFunction f)
    (placed : FirTalos.Linker.Placed c ρ f g)
    (incrementCode : c (.runtime (.inc 1 true)) = [.call (.declaration increment)])
    (appendCode : c (.declaration ResidentPanicReport.appendName) =
      [.call (.declaration ResidentPanicReport.appendName)])
    (releaseCode : c (.runtime (.dec 1 false none)) = [.call (.declaration release)]) :
    LinkedPanicShape increment release g := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      g.params = f.params := placed.params
      _ = ResidentPanicReport.panicFunction.params := source.params
      _ = (linkedPanicSource increment release).params := by rfl
  · calc
      g.results = f.results := placed.results
      _ = ResidentPanicReport.panicFunction.results := source.results
      _ = (linkedPanicSource increment release).results := by rfl
  · calc
      g.body = FirTalos.Linker.regl ρ (FirTalos.Linker.subst c f.body) := placed.body
      _ = FirTalos.Linker.regl ρ
          (FirTalos.Linker.subst c ResidentPanicReport.panicFunction.body) := by
            rw [source.body, FirTalos.Linker.subst_keep]
      _ = (linkedPanicSource increment release).body := by
        simp [FirTalos.Linker.regl, FirTalos.Linker.reglOne,
          FirTalos.Linker.subst, FirTalos.Linker.substOne,
          linkedPanicSource, panicRuntimeRewrite, ResidentPanicReport.panicFunction,
          ResidentPanicReport.panicFunctionFor,
          incrementCode, appendCode, releaseCode]

/-- Extract the generated declaration call for `panicCore`'s increment from
the linker's resolved increment table. -/
theorem incrementCall_of_resolved
    {out : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    (resolved : HelperStays.Resolved HelperStays.Increments HelperStays.IsIncrement out c ρ)
    (notIdentity : c (.runtime (.inc 1 true)) ≠
      [.call (.runtime (.inc 1 true))]) :
    ∃ name, c (.runtime (.inc 1 true)) = [.call (.declaration name)] := by
  rcases resolved (.inc 1 true) ⟨1, true, rfl⟩ with same | ⟨helper, made, calls, placed⟩
  · exact False.elim (notIdentity same)
  · unfold HelperStays.Increments at made
    obtain ⟨ordinal, amount, check, opEq, made, code⟩ := made
    cases opEq
    exact ⟨helper.name, code⟩

/-- Extract the generated release-wrapper call for `panicCore`'s decrement
from the linker's resolved decrement table. -/
theorem releaseCall_of_resolved
    {out : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    (resolved : HelperStays.Resolved HelperStays.Decrements HelperStays.IsDecrement out c ρ)
    (notIdentity : c (.runtime (.dec 1 false none)) ≠
      [.call (.runtime (.dec 1 false none))]) :
    ∃ name, c (.runtime (.dec 1 false none)) = [.call (.declaration name)] := by
  rcases resolved (.dec 1 false none) ⟨false, none, rfl⟩ with same | ⟨helper, made, calls, placed⟩
  · exact False.elim (notIdentity same)
  · unfold HelperStays.Decrements at made
    obtain ⟨ordinal, check, known, opEq, made, code⟩ := made
    cases opEq
    exact ⟨helper.name, code⟩

theorem linkedPanicSource_adapted {sm : Fir.Wasm.Module}
    {f : Fir.Wasm.Function}
    {increment release : Name} {incrementIdx appendIdx releaseIdx : Nat}
    (shape : LinkedPanicShape increment release f)
    (incrementAt : FirTalos.callIndex? sm (.declaration increment) = some incrementIdx)
    (appendAt : FirTalos.callIndex? sm (.declaration ResidentPanicReport.appendName) = some appendIdx)
    (releaseAt : FirTalos.callIndex? sm (.declaration release) = some releaseIdx) :
    FirTalos.instructions sm f [] f.body =
        .ok (panicProgram incrementIdx appendIdx releaseIdx) := by
  rw [shape.body]
  simp [linkedPanicSource, panicProgram, ResidentPanicReport.panicFunction,
    ResidentPanicReport.panicFunctionFor,
    panicRuntimeRewrite, FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
    panicDefaultParam, panicMessageParam, shape.params,
    incrementAt, appendAt, releaseAt, Bind.bind, Except.bind, pure, Except.pure]

/-- Execute the actual linked `ResidentPanicReport.panicFunction` body. The
three callee runs may mutate memory; the panic helper retains the default,
appends the message while it is live, releases the message, and returns the
default. `stack` is the arbitrary caller operand tail. Equality of pointer
words and equality of call indices are both permitted. The `linked` premise
records the ordinary linker's runtime-call rewriting into the installed
increment and release declarations. -/
theorem panicFunction_runs_of_shape
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {f : Fir.Wasm.Function} {gf : Wasm.Function}
    {increment release : Name}
    {incrementIdx appendIdx releaseIdx idx : Nat}
    {b b1 b2 b3 : Wasm.Store Unit}
    {erased default message : UInt32} {stack : List Wasm.Value}
    (linked : LinkedPanicShape increment release f)
    (adapted : FirTalos.function sm f = .ok gf)
    (closed : n.imports = [])
    (found : n.funcs[idx]? = some gf)
    (incrementAt : FirTalos.callIndex? sm (.declaration increment) = some incrementIdx)
    (appendAt : FirTalos.callIndex? sm (.declaration ResidentPanicReport.appendName) = some appendIdx)
    (releaseAt : FirTalos.callIndex? sm (.declaration release) = some releaseIdx)
    (incrementRun : Wasm.TerminatesWith {} n incrementIdx b [.i32 default]
      (fun final values => final = b1 ∧ values = []))
    (appendRun : Wasm.TerminatesWith {} n appendIdx b1 [.i32 message]
      (fun final values => final = b2 ∧ values = []))
    (releaseRun : Wasm.TerminatesWith {} n releaseIdx b2 [.i32 message]
      (fun final values => final = b3 ∧ values = [])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 message, .i32 default, .i32 erased] ++ stack)
      (fun final values => final = b3 ∧ values = .i32 default :: stack) := by
  obtain ⟨paramsEq, _, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have code := FirTalos.Concrete.ResidentPrimitives.adaptedFunction_body_of_exact adapted
    (linkedPanicSource_adapted linked incrementAt appendAt releaseAt)
  have params : gf.params.length = 3 := by
    rw [paramsEq]
    rw [linked.params]
    simp [linkedPanicSource, ResidentPanicReport.panicFunction, ResidentPanicReport.panicFunctionFor, FirTalos.abiKind]
  have results : gf.results.length = 1 := by
    rw [resultsEq]
    rw [linked.results]
    simp [linkedPanicSource, ResidentPanicReport.panicFunction, ResidentPanicReport.panicFunctionFor, FirTalos.abiKind]
  refine FirTalos.Correctness.terminatesWith_of_wp_body_at (by rw [closed]; rfl)
    (by rw [closed]; exact found) ?_
  rw [code]
  have initial : gf.toLocals
      (([Wasm.Value.i32 message, Wasm.Value.i32 default, Wasm.Value.i32 erased] ++ stack).take gf.numParams).reverse =
        { params := [Wasm.Value.i32 erased, Wasm.Value.i32 default, Wasm.Value.i32 message],
          locals := gf.locals.map Wasm.ValueType.zero, values := [] } := by
    simp [Wasm.Function.toLocals, Wasm.Function.numParams, params]
  rw [initial]
  simp only [panicProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_call_tw incrementRun
  intro final values hIncrement
  rcases hIncrement with ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_call_tw appendRun
  intro final values hAppend
  rcases hAppend with ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_call_tw releaseRun
  intro final values hRelease
  rcases hRelease with ⟨rfl, rfl⟩
  simp [Wasm.wp_localGet_cons, Wasm.Locals.get]
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

/-- Same-based convenience wrapper for passes that report ordinary helper
preservation with `HelperStays.Same`. -/
theorem panicFunction_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {f : Fir.Wasm.Function} {gf : Wasm.Function}
    {increment release : Name}
    {incrementIdx appendIdx releaseIdx idx : Nat}
    {b b1 b2 b3 : Wasm.Store Unit}
    {erased default message : UInt32} {stack : List Wasm.Value}
    (same : HelperStays.Same (linkedPanicSource increment release) f)
    (adapted : FirTalos.function sm f = .ok gf)
    (closed : n.imports = [])
    (found : n.funcs[idx]? = some gf)
    (incrementAt : FirTalos.callIndex? sm (.declaration increment) = some incrementIdx)
    (appendAt : FirTalos.callIndex? sm (.declaration ResidentPanicReport.appendName) = some appendIdx)
    (releaseAt : FirTalos.callIndex? sm (.declaration release) = some releaseIdx)
    (incrementRun : Wasm.TerminatesWith {} n incrementIdx b [.i32 default]
      (fun final values => final = b1 ∧ values = []))
    (appendRun : Wasm.TerminatesWith {} n appendIdx b1 [.i32 message]
      (fun final values => final = b2 ∧ values = []))
    (releaseRun : Wasm.TerminatesWith {} n releaseIdx b2 [.i32 message]
      (fun final values => final = b3 ∧ values = [])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 message, .i32 default, .i32 erased] ++ stack)
      (fun final values => final = b3 ∧ values = .i32 default :: stack) := by
  exact panicFunction_runs_of_shape ⟨same.params, same.results, same.body⟩ adapted closed found
    incrementAt appendAt releaseAt incrementRun appendRun releaseRun

end FirTalos.Binary.PanicCoreRun

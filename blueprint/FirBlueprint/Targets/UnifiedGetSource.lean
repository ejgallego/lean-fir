import FirBlueprint.Targets.UnifiedGetExecutable

/-! Run the same wrapper in the source interpreter, including the read
whose retain would overflow a physical header. Source counts are unbounded. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets (NatArgument)
open private validationExternals externalArrayCell externalNat arrayGetBangExternal from Fir.Validation.LCNF
open private readArrayCell readNat getDecl letValue from FirBlueprint.Targets.ArrayFragmentPreservation
open private natValue from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.RetainedRead

def sourceArgs (i : Small) : Array Value :=
  #[.object (.heap 0), .object (.heap 0), natValue i.val]

def charge (xs : Array Small) (i : Small) : Nat := if i.val < xs.size then 0 else 1

def event (xs : Array Small) (i : Small) : ExternalEvent :=
  { name := ``Array.get!Internal, args := #[.erased] ++ sourceArgs i, result := selectedValue xs i }

def traced (xs : Array Small) (cap extra : Nat) (trace : Array ExternalEvent) :=
  {source xs cap extra with trace}

variable {xs : Array Small} {cap : Nat}

theorem sourceRetain (i : Small) (extra : Nat) (tr : Array ExternalEvent) :
    incValue (traced xs cap extra tr) (selectedValue xs i) 1 true =
      .ok (traced xs cap (extra + charge xs i) tr) := by
  unfold selectedValue elements charge
  rw [Array.getElem?_map]
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

private theorem get (size : xs.size ≤ cap) (i : Small) (extra : Nat)
    (tr : Array ExternalEvent) (types : Array Expr) (ty : Expr) :
    validationExternals.call ⟨``Array.get!Internal, types, ty, (event xs i).args⟩
      (traced xs cap extra tr) =
      .ok (arrayExternalResponse (traced xs cap (extra + charge xs i) tr) (selectedValue xs i)) := by
  have arg : NatArgument (traced xs cap extra tr) (natValue i.val) i.val := by
    have small := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt)
      (by decide : maxImmediatePayload < UInt64.size)
    simpa only [UInt64.toNat_ofNat_of_lt' small] using
      (NatArgument.tagged (before := traced xs cap extra tr) (UInt64.ofNat i.val))
  have arr : LiveArray (traced xs cap extra tr) 0
      {semanticArrayCell (elements xs) cap with rc := 1 + extra} (elements xs) cap :=
    ⟨rfl, rfl, rfl, by simpa [elements]⟩
  have retained := sourceRetain (xs := xs) (cap := cap) i extra tr
  unfold selectedValue at retained ⊢
  simp (config := { decide := true }) only [validationExternals, ↓reduceIte]
  simp [event, sourceArgs, arrayGetBangExternal, readArrayCell arr, readNat arg, retained,
    Bind.bind, Except.bind, pure, Except.pure, arrayExternalResponse]

private def pending (i : Small) (s : RuntimeState) : MachineState :=
  let env : Env := [(⟨`index⟩, natValue i.val), (⟨`array⟩, .object (.heap 0)),
    (⟨`fallback⟩, .object (.heap 0))]
  {program, runtime := s,
   control := .invokeName ``Array.get!Internal (#[.erased] ++ sourceArgs i), env,
   frames := [.bind ⟨`result⟩ (.return ⟨`result⟩) env []]}

/-- Expose the interpreter state at completion so the next invocation can
use it without reconstructing the heap or resetting the trace. -/
def executeToEnd? : Nat → MachineState → Option (Observation × RuntimeState)
  | 0, _ => none
  | fuel + 1, st =>
    match executeStep validationExternals st with
    | .done obs => some (obs, st.runtime)
    | .next st' => executeToEnd? fuel st'

theorem executeToEnd_sound {fuel : Nat} {st : MachineState} {obs : Observation}
    {s : RuntimeState} (ok : executeToEnd? fuel st = some (obs, s)) :
    Fir.LeanIR.Impure.run fuel validationExternals st = .done obs := by
  induction fuel generalizing st with
  | zero => contradiction
  | succ fuel ih =>
    rw [Fir.LeanIR.Impure.run]
    rw [executeToEnd?] at ok
    cases h : executeStep validationExternals st with
    | done => rw [h] at ok; cases ok; rfl
    | next => rw [h] at ok; exact ih ok

set_option maxRecDepth 8192 in
theorem source_state (size : xs.size ≤ cap) (i : Small) (extra : Nat) (tr : Array ExternalEvent) :
    executeToEnd? 6 (initialState program entry (sourceArgs i) (traced xs cap extra tr)) =
      some (⟨.returned (selectedValue xs i), (source xs cap (extra + charge xs i)).heap,
        0, tr.push (event xs i)⟩, traced xs cap (extra + charge xs i) (tr.push (event xs i))) := by
  let st := pending i (traced xs cap extra tr)
  let wait := {st with env := st.env ++ ([(⟨`typeArg⟩, .erased)] : Env)}
  have call : coreStep st = .external
      ⟨``Array.get!Internal, getDecl.params.map (·.type), getDecl.type, (event xs i).args⟩ wait := rfl
  let init := initialState program entry (sourceArgs i) (traced xs cap extra tr)
  let started := {st with control := .code body, frames := []}
  have first : executeStep validationExternals init = .next started := rfl
  have second : executeStep validationExternals started = .next st := by
    simp [executeStep, started, st, pending, coreStep, evalLetValue, body, letValue, evalArgs,
      evalArg, lookup, pushBindFrame, sourceArgs, Bind.bind, Except.bind, pure, Except.pure]
  change executeToEnd? 6 init = _
  rw [executeToEnd?, first]
  change executeToEnd? 5 started = _
  rw [executeToEnd?, second]
  change executeToEnd? 4 st = _
  rw [executeToEnd?, executeStep, call]
  simp only [show wait.runtime = traced xs cap extra tr from rfl, get size]
  rfl

theorem source_read (size : xs.size ≤ cap) (i : Small) (extra : Nat) (tr : Array ExternalEvent) :
    runProgram 6 validationExternals program entry (sourceArgs i) (traced xs cap extra tr) =
      .done ⟨.returned (selectedValue xs i), (source xs cap (extra + charge xs i)).heap,
        0, tr.push (event xs i)⟩ :=
  executeToEnd_sound (source_state size i extra tr)

def misses (xs : Array Small) (indices : List Small) := (indices.map (charge xs)).sum

def sourceReads? : List Small → RuntimeState → Option (List Value × RuntimeState)
  | [], s => some ([], s)
  | i :: is, s => do
    let (obs, next) ← executeToEnd? 6 (initialState program entry (sourceArgs i) s)
    let .returned v := obs.outcome | none
    let (vs, last) ← sourceReads? is next
    return (v :: vs, last)

theorem source_reads (size : xs.size ≤ cap) (indices : List Small) (extra : Nat)
    (tr : Array ExternalEvent) :
    sourceReads? indices (traced xs cap extra tr) =
      some (indices.map (selectedValue xs),
        traced xs cap (extra + misses xs indices) (tr ++ (indices.map (event xs)).toArray)) := by
  induction indices generalizing extra tr with
  | nil => simp [sourceReads?, misses]
  | cons i is ih =>
    rw [sourceReads?, source_state size]
    simp only [Bind.bind, Option.bind_some, ih, pure, Option.some.injEq, Prod.mk.injEq,
      List.map_cons, misses, List.sum_cons, Nat.add_assoc]
    simp

theorem misses_eq (xs : Array Small) (indices : List Small) :
    misses xs indices = indices.countP (fun i => xs.size ≤ i.val) := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [misses, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, List.countP_cons]
    by_cases h : i.val < xs.size
    · simp [charge, h, Nat.not_le.mpr h]
    · simp [charge, h, Nat.le_of_not_gt h, Nat.add_comm]


end FirBlueprint.Targets.UnifiedFragment.RetainedRead

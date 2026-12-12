import FirBlueprint.Targets.CapturedRawReturns

/-! Exact domain of the captured length function. It examines the
tag and second field, never the head of the list. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open FirBlueprint.Targets.UnifiedFragment.Recovery (atControl)
open private validationExternals from Fir.Validation.LCNF
open private codeOf evalOne from FirBlueprint.Targets.CoreFragmentPreservation
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms

namespace LengthSpine

variable {s : RuntimeState} {input : Value} {n : Nat}

-- Closed projections of the capture need explicit noncomputability.
-- See FIR-BUG-wasm-none-retained-projection-codegen.
private noncomputable abbrev machine (s : RuntimeState) (input : Value) (frames : List Frame) :=
  atControl capturedRecursiveLength s [(recursiveLengthDecl.params[0].fvarId, input)] [] frames
    (.code (codeOf recursiveLengthDecl))

private def altCode (code : LCNF.Code .impure) (i : Nat) : LCNF.Code .impure :=
  match code with
  | .cases cs => (cs.alts[i]?.map (·.getCode)).getD code
  | _ => code

private noncomputable abbrev project (s : RuntimeState) (input : Value) (frames : List Frame) :=
  { machine s input frames with control := .code (altCode (codeOf recursiveLengthDecl) 1) }

private theorem inspectTag (s : RuntimeState) (input : Value) (frames : List Frame) :
    executeStep validationExternals (machine s input frames) =
      match getTag s input with
      | .error f => .done (observe (machine s input frames) (.fault f))
      | .ok 0 => .next { machine s input frames with control := .code (altCode (codeOf recursiveLengthDecl) 0) }
      | .ok 1 => .next (project s input frames)
      | .ok (_ + 2) => .done (observe (machine s input frames) (.fault .invalidCases)) := by
  unfold executeStep coreStep
  simp only [machine, atControl, codeOf, recursiveLengthDecl.body]
  have looked : lookupValue [(recursiveLengthDecl.params[0].fvarId, input)] ⟨.num `_uniq 1⟩ = .ok input := rfl
  simp only [LCNF.Cases.discr, looked]
  cases getTag s input with
  | error => rfl
  | ok t =>
    match t with
    | 0 | 1 | _ + 2 => rfl


private noncomputable abbrev afterProjection (s : RuntimeState) (input rest : Value)
    (frames : List Frame) :=
  match (project s input frames).control with
  | .code (.let decl tail) =>
    { project s input frames with
      env := bind (machine s input frames).env decl.fvarId rest
      control := .code tail }
  | _ => project s input frames

private theorem inspectTail (s : RuntimeState) (input : Value) (frames : List Frame) :
    executeStep validationExternals (project s input frames) =
      match getObjectField s input 1 with
      | .error f => .done (observe (project s input frames) (.fault f))
      | .ok rest => .next (afterProjection s input rest frames) := by
  have advance (start : MachineState) (decl : LCNF.LetDecl .impure) (id : FVarId)
      (tail : LCNF.Code .impure) (control : start.control = .code (.let decl tail))
      (proj : decl.value = .oproj 1 id) (look : lookupValue start.env id = .ok input) :
      executeStep validationExternals start =
        match getObjectField start.runtime input 1 with
        | .error f => .done (observe start (.fault f))
        | .ok rest => .next { start with env := bind start.env decl.fvarId rest, control := .code tail } := by
    simp only [executeStep, coreStep, control, evalLetValue, proj, look, Bind.bind, Except.bind,
      pure, Except.pure]
    cases getObjectField start.runtime input 1 <;> rfl
  exact advance (project s input frames) _ _ _ rfl rfl rfl

private theorem enterTail (s : RuntimeState) (input rest : Value) (frames : List Frame) :
    ∃ fs, ExecSteps validationExternals 2 (afterProjection s input rest frames)
      (machine s rest fs) := by
  let before := afterProjection s input rest frames
  let pending := match before.control with
    | .code (.let decl tail) => (pushBindFrame before decl tail).frames
    | _ => frames
  have stage (start : MachineState) (decl : LCNF.LetDecl .impure) (id : FVarId)
      (tail : LCNF.Code .impure) (control : start.control = .code (.let decl tail))
      (call : decl.value = .fap ``sourceRecursiveLength #[.fvar id]) (look : lookup start.env id = some rest) :
      executeStep validationExternals start =
        .next { pushBindFrame start decl tail with control := .invokeName ``sourceRecursiveLength #[rest] } := by
    simp [executeStep, coreStep, control, evalLetValue, call, evalOne look, Bind.bind, Except.bind,
      pure, Except.pure, pushBindFrame]
  exact ⟨pending, .step (stage before _ _ _ rfl rfl rfl) (.step rfl (.refl _))⟩

private theorem required {frames fuel obs result}
    (done : run fuel validationExternals (machine s input frames) = .done obs)
    (returned : obs.outcome = .returned result) :
    ∃ n, LengthSpine s input n := by
  induction fuel using Nat.strongRecOn generalizing input frames with
  | ind fuel ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [run, inspectTag] at done
      cases tag : getTag s input with
      | error => rw [tag] at done; cases done; contradiction
      | ok t =>
        rw [tag] at done
        match t with
        | 0 => exact ⟨0, .nil tag⟩
        | t + 2 => cases done; contradiction
        | 1 =>
          change run fuel validationExternals (project s input frames) = .done obs at done
          cases fuel with
          | zero => contradiction
          | succ fuel =>
            rw [run, inspectTail] at done
            cases field : getObjectField s input 1 with
            | error => rw [field] at done; cases done; contradiction
            | ok rest =>
              rw [field] at done
              change run fuel validationExternals (afterProjection s input rest frames) = .done obs at done
              obtain ⟨fs, path⟩ := enterTail s input rest frames
              have enough := SourceFuel.done_mono (more := 2 + fuel) done (by omega)
              rw [SourceFuel.run_after_steps path] at enough
              obtain ⟨n, spine⟩ := ih fuel (by omega) enough
              exact ⟨n + 1, .cons tag field spine⟩

theorem of_return {fuel obs result}
    (done : runProgram fuel validationExternals capturedRecursiveLength ``sourceRecursiveLength
      #[input] s = .done obs)
    (returned : obs.outcome = .returned result) :
    ∃ n, LengthSpine s input n := by
  cases fuel with
  | zero => contradiction
  | succ fuel => exact required (input := input) (frames := []) (fuel := fuel) done returned

/-- Check only the fields read by length. A chain of n projections
needs one more inspection for the final tag. -/
def scan (s : RuntimeState) : Nat → Value → Option Nat
  | 0, _ => none
  | fuel + 1, v =>
    match getTag s v with
    | .ok 0 => some 0
    | .ok 1 => do
      let tail ← (getObjectField s v 1).toOption
      let n ← scan s fuel tail
      return n + 1
    | _ => none

theorem scan_iff {fuel} :
    scan s fuel input = some n ↔ LengthSpine s input n ∧ n < fuel := by
  induction fuel generalizing input n with
  | zero => simp [scan]
  | succ fuel ih =>
    rw [scan]
    constructor
    · intro read
      split at read
      · cases read
        exact ⟨.nil (by assumption), by omega⟩
      · rename_i tag
        cases field : getObjectField s input 1 with
        | error f => simp [field, Except.toOption] at read
        | ok rest =>
          cases tail : scan s fuel rest with
          | none => simp [field, Except.toOption, tail] at read
          | some count =>
            obtain ⟨spine, lt⟩ := ih.mp tail
            simp [field, Except.toOption, tail] at read
            subst n
            exact ⟨.cons tag field spine, by omega⟩
      · contradiction
    · rintro ⟨h, lt⟩
      cases h with
      | nil tag => rw [tag]; rfl
      | cons tag field rest =>
        have read := ih.mpr ⟨rest, by omega⟩
        simp [tag, field, read, Except.toOption]

def read? (s : RuntimeState) (input : Value) := scan s (s.heap.length + 1) input

theorem read_iff : read? s input = some n ↔ LengthSpine s input n :=
  scan_iff.trans ⟨And.left, fun spine => ⟨spine, Nat.lt_succ_of_le spine.le_heap⟩⟩



/-- Successful validation runs occur precisely on the recognized
spines, at or above the fuel threshold. No restriction on the head
fields is needed. -/
theorem returns_iff (fuel : Nat)
    (fresh : ∀ l c, findCell? s.heap l = some c → l < s.nextLocation) :
    (∃ obs v, runProgram fuel validationExternals capturedRecursiveLength ``sourceRecursiveLength
        #[input] s = .done obs ∧ obs.outcome = .returned v) ↔
      ∃ n, read? s input = some n ∧ 11 * n + 5 ≤ fuel := by
  constructor
  · rintro ⟨obs, v, done, returned⟩
    obtain ⟨n, spine⟩ := of_return done returned
    obtain ⟨_, _, _, measured⟩ := Captures.spineMeasured spine fresh
    obtain ⟨_, metered⟩ := (Static.measured_iff Static.captures.2.1
      capturedRecursiveLength_unifiedProgram recursiveLengthDecl.findDecl recursiveLengthDecl.body
      (by decide) (args := #[input]) rfl returned).mpr done
    exact ⟨n, read_iff.mpr spine, (measured.mp metered).1⟩
  · rintro ⟨n, read, enough⟩
    obtain ⟨_, _, _, measured⟩ := Captures.spineMeasured (read_iff.mp read) fresh
    exact ⟨_, _, SourceMeter.run_eq (measured.mpr ⟨enough, rfl, rfl⟩), rfl⟩

end LengthSpine


/-- Inspect the physical result using only the final store and Wasm
values. Reject all shapes except one i32 returning a natural object. -/
def decodeResult? (store : Wasm.Store Host) : List Wasm.Value → Option Nat
  | [.i32 bits] => (decodeNaturalOperand store.host.runtime.heap (.ofUInt32 bits)).toOption
  | _ => none

theorem decodedResult {t : RuntimeState} {v : Value} {n store results}
    (natural : NatArgument t v n)
    (post : RefinedReturnPost t v .tobject [] store results) :
    decodeResult? store results = some n := by
  obtain ⟨w, physical, related, _, repr, rfl⟩ := post
  cases repr with
  | word32 operand =>
    have decoded : decodeNaturalOperand store.host.runtime.heap _ = .ok n :=
      decodeNaturalLane_refines related.heap operand natural
    rw [decodeResult?, Word32.ofUInt32_ofNat_value, decoded]
    rfl
  | _ => rename_i operand; cases operand

open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

/-- A raw return on any related input supplies the exact decoded
length. The initial store needs no extra allocation space. -/
theorem lengthFromReturn :
    ∃ symbolic target hosts, Compiles capturedRecursiveLength symbolic target hosts ∧
      ∀ {s initial w input word fuel obs v},
        ExecutionState unifiedProvider s initial w 0 →
        ValueRel w .tobject (.word32 word) input →
        runProgram fuel validationExternals capturedRecursiveLength ``sourceRecursiveLength
          #[input] s = .done obs →
        obs.outcome = .returned v →
        ∃ n final, LengthSpine.read? s input = some n ∧ 11 * n + 5 ≤ fuel ∧
          obs = ReturnedObservation final v ∧ NatArgument final v n ∧
          Captures.MeasuredReturn capturedRecursiveLength ``sourceRecursiveLength #[input] s final v
            (11 * n + 5) 0 ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule (``sourceRecursiveLength).toString
            initial [physicalOfLane (.word32 word)]
            (fun store results => RefinedReturnPost final v .tobject [] store results ∧
              decodeResult? store results = some n) := by
  obtain ⟨sym, target, hosts, compiled, agree⟩ := Static.capturedReturns.2.1
  refine ⟨_, _, _, compiled, ?_⟩
  intro s initial w input word fuel obs v state repr done returned
  obtain ⟨n, spine⟩ := LengthSpine.of_return done returned
  obtain ⟨final, bytes, threshold, same, enough, paid, _, runs⟩ :=
    agree (args := #[input]) rfl done returned
  obtain ⟨t, value, natural, measured⟩ := Captures.spineMeasured spine state.related.heap.locationsBeforeNext
  rw [spine.free state.related.heap state.budget.endWithinAddressSpace] at measured
  obtain ⟨lt, other, rfl⟩ := measured.mp (paid.mpr ⟨enough, same, rfl⟩)
  have eq := same.symm.trans other
  have heap : final.heap = t.heap := congrArg Observation.heap eq
  have val : v = value := Outcome.returned.inj (congrArg Observation.outcome eq)
  subst value
  have answer := NatFragment.NatArgument.transportHeap natural heap
  obtain ⟨idx, exported, limit, run⟩ := runs (physical := [physicalOfLane (.word32 word)])
    state (.cons (.word32 repr) .nil)
  refine ⟨n, final, LengthSpine.read_iff.mpr spine, lt, same, answer, ?_, idx, exported, limit, ?_⟩
  · intro f actual cost
    rw [measured, eq]
  · intro f plenty
    obtain ⟨vs, store, ran, post⟩ := run f plenty
    exact ⟨_, _, ran, post, decodedResult answer post⟩

end FirBlueprint.Targets.CapturedRealAlgorithms

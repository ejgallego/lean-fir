import FirBlueprint.Targets.CapturedHeadBounds
import FirBlueprint.Targets.CapturedAddInputs
import FirBlueprint.Targets.CapturedDecoded

/-! Exact domain of the captured list sum on heaps whose head references
precede the allocation cursor. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open FirBlueprint.Targets.UnifiedFragment.Recovery (atControl)
open private validationExternals from Fir.Validation.LCNF
open private codeOf evalOne evalTwo from FirBlueprint.Targets.CoreFragmentPreservation
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms

open private LengthSpine.altCode from FirBlueprint.Targets.CapturedLengthSpine

open private RuntimeExtension RuntimeExtension.lookup sumSpineSource
  from FirBlueprint.Targets.CapturedRealAlgorithms
open private naturalValue? naturalValue?_iff from FirBlueprint.Targets.UnifiedExternalMeter

namespace SumSpine

variable {s : RuntimeState} {input : Value} {xs : List Nat}

-- Closed projections of the capture need explicit noncomputability.
-- See FIR-BUG-wasm-none-retained-projection-codegen.
private noncomputable abbrev machine (s : RuntimeState) (input : Value) (frames : List Frame) :=
  atControl capturedListSum s [(sumDecl.params[0].fvarId, input)] [] frames
    (.code (codeOf sumDecl))

private noncomputable abbrev project (s : RuntimeState) (input : Value) (frames : List Frame) :=
  { machine s input frames with control := .code (LengthSpine.altCode (codeOf sumDecl) 1) }

private theorem inspectTag (s : RuntimeState) (input : Value) (frames : List Frame) :
    executeStep validationExternals (machine s input frames) =
      match getTag s input with
      | .error f => .done (observe (machine s input frames) (.fault f))
      | .ok 0 => .next { machine s input frames with control := .code (LengthSpine.altCode (codeOf sumDecl) 0) }
      | .ok 1 => .next (project s input frames)
      | .ok (_ + 2) => .done (observe (machine s input frames) (.fault .invalidCases)) := by
  unfold executeStep coreStep
  simp only [machine, atControl, codeOf, sumDecl.body]
  have looked : lookupValue [(sumDecl.params[0].fvarId, input)] ⟨.num `_uniq 1⟩ = .ok input := rfl
  simp only [LCNF.Cases.discr, looked]
  cases getTag s input with
  | error => rfl
  | ok t =>
    match t with
    | 0 | 1 | _ + 2 => rfl

private def nextLet (start : MachineState) (value : Value) :=
  match start.control with
  | .code (.let decl tail) =>
    { start with env := bind start.env decl.fvarId value, control := .code tail }
  | _ => start

private theorem projectionStep (start : MachineState) (decl : LCNF.LetDecl .impure) (id : FVarId)
    (tail : LCNF.Code .impure) (index : Nat) (control : start.control = .code (.let decl tail))
    (proj : decl.value = .oproj index id) (look : lookupValue start.env id = .ok input) :
    executeStep validationExternals start =
      match getObjectField start.runtime input index with
      | .error f => .done (observe start (.fault f))
      | .ok value => .next (nextLet start value) := by
  simp only [executeStep, coreStep, nextLet, control, evalLetValue, proj, look, Bind.bind, Except.bind,
    pure, Except.pure]
  cases getObjectField start.runtime input index <;> rfl

private theorem readField (start : MachineState) (decl : LCNF.LetDecl .impure) (id : FVarId)
    (tail : LCNF.Code .impure) (index : Nat) (control : start.control = .code (.let decl tail))
    (proj : decl.value = .oproj index id) (look : lookupValue start.env id = .ok input)
    {fuel obs result} (done : run fuel validationExternals start = .done obs)
    (returned : obs.outcome = .returned result) :
    ∃ value, getObjectField start.runtime input index = .ok value ∧
      run fuel validationExternals (nextLet start value) = .done obs := by
  have enough := SourceFuel.done_mono (more := fuel + 1) done (by omega)
  rw [run, projectionStep start decl id tail index control proj look] at enough
  cases field : getObjectField start.runtime input index with
  | error => rw [field] at enough; cases enough; contradiction
  | ok value => rw [field] at enough; exact ⟨value, rfl, enough⟩

private noncomputable abbrev beforeCall (s : RuntimeState) (input head rest : Value)
    (frames : List Frame) :=
  nextLet (nextLet (project s input frames) head) rest

private noncomputable abbrev pending (s : RuntimeState) (input head rest : Value)
    (frames : List Frame) :=
  let before := beforeCall s input head rest frames
  match before.control with
  | .code (.let decl tail) => (pushBindFrame before decl tail).frames
  | _ => frames

private theorem enterTail (s : RuntimeState) (input head rest : Value) (frames : List Frame) :
    ExecSteps validationExternals 2 (beforeCall s input head rest frames)
      (machine s rest (pending s input head rest frames)) := by
  have stage (start : MachineState) (decl : LCNF.LetDecl .impure) (id : FVarId)
      (tail : LCNF.Code .impure) (control : start.control = .code (.let decl tail))
      (call : decl.value = .fap ``sourceListSum #[.fvar id]) (look : lookup start.env id = some rest) :
      executeStep validationExternals start =
        .next { pushBindFrame start decl tail with control := .invokeName ``sourceListSum #[rest] } := by
    simp [executeStep, coreStep, control, evalLetValue, call, evalOne look, Bind.bind, Except.bind,
      pure, Except.pure, pushBindFrame]
  exact .step (stage (beforeCall s input head rest frames) _ _ _ rfl rfl rfl) (.step rfl (.refl _))

private theorem headAtReturn {middle : RuntimeState} {frames : List Frame}
    {head rest count : Value} {lastEnv : Env} {fuel obs result}
    (done : run fuel validationExternals
      (atControl capturedListSum middle lastEnv [] (pending s input head rest frames)
        (.yielded count)) = .done obs)
    (returned : obs.outcome = .returned result) :
    ∃ n, NatArgument middle head n := by
  let resumed := nextLet { beforeCall s input head rest frames with runtime := middle } count
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    change run fuel validationExternals resumed = .done obs at done
    obtain ⟨n, _, left, _⟩ :=
      additionRequired (start := resumed) (left := head) (right := count)
        rfl rfl (evalTwo rfl rfl) sumAddDecl.findDecl rfl (by decide +kernel) rfl done returned
    exact ⟨n, left⟩

private theorem headBefore {middle : RuntimeState} {value : Value} {n : Nat}
    (below : HeadsBefore s) (head : getObjectField s input 0 = .ok value)
    (extension : RuntimeExtension s middle) (natural : NatArgument middle value n) :
    NatArgument s value n := by
  cases natural with
  | tagged payload => exact .tagged payload
  | heap location cell n live kind =>
    refine .heap location cell n ?_ kind
    simpa only [getLiveCell, RuntimeExtension.lookup extension _ (below _ _ head)] using live

private theorem required {frames fuel obs result}
    (fresh : ∀ l c, findCell? s.heap l = some c → l < s.nextLocation)
    (below : HeadsBefore s)
    (done : run fuel validationExternals (machine s input frames) = .done obs)
    (returned : obs.outcome = .returned result) :
    ∃ xs, SumSpine s input xs := by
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
        | 0 => exact ⟨[], .nil tag⟩
        | t + 2 => cases done; contradiction
        | 1 =>
          let start := project s input frames
          change run fuel validationExternals start = .done obs at done
          obtain ⟨h, head, next⟩ :=
            readField (input := input) start _ _ _ 0 rfl rfl rfl done returned
          obtain ⟨rest, tail, call⟩ :=
            readField (input := input) (nextLet start h) _ _ _ 1 rfl rfl rfl next returned
          change run fuel validationExternals (beforeCall s input h rest frames) = .done obs at call
          have enough := SourceFuel.done_mono (more := 2 + fuel) call (by omega)
          rw [SourceFuel.run_after_steps (enterTail s input h rest frames)] at enough
          obtain ⟨ns, spine⟩ := ih fuel (by omega) enough
          obtain ⟨middle, count, extension, _, _, proof⟩ := sumSpineSource spine fresh
          obtain ⟨lastEnv, path⟩ := proof.path
          have nested := FirTalos.Correctness.ExecSteps.withFrameSuffix
            (suffix := pending s input h rest frames) path
          have caller := SourceFuel.done_mono (more := 11 * ns.length + 3 + fuel) enough (by omega)
          have resumed := (SourceFuel.run_after_steps nested fuel).symm.trans caller
          obtain ⟨n, natural⟩ := headAtReturn (s := s) (input := input) (head := h) (rest := rest)
            (middle := middle) (count := count) (frames := frames) (lastEnv := lastEnv)
            (fuel := fuel) resumed returned
          exact ⟨n :: ns, .cons tag head tail (headBefore (input := input) below head extension natural) spine⟩

/-- Bound the traversal by the size of the original heap, then
decode each head there using the source natural decoder. -/
def scan (s : RuntimeState) : Nat → Value → Option (List Nat)
  | 0, _ => none
  | fuel + 1, v =>
    match getTag s v with
    | .ok 0 => some []
    | .ok 1 => do
      let h ← (getObjectField s v 0).toOption
      let n ← naturalValue? s ``Nat.add h
      let tail ← (getObjectField s v 1).toOption
      let ns ← scan s fuel tail
      return n :: ns
    | _ => none

private theorem field_ok {read : Except RuntimeFault Value} {v}
    (h : read.toOption = some v) : read = .ok v := by
  cases read <;> simp_all [Except.toOption]

theorem scan_iff {fuel} :
    scan s fuel input = some xs ↔ SumSpine s input xs ∧ xs.length < fuel := by
  induction fuel generalizing input xs with
  | zero => simp [scan]
  | succ fuel ih =>
    rw [scan]
    constructor
    · intro read
      split at read
      · cases read
        exact ⟨.nil (by assumption), by simp⟩
      · rename_i tag
        simp [Option.bind_eq_some_iff, naturalValue?_iff, ih] at read
        obtain ⟨h, head, n, natural, tail, field, ns, ⟨spine, lt⟩, rfl⟩ := read
        exact ⟨.cons tag (field_ok head) (field_ok field) natural spine, by simpa using lt⟩
      · contradiction
    · rintro ⟨spine, lt⟩
      cases spine with
      | nil tag => rw [tag]; rfl
      | cons tag head tail natural rest =>
        have read := ih.mpr ⟨rest, by simpa using lt⟩
        simp [tag, head, tail, read, naturalValue?_iff.mpr natural, Except.toOption]

def read? (s : RuntimeState) (input : Value) := scan s (s.heap.length + 1) input

theorem read_iff : read? s input = some xs ↔ SumSpine s input xs :=
  scan_iff.trans ⟨And.left, fun spine => ⟨spine, Nat.lt_succ_of_le spine.toSpine.le_heap⟩⟩

theorem of_return {fuel obs result}
    (fresh : ∀ l c, findCell? s.heap l = some c → l < s.nextLocation) (below : HeadsBefore s)
    (done : runProgram fuel validationExternals capturedListSum ``sourceListSum
      #[input] s = .done obs)
    (returned : obs.outcome = .returned result) :
    ∃ xs, SumSpine s input xs := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    exact required (input := input) (frames := []) (fuel := fuel) fresh below done returned

theorem returns_iff (fuel : Nat)
    (fresh : ∀ l c, findCell? s.heap l = some c → l < s.nextLocation) (below : HeadsBefore s) :
    (∃ obs v, runProgram fuel validationExternals capturedListSum ``sourceListSum
        #[input] s = .done obs ∧ obs.outcome = .returned v) ↔
      ∃ xs, read? s input = some xs ∧ 11 * xs.length + 5 ≤ fuel := by
  constructor
  · rintro ⟨obs, v, done, returned⟩
    obtain ⟨xs, spine⟩ := of_return fresh below done returned
    obtain ⟨_, _, _, measured⟩ := Captures.sumSpineMeasured spine fresh
    obtain ⟨_, metered⟩ := (Static.measured_iff Static.captures.2.2
      capturedListSum_unifiedProgram sumDecl.findDecl sumDecl.body
      (by decide) (args := #[input]) rfl returned).mpr done
    exact ⟨xs, read_iff.mpr spine, (measured.mp metered).1⟩
  · rintro ⟨xs, read, enough⟩
    obtain ⟨_, _, _, measured⟩ := Captures.sumSpineMeasured (read_iff.mp read) fresh
    exact ⟨_, _, SourceMeter.run_eq (measured.mpr ⟨enough, rfl, rfl⟩), rfl⟩

end SumSpine

open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

/-- On any represented input the source return determines the list,
its exact fuel and charge, and the natural read from the Wasm result. -/
theorem sumFromReturn :
    ∃ symbolic target hosts, Compiles capturedListSum symbolic target hosts ∧
      ∀ {s initial w input word fuel obs v},
        ExecutionState unifiedProvider s initial w 0 →
        ValueRel w .tobject (.word32 word) input →
        runProgram fuel validationExternals capturedListSum ``sourceListSum
          #[input] s = .done obs →
        obs.outcome = .returned v →
        ∃ xs, SumSpine.read? s input = some xs ∧
          DecodedRun capturedListSum ``sourceListSum #[input] s initial
            [physicalOfLane (.word32 word)] target hosts fuel obs v xs.sum
            (11 * xs.length + 5) (sumBytes xs) := by
  obtain ⟨sym, target, hosts, compiled, agree⟩ := decodedExport Static.capturedReturns.2.2
  refine ⟨_, _, _, compiled, ?_⟩
  intro s initial w input word fuel obs v state repr done returned
  have fresh := state.related.heap.locationsBeforeNext
  obtain ⟨xs, spine⟩ := SumSpine.of_return fresh (headsBefore state.related.heap) done returned
  obtain ⟨_, _, natural, measured⟩ := Captures.sumSpineMeasured spine fresh
  exact ⟨xs, SumSpine.read_iff.mpr spine,
    agree state rfl (.cons (.word32 repr) .nil) done returned natural measured⟩

end FirBlueprint.Targets.CapturedRealAlgorithms

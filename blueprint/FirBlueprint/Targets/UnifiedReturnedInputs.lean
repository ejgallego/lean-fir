import FirBlueprint.Targets.UnifiedExternalMeter
import FirBlueprint.Targets.UnifiedFragmentAcceptance

/-! Recover external inputs directly from returning validation calls.
Only Array push ownership and spare room, and retain headroom on a
selected heap element, require additional evidence. -/

open Lean Lean.Compiler Fir.LeanIR.Impure
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ArrayFragment
open private validationExternals externalNat externalArrayCell natBinaryExternal natDecisionExternal
  arrayEmptyWithCapacityExternal arraySizeExternal arrayPushExternal arrayGetBangExternal
  from Fir.Validation.LCNF
open private FirBlueprint.Targets.NatArgument.decode FirBlueprint.Targets.NatArgument.of_decode from FirBlueprint.Targets.NatAdd
open private recognizedName externalName from FirBlueprint.Targets.UnifiedFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment

/-- Two resource checks on the receiver or selected element. A failed
lookup or malformed argument supplies no resource obligation here. -/
structure ArrayRoom (s : RuntimeState) (name : Name) (args : Array Value) : Prop where
  push : ∀ {l c elems cap item}, name = ``Array.push →
    args = #[.erased, .object (.heap l), item] → LiveArray s l c elems cap →
    c.persistent = false ∧ c.rc = 1 ∧ elems.size < cap
  get : ∀ {l c elems cap fallback value i addr cell}, name = ``Array.get!Internal →
    args = #[.erased, fallback, .object (.heap l), value] → LiveArray s l c elems cap →
    NatArgument s value i → elems[i]?.getD fallback = .object (.heap addr) →
    findCell? s.heap addr = some cell → cell.rc + 1 < UInt32.size

namespace Recovery

variable {s : RuntimeState} {req : ExternalRequest} {response : ExternalResponse}

private theorem natInputs {op : NatOperation}
    (named : NatOperation.ofName req.name = some op)
    (called : (∃ f, natBinaryExternal f req s = .ok response) ∨
      (∃ f, natDecisionExternal f req s = .ok response)) :
    ∃ bytes, ExternalInputs s req.name req.args bytes := by
  rcases called with (⟨f, called⟩ | ⟨f, called⟩)
  all_goals first | unfold natBinaryExternal at called | unfold natDecisionExternal at called
  all_goals
    split at called
    · rename_i a b args
      cases ha : externalNat req s a with
      | error => simp [ha, Bind.bind, Except.bind] at called
      | ok x =>
        cases hb : externalNat req s b with
        | error => simp [ha, hb, Bind.bind, Except.bind] at called
        | ok y =>
          have eq : req.args = #[a, b] := by simpa using congrArg List.toArray args
          rw [eq]
          exact ⟨_, .nat named (FirBlueprint.Targets.NatArgument.of_decode req ha) (FirBlueprint.Targets.NatArgument.of_decode req hb)⟩
    · contradiction



private theorem arrayOfCall {value l c elems cap}
    (read : externalArrayCell req s value = .ok (l, c, elems, cap)) :
    value = .object (.heap l) ∧ LiveArray s l c elems cap := by
  unfold externalArrayCell at read
  split at read
  · rename_i loc
    cases live : getLiveCell s loc with
    | error => simp [live, Bind.bind, Except.bind] at read
    | ok cell =>
      simp only [live, Bind.bind, Except.bind] at read
      split at read
      · rename_i data capacity obj
        by_cases small : capacity < data.size
        · simp [small] at read
        · simp [small, pure, Except.pure] at read
          obtain ⟨rfl, rfl, rfl, rfl⟩ := read
          refine ⟨rfl, ?_, ?_, obj, Nat.le_of_not_gt small⟩
          all_goals
            unfold getLiveCell at live
            split at live <;> try contradiction
            split at live <;> try contradiction
            cases live
            assumption
      · contradiction
  · contradiction

private theorem emptyInputs (name : req.name = ``Array.emptyWithCapacity)
    (called : arrayEmptyWithCapacityExternal req s = .ok response) :
    ∃ bytes, ExternalInputs s req.name req.args bytes := by
  unfold arrayEmptyWithCapacityExternal at called
  split at called
  · rename_i type value args
    by_cases erased : type = .erased
    · subst type
      cases read : externalNat req s value with
      | error => simp [read, Bind.bind, Except.bind] at called
      | ok n =>
        have eq : req.args = #[.erased, value] := by simpa using congrArg List.toArray args
        rw [name, eq]
        exact ⟨_, .empty (FirBlueprint.Targets.NatArgument.of_decode req read)⟩
    · simp [erased, Bind.bind, Except.bind] at called
  · contradiction



private theorem sizeInputs (name : req.name = ``Array.size)
    (called : arraySizeExternal req s = .ok response) :
    ∃ bytes, ExternalInputs s req.name req.args bytes := by
  unfold arraySizeExternal at called
  split at called
  · rename_i type value args
    by_cases erased : type = .erased
    · subst type
      cases read : externalArrayCell req s value with
      | error => simp [read, Bind.bind, Except.bind] at called
      | ok data =>
        obtain ⟨l, c, elems, cap⟩ := data
        obtain ⟨rfl, array⟩ := arrayOfCall read
        have eq : req.args = #[.erased, .object (.heap l)] := by simpa using congrArg List.toArray args
        rw [name, eq]
        exact ⟨_, .size array⟩
    · simp [erased, Bind.bind, Except.bind] at called
  · contradiction

private theorem pushInputs (name : req.name = ``Array.push)
    (room : ArrayRoom s req.name req.args)
    (called : arrayPushExternal req s = .ok response) :
    ∃ bytes, ExternalInputs s req.name req.args bytes := by
  unfold arrayPushExternal at called
  split at called
  · rename_i type value item args
    by_cases erased : type = .erased
    · subst type
      cases read : externalArrayCell req s value with
      | error => simp [read, Bind.bind, Except.bind] at called
      | ok data =>
        obtain ⟨l, c, elems, cap⟩ := data
        obtain ⟨rfl, array⟩ := arrayOfCall read
        have eq : req.args = #[.erased, .object (.heap l), item] := by
          simpa using congrArg List.toArray args
        obtain ⟨ordinary, unique, spare⟩ := room.push name eq array
        rw [name, eq]
        exact ⟨_, .push array ordinary unique spare⟩
    · simp [erased, Bind.bind, Except.bind] at called
  · contradiction

private theorem retained {v next} (ok : incValue s v 1 true = .ok next)
    (headroom : ∀ l c, v = .object (.heap l) → findCell? s.heap l = some c → c.rc + 1 < UInt32.size) :
    RetainFits s v ∧ ∃ ref, v = .object ref := by
  constructor
  · rintro l rfl
    change incLocation s l 1 = .ok next at ok
    cases read : getLiveCell s l with
    | error => simp [incLocation, read, Bind.bind, Except.bind] at ok
    | ok c =>
      have live : findCell? s.heap l = some c ∧ c.live = true := by
        unfold getLiveCell at read
        split at read <;> try contradiction
        split at read <;> try contradiction
        cases read
        exact ⟨by assumption, by assumption⟩
      exact ⟨c, live.1, live.2, headroom _ _ rfl live.1⟩
  · cases v <;> try contradiction
    exact ⟨_, rfl⟩

private theorem getInputs (name : req.name = ``Array.get!Internal)
    (room : ArrayRoom s req.name req.args)
    (called : arrayGetBangExternal req s = .ok response) :
    ∃ bytes, ExternalInputs s req.name req.args bytes := by
  unfold arrayGetBangExternal at called
  split at called
  · rename_i type fallback value idx args
    by_cases erased : type = .erased
    · subst type
      cases read : externalArrayCell req s value with
      | error => simp [read, Bind.bind, Except.bind] at called
      | ok data =>
        obtain ⟨l, c, elems, cap⟩ := data
        obtain ⟨rfl, array⟩ := arrayOfCall read
        have eq : req.args = #[.erased, fallback, .object (.heap l), idx] := by
          simpa using congrArg List.toArray args
        cases num : externalNat req s idx with
        | error => simp [read, num, Bind.bind, Except.bind] at called
        | ok i =>
          have nat := FirBlueprint.Targets.NatArgument.of_decode req num
          cases inc : incValue s (elems[i]?.getD fallback) 1 true with
          | error => simp [read, num, inc, Bind.bind, Except.bind] at called
          | ok next =>
            obtain ⟨fits, obj⟩ := retained inc (fun _ _ => room.get name eq array nat)
            rw [name, eq]
            exact ⟨_, .get array nat fits obj⟩
    · simp [erased, Bind.bind, Except.bind] at called
  · contradiction



/-- Inverting the actual handler recovers both natural operands,
argument arity, erased slots, Array shape, live receivers, index
decoding and the retained object. Only the two resource tests remain. -/
theorem externalInputs_of_call {op : UnifiedExternal}
    (supported : UnifiedExternal.ofName req.name = some op)
    (room : ArrayRoom s req.name req.args)
    (called : validationExternals.call req s = .ok response) :
    ∃ bytes, ExternalInputs s req.name req.args bytes := by
  obtain ⟨name, params, type, values⟩ := req
  have eq : name = externalName op := recognizedName supported
  subst name
  cases op with
  | nat op =>
    apply natInputs (op := op) (response := response) (req := ⟨_, params, type, values⟩)
    · cases op <;> rfl
    cases op with
    | add => exact .inl ⟨(· + ·), called⟩
    | sub => exact .inl ⟨(· - ·), called⟩
    | mul => exact .inl ⟨(· * ·), called⟩
    | eq => exact .inr ⟨fun a b => decide (a = b), called⟩
    | lt => exact .inr ⟨fun a b => decide (a < b), called⟩
    | le => exact .inr ⟨fun a b => decide (a ≤ b), called⟩
  | array op =>
    cases op with
    | emptyWithCapacity =>
      exact emptyInputs (req := ⟨``Array.emptyWithCapacity, params, type, values⟩) rfl called
    | size => exact sizeInputs (req := ⟨``Array.size, params, type, values⟩) rfl called
    | push => exact pushInputs (req := ⟨``Array.push, params, type, values⟩) rfl room called
    | get!Internal =>
      exact getInputs (req := ⟨``Array.get!Internal, params, type, values⟩) rfl room called

end Recovery


theorem ExternalInputs.room {s name values cost} (input : ExternalInputs s name values cost) :
    ArrayRoom s name values := by
  constructor
  · intro l c elems cap item eq args live
    cases input <;> try contradiction
    case nat op _ _ => subst name; contradiction
    case push array ordinary unique spare =>
      simp only [Array.mk.injEq, List.cons.injEq, Value.object.injEq, ObjectRef.heap.injEq,
        true_and, and_true] at args
      obtain ⟨rfl, rfl⟩ := args
      have same := Option.some.inj (array.found.symm.trans live.found)
      subst c
      have shape := HeapObject.array.inj (array.shape.symm.trans live.shape)
      exact ⟨ordinary, unique, by rw [← shape.1, ← shape.2]; exact spare⟩
  · intro l c elems cap fallback value i addr cell eq args live nat selected found
    cases input <;> try contradiction
    case nat op _ _ => subst name; contradiction
    case get array index fits obj =>
      simp only [Array.mk.injEq, List.cons.injEq, Value.object.injEq, ObjectRef.heap.injEq,
        true_and, and_true] at args
      obtain ⟨rfl, rfl, rfl⟩ := args
      have same := Option.some.inj (array.found.symm.trans live.found)
      subst c
      have shape := HeapObject.array.inj (array.shape.symm.trans live.shape)
      let req : ExternalRequest := ⟨``Array.get!Internal, #[], default, #[]⟩
      have num := Except.ok.inj ((FirBlueprint.Targets.NatArgument.decode req index).symm.trans
        (FirBlueprint.Targets.NatArgument.decode req nat))
      rw [← shape.1, ← num] at selected
      obtain ⟨actual, present, _, bound⟩ := fits addr selected
      cases Option.some.inj (found.symm.trans present)
      exact bound

theorem externalCharge_of_call_iff {req : ExternalRequest} {s response op}
    (supported : UnifiedExternal.ofName req.name = some op)
    (called : validationExternals.call req s = .ok response) :
    (∃ bytes, externalCharge? s req.name req.args = some bytes) ↔ ArrayRoom s req.name req.args := by
  constructor
  · rintro ⟨_, charged⟩
    exact (externalCharge?_iff.mp charged).room
  · intro room
    obtain ⟨bytes, input⟩ := Recovery.externalInputs_of_call supported room called
    exact ⟨bytes, externalCharge?_iff.mpr input⟩

end FirBlueprint.Targets.UnifiedFragment

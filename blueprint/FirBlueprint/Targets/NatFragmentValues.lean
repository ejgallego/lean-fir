import FirBlueprint.Targets.NatFragmentAffine

/-! A source value interpretation for affine expressions and an exact
interpreter charge, with no target heap or execution hypothesis. -/

open FirBlueprint.Targets.UnifiedFragment

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}

def Below (rt : RuntimeState) : Prop :=
  ∀ location cell, findCell? rt.heap location = some cell → location < rt.nextLocation

theorem Below.after (old : Below rt) (n : Nat) : Below (literal rt (.nat n)).1 := by
  by_cases small : n ≤ maxTaggedPayload
  · simpa [literal, small] using old
  · intro l cell found
    by_cases same : rt.nextLocation = l
    · simp [literal, small, alloc, same]
    · have h := old l cell (by simpa [literal, small, alloc, findCell?, same] using found)
      simpa only [literal, small, ↓reduceIte, alloc] using Nat.lt_succ_of_lt h

structure Meanings (scope : FirBlueprint.Contracts.NatFragment.Scope)
    (values : Name → Form) (a b : Nat) (rt : RuntimeState) (env : Env) : Prop where
  below : Below rt
  read : ∀ id : FVarId, id.name ∈ scope → ∃ v, lookup env id = some v ∧
    NatArgument rt v ((values id.name).atPair a b)

variable {a b : Nat} {u v : Value} {values : Name → Form}

theorem Meanings.write {next : RuntimeState}
    (m : Meanings (borrowed ++ produced) values a b rt env) (id : FVarId) (f : Form)
    (heap : next.heap = (literal rt (.nat (f.atPair a b))).1.heap)
    (cursor : next.nextLocation = (literal rt (.nat (f.atPair a b))).1.nextLocation) :
    Meanings (borrowed ++ id.name :: produced) (writeForm values id f) a b next
      (bind env id (literal rt (.nat (f.atPair a b))).2) := by
  refine ⟨?_, ?_⟩
  · unfold Below
    rw [heap, cursor]
    exact m.below.after _
  intro candidate member
  by_cases same : candidate.name = id.name
  · simp only [writeForm, same, ↓reduceIte]
    exact ⟨_, by simp [Fir.LeanIR.Impure.bind, lookup, same],
      NatArgument.transportHeap (literalNatArgument rt (f.atPair a b)) heap⟩
  · have prior : candidate.name ∈ borrowed ++ produced := by
      simpa [List.mem_append, List.mem_cons, same] using member
    obtain ⟨old, read, arg⟩ := m.read candidate prior
    refine ⟨old, by simpa [Fir.LeanIR.Impure.bind, lookup, Ne.symm same] using read, ?_⟩
    simp only [writeForm, same, ↓reduceIte]
    exact NatArgument.transportHeap (NatArgument.afterLiteral m.below arg _) heap

theorem EntryProfile.meanings (p : EntryProfile program entryName)
    (below : Below rt) (left : NatArgument rt u a) (right : NatArgument rt v b) :
    Meanings ([p.left.fvarId.name, p.right.fvarId.name] ++ [])
      (inputForms p.left.fvarId p.right.fvarId) a b rt
      (bind (bind [] p.left.fvarId u) p.right.fvarId v) := by
  refine ⟨below, ?_⟩
  intro id member
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with x | y
  · refine ⟨u, by simp [Fir.LeanIR.Impure.bind, lookup, x, p.different], ?_⟩
    simpa [inputForms, writeForm, x, Ne.symm p.different, Form.atPair] using left
  · refine ⟨v, by simp [Fir.LeanIR.Impure.bind, lookup, y], ?_⟩
    simpa [inputForms, writeForm, y, Form.atPair] using right

/-- The measured source interpreter itself produces the predicted value
and byte count, with a precise transition count and final state. -/
def Computes (start : MachineState) (answer steps bytes : Nat) : Prop :=
  ∃ final value last,
    NatArgument final value answer ∧
    ExecSteps validationExternals steps start last ∧
    executeStep validationExternals last = .done (ReturnedObservation final value) ∧
    ∀ fuel > steps, SourceMeter.measure validationExternals localCharge? fuel start =
      some (.done (ReturnedObservation final value), bytes)

theorem Computes.prepend {s t : MachineState} {answer steps bytes price : Nat}
    (next : executeStep validationExternals s = .next t)
    (charge : localCharge? s = some price) (tail : Computes t answer steps bytes) :
    Computes s answer (steps + 1) (price + bytes) := by
  obtain ⟨final, value, last, arg, path, done, measured⟩ := tail
  refine ⟨_, _, _, arg, .step next path, done, ?_⟩
  rintro (_ | fuel) enough
  · omega
  · simp [SourceMeter.measure, next, charge, measured fuel (by omega)]

end FirBlueprint.Targets.NatFragment
